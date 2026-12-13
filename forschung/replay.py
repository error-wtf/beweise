#!/usr/bin/env python3
"""Strikter Replay der in forschung/module.json gefuehrten Lean-Module: Compile, Volldiagnose, Nanoda.

    python3 -IB forschung/replay.py --bin TOOLCHAIN/bin --packages PROJEKT/.lake/packages --out NEUES_VERZEICHNIS
        [--jobs N] [--nanoda-jobs K] [--nur GRUPPE …] [--liste ENTWURF.json] [--belegverzeichnis belege/replay-JJJJMMTT]

Je Modul, in Abhaengigkeitsreihenfolge:
  1. Quelle bytegenau nach --out kopieren und mit -DwarningAsError=true kompilieren; ein .olean muss entstehen.
     Ein `sorry` ist in Lean nur eine Warnung – strikt gemacht macht er den Lauf rot.
  2. Volldiagnose: jedes im Modul deklarierte Theorem mit elaboriertem Typ und Axiombasis lesen.
     Erlaubt sind nur die Axiome aus module.json; deklarierte Axiome sind verboten.
     `#print axioms`-Zeilen der Quelle werden aufgeloest: Abfragen eigener Theoreme zaehlen als
     Schnittstelle, Abfragen fremder Theoreme (Audit-Dateien) muessen am Laufende in der Vereinigung
     aller diagnostizierten Theoreme vorkommen.
  3. Nanoda: alle Theoreme einschliesslich privater Namen und Basismodule mit leanexport exportieren
     und mit nanoda_bin nachrechnen. Die ausgegebenen Namen muessen genau und ohne Duplikate stimmen.
     --nanoda-jobs beschraenkt den parallelen Export und die Nachrechnung unabhaengig vom Lean-Bau.
Tore bleiben rot: ein als "tore" gefuehrtes Modul MUSS scheitern; kompiliert es, bricht der Lauf ab. Seit dem 11.12.2026
genuegt Rot nicht: Jedes Tor muss aus dem in der Liste vorgesehenen Grund rot sein (tore_erwartet), sonst ist der Lauf rot
(TOR_FALSCHES_FEHLERBILD) – ein Tor, das schon an einem Import scheitert, prueft naemlich nichts.
Vorab drei Negativkontrollen: eingeschmuggeltes Axiom, `sorry`, Nanoda-Ablehnung.
Rollen neben module/tore/ausgenommen (je Gruppe, alle mit Angabe in der Liste):
  fassungen  {Name: Text} oder {Name: {grund: Text, als: Name, gegen: [Name, …]}}
                             byteverschiedene Fassung eines Moduls, denselben drei Schichten unterzogen (STRENG_FASSUNG).
                             Alle Fassungen einer Gruppe bauen in einem eigenen Bauverzeichnis (bau-<Gruppe>), das strenge
                             Zeilen nie sehen: Ein Name, der anderswo streng gefuehrt ist, bleibt dort unveraendert, und
                             Pruefstuecke finden ihre Geschwister unter dem im Import genannten Namen. Ein Name mit
                             Ziffer am Anfang (Hash-Präfix) ist als Lean-Bezeichner ungueltig und baut unter dem
                             Hilfsnamen fassungen.f<Hash12>.<Blatt>. `als` setzt den Bauamen einer Fassung (etwa der
                             Namen ohne Präfix); sie baut dann in einem eigenen Verzeichnis. `gegen` nennt die Fassungen
                             mit Alias, gegen die eine Datei gebaut wird: je Eintrag eine Zeile der Quittung.
  identisch  {Name: Gruppe/Modul}   bytegleiche Doppelgabe: per SHA-256 gegen das streng gepruefte Modul nachgewiesen.
  vorlagen   {Name: Text}    Original einer dokumentierten Korrektur: per Herkunftsliste (sha256_original) an die korrigierte,
                             streng gepruefte Fassung gebunden.
  kontrollen {Name: {erwartet: {Satz: [Axiome]}, grund: Text}}   Pruefaufbau mit eigener Axiomdeklaration: Compile und
                             Volldiagnose muessen genau die erwartete Axiombasis je Satz zeigen (volle Namen; die Kurznamen der
                             `#print axioms`-Zeilen werden an den deklarierten Axiomen aufgeloest) (KONTROLLE_BESTANDEN).
  tore_erwartet {Name: Text | [Text, …] | {axiome: [Name, …]}}   der vorgesehene Grund des Rotseins je Tor: Text (oder
                             jeder Text der Liste) muss in einer Fehlerzeile des Compile-Protokolls stehen; {axiome: […]}
                             heißt: Das Tor kompiliert gegen die Negativbasis, und die Volldiagnose findet genau diese Axiome
                             außerhalb der erlaubten. Fehlt die Angabe oder passt das Fehlerbild, ist der Lauf rot.
  tore_basis   [Name, …]     Tore, die nachsichtig gebaut werden (ohne warningAsError, in negativ-<Gruppe>): ihre .olean
                             stehen Kettengliedern zum Import bereit, die sonst schon am Import scheitern würden.
`#print axioms` zaehlt nur ausserhalb von Kommentaren (ohne_kommentare). Teilen sich mehrere Zeilen ein Bauziel
(Bauverzeichnis und Name), darf ihn kein anderes Modul importieren, und diese Zeilen laufen nacheinander
(namensgleichheiten): sonst erhielten Importe je nach Laufreihenfolge eine fremde Fassung.
Geschrieben wird ausschliesslich nach --out (darf noch nicht existieren): quittung.json, nanoda.json,
typen/, logs/. Kein Lake, kein Netz; die Bibliothekscaches werden nur gelesen.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess as sp
import sys
import threading
import time
from collections import deque
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LISTE = ROOT / 'forschung/module.json'
IMPORT = re.compile(r'^(?:(?:public|private|meta) )?import (?:all )?([\w.]+)', re.M)
AXIOM_FRAGE = re.compile(r'^#print axioms\s+(\S+)', re.M)
QUELLSATZ = re.compile(r'^\s*(?:private\s+)?(?:protected\s+)?(?:noncomputable\s+)?(?:theorem|lemma)\s+([^\s:{]+)', re.M)
AXIOMZEILE = re.compile(r"'([^'\n]+)' (?:depends on axioms: \[([^\[\]]*)\]|does not depend on any axioms)$")
GEDRUCKT = re.compile(r'^(?:theorem|lemma)\s+([^\s:{]+?)(?:\.\{[^}]*\})?(?=\s|:)', re.M)   # Universum-Anhang .{u} gehoert nicht zum Namen
ERLAUBT = {'STRENG_NANODA', 'STRENG_DIAGNOSE', 'STRENG_FASSUNG', 'OFFEN_ERWARTET_ROT', 'AUSGENOMMEN',
           'IDENTISCH_STRENG', 'VORLAGE_GEPRUEFT', 'KONTROLLE_BESTANDEN'}
STRENG = ('STRENG_NANODA', 'STRENG_DIAGNOSE', 'STRENG_FASSUNG')
NICHT_GEBAUT = ('ausgenommen', 'identisch', 'vorlage')
KORREKTURARTEN = {'Aussage', 'Deklaration', 'Beweis', 'Sonde'}
DIAGNOSE = '''import @MODUL@
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `@MODUL@ | throwError "audited module missing"
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if env.getModuleIdxFor? n == some idx then
      match ci with
      | .thmInfo _ =>
        let ty ← liftTermElabM (Meta.ppExpr ci.type)
        let row := Json.mkObj [("name", toJson (toString n)), ("type", toJson (toString ty)),
          ("axioms", toJson ((← Lean.collectAxioms n).map toString))]
        logInfo m!"MV_ROW {row.compress}"
        count := count + 1
      | .axiomInfo _ => logInfo m!"MV_DECLARED_AXIOM {(toJson (toString n)).compress}"
      | _ => pure ()
  logInfo m!"MV_END {count}"
'''
KONTROLLE_AXIOM = '''import Mathlib

axiom archiveContamination : False
private theorem relay : False := archiveContamination
theorem archiveApex : False := relay
'''
KONTROLLE_SORRY = 'import Mathlib\n\ntheorem luecke : (1 : ℕ) = 2 := by sorry\n'


def need(ok, message):
    if not ok:
        raise SystemExit('REPLAY_FAIL ' + message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def sha_datei(datei):
    """Grosse Exporte nie ganz in den Arbeitsspeicher lesen."""
    h = hashlib.sha256()
    with datei.open('rb') as f:
        for stueck in iter(lambda: f.read(1024 * 1024), b''):
            h.update(stueck)
    return h.hexdigest()


def nanoda_namen_stimmen(namen, text):
    """Einschliesslich interner Namen. Ein Treffer je Name, keine weiteren."""
    ausgabe = GEDRUCKT.findall(text)
    return len(set(namen)) == len(namen) and sorted(namen) == sorted(ausgabe)


def kennung(name):
    """Dateikennung eines Moduls fuer Quittung, Logs und Typendateien."""
    return name.replace('/', '__').replace('.', '_')


def aufgeloest(text):
    """Die von `#print axioms` ausgegebenen Paare (vom Kernel aufgeloester Name, Axiome) aus einem Compile-Protokoll.
    Eine umbrochene Axiomliste wird vor dem Lesen wieder zusammengesetzt."""
    funde, zeilen, i = [], text.splitlines(), 0
    while i < len(zeilen):
        satz = zeilen[i]
        while satz.startswith("'") and 'depends on axioms: [' in satz and not satz.rstrip().endswith(']') and i + 1 < len(zeilen):
            i += 1
            satz += ' ' + zeilen[i].strip()
        hit = AXIOMZEILE.fullmatch(satz.strip())
        if hit:
            funde.append((hit[1], sorted(a.strip() for a in hit[2].split(',')) if hit[2] else []))
        i += 1
    return funde


def ohne_kommentare(text):
    """Den Quelltext ohne Lean-Kommentare: `--` bis zum Zeilenende und schachtelbare `/- … -/`. Kommentarzeichen
    werden durch Leerzeichen ersetzt, Zeilenumbrueche bleiben (Zeilenanfaenge fuer ^ in den Mustern). Zeichenketten
    bleiben stehen, damit Kommentarzeichen in ihnen nicht als Kommentar gelten."""
    ausgabe, i, n = [], 0, len(text)
    while i < n:
        if text.startswith('/-', i):
            tiefe = 1
            ausgabe.append('  '); i += 2
            while i < n and tiefe:
                if text.startswith('/-', i):
                    tiefe += 1; ausgabe.append('  '); i += 2
                elif text.startswith('-/', i):
                    tiefe -= 1; ausgabe.append('  '); i += 2
                else:
                    ausgabe.append(text[i] if text[i] == '\n' else ' '); i += 1
        elif text.startswith('--', i):
            i = text.find('\n', i)
            if i < 0:
                break
        elif text.startswith('r"', i) or text[i] == '"':
            roh = text[i] == 'r'
            anfang = i + (2 if roh else 1)
            ausgabe.append(text[i:anfang]); i = anfang
            while i < n:
                if text[i] == '\\' and not roh and i + 1 < n:
                    ausgabe.append(text[i:i + 2]); i += 2
                elif text[i] == '"':
                    ausgabe.append('"'); i += 1
                    break
                else:
                    ausgabe.append(text[i]); i += 1
        else:
            ausgabe.append(text[i]); i += 1
    return ''.join(ausgabe)


def utc():
    return time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())


def einziehen(gruppe, out):
    """Kopiert die .lean-Quellen der Gruppe; spaetere Quellen ueberschreiben fruehere (Korrektur ueber Archiv).
    herkunft: Modulname -> Pfad im Repo; ablage: Modulname -> Pfad der Kopie."""
    ziel = out / 'quellen' / gruppe['id']
    herkunft, ablage = {}, {}
    for quelle in gruppe['quellen']:
        wurzel = ROOT / quelle['wurzel']
        need(wurzel.is_dir(), f"Quelle fehlt: {quelle['wurzel']}")
        for datei in sorted(wurzel.rglob('*.lean')):
            rel = datei.relative_to(ROOT).as_posix()
            if '.lake' in datei.parts or 'nur' in quelle and rel not in quelle['nur']:
                continue
            if any(rel.startswith(ohne) for ohne in quelle.get('ohne', [])):
                continue
            kopie = ziel / datei.relative_to(wurzel)
            kopie.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(datei, kopie)
            name = '.'.join(datei.relative_to(wurzel).with_suffix('').parts)
            herkunft[name], ablage[name] = rel, kopie
    return ziel, herkunft, ablage


def gueltiger_name(name):
    """Ein Lean-Modulname aus Bezeichnern: jede Komponente beginnt mit einem Buchstaben oder Unterstrich."""
    return all(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_']*", teil) for teil in name.split('.'))


def hilfsname(name, quelle):
    """Bau- und Diagnosename fuer Fassungen und fuer Dateien, deren Name mit einer Ziffer beginnt (Hash-Präfixe):
    fassungen.f<SHA-256, 12 Stellen>.<Blatt>. Die Kopie liegt dafuer unter dem Wurzelordner der Gruppe."""
    return f"fassungen.f{sha(quelle.read_bytes())[:12]}.{name.rsplit('.', 1)[-1]}"


def tabelle(data, out):
    """Eine Zeile je zu bauender Fassung einer Lean-Datei: Gruppe, Modul, Rolle und Herkunftspfad im Repo.
    `modul` ist der Bau- und Diagnosename, `name` der Name in der Liste, `ordner` das Bauverzeichnis der Zeile und
    `gruppenordner` das der Fassungen ihrer Gruppe. Eine Fassung mit `gegen` steht je Gegenstand einmal darin."""
    zeilen = {}
    for gruppe in data['gruppen']:
        gid = gruppe['id']
        ziel, herkunft, ablage = einziehen(gruppe, out)
        rollen, ziele = {}, {}

        def fuehren(name, rolle):
            need(name not in rollen, f"Modul doppelt gefuehrt: {gid}/{name}")
            rollen[name] = rolle

        for eintrag in gruppe.get('module', []):
            name = eintrag if isinstance(eintrag, str) else eintrag['modul']
            fuehren(name, 'forschung' if isinstance(eintrag, str) else eintrag.get('rolle', 'forschung'))
        for name in gruppe.get('tore', []):
            fuehren(name, 'tor')
        for name in gruppe.get('ausgenommen', {}):
            fuehren(name, 'ausgenommen')
        for name in gruppe.get('vorlagen', {}):
            fuehren(name, 'vorlage')
        fassungen = {}
        for name, eintrag in gruppe.get('fassungen', {}).items():
            fuehren(name, 'fassung')
            e = eintrag if isinstance(eintrag, dict) else {}
            need(not e or {'grund'} <= set(e) <= {'grund', 'als', 'gegen'}, f"Fassung ungueltig: {gid}/{name}")
            need(isinstance(e.get('gegen', []), list), f"gegen muss eine Liste von Namen sein: {gid}/{name}")
            if 'als' in e:
                need(gueltiger_name(e['als']), f"Alias ist kein gueltiger Lean-Name: {gid}/{name} -> {e['als']}")
                bau = e['als']
            else:
                bau = name if gueltiger_name(name) else hilfsname(name, ablage[name])
            fassungen[name] = {'bau': bau, 'alias': 'als' in e, 'gegen': list(e.get('gegen', []))}
        for name, f in fassungen.items():
            need(not (f['alias'] and f['gegen']), f"Fassung mit Alias ist selbst Anbieter, nicht Pruefstueck: {gid}/{name}")
            need(all(g in fassungen and fassungen[g]['alias'] for g in f['gegen']),
                 f"gegen nennt keine Fassung mit Alias: {gid}/{name} -> {f['gegen']}")
        for name, ziel_id in gruppe.get('identisch', {}).items():
            fuehren(name, 'identisch')
            ziele[name] = ziel_id
        for name, eintrag in gruppe.get('kontrollen', {}).items():
            fuehren(name, 'kontrolle')
            need(set(eintrag) == {'erwartet', 'grund'}, f"Kontrolle ungueltig: {gid}/{name}")
            ziele[name] = eintrag
        korrekturen = gruppe.get('korrekturen', [])
        need(all(k['art'] in KORREKTURARTEN and k['modul'] and set(k['modul']) <= set(rollen) and k['text'].strip() for k in korrekturen),
             f"ungueltige Korrektur in Gruppe {gid}")
        # Jedes Tor nennt den Grund, aus dem es rot sein muss; Tore ohne Angabe scheitern womoeglich an etwas anderem.
        tore = gruppe.get('tore', [])
        tore_erwartet = gruppe.get('tore_erwartet', {})
        need(set(tore_erwartet) == set(tore), f"tore_erwartet muss jedes Tor genau einmal nennen: {gid} "
             f"{sorted(set(tore_erwartet) ^ set(tore))}")
        for name, e in tore_erwartet.items():
            text = lambda x: isinstance(x, str) and x.strip()
            gut = text(e) or (isinstance(e, list) and e and all(text(x) for x in e)) \
                or (isinstance(e, dict) and set(e) == {'axiome'} and isinstance(e['axiome'], list) and e['axiome']
                    and all(text(a) for a in e['axiome']))
            need(gut, f"tore_erwartet ungueltig (Text, Liste von Texten oder axiome): {gid}/{name}")
        tore_basis = gruppe.get('tore_basis', [])
        need(len(set(tore_basis)) == len(tore_basis) and set(tore_basis) <= set(tore), f"tore_basis nennt kein Tor: {gid}")

        def eigener_ordner(name):
            """Bauverzeichnis einer Fassung mit Alias (Anbieter) und der gegen sie gebauten Pruefstuecke."""
            return out / f"bau-{gid}--{sha(name.encode())[:10]}"

        gruppenordner = out / f"bau-{gid}"
        for name, rel in sorted(herkunft.items()):
            need(name in rollen, f"nicht gefuehrte Lean-Datei in Gruppe {gid}: {rel}")
            # Grund: Tore, ausgenommene Module, Fassungen, Vorlagen, Doppelgaben und Pruefaufbauten brauchen eine Begruendung
            if rollen[name] == 'ausgenommen':
                grund = gruppe['ausgenommen'][name]
            elif rollen[name] == 'tor':
                grund = gruppe.get('tore_grund', {}).get(name)
                need(grund, f"Tor ohne Grund: {gid}/{name}")
            elif rollen[name] in ('fassung', 'vorlage', 'identisch'):
                eintrag = gruppe[{'fassung': 'fassungen', 'vorlage': 'vorlagen', 'identisch': 'identisch'}[rollen[name]]][name]
                grund = eintrag['grund'] if isinstance(eintrag, dict) else eintrag
            elif rollen[name] == 'kontrolle':
                grund = gruppe['kontrollen'][name]['grund']
            else:
                grund = None
            need(grund is None or isinstance(grund, str) and grund.strip(), f"ohne Begruendung: {gid}/{name}")
            quelle, bauname, wurzel = ablage[name], name, ziel
            if rollen[name] == 'fassung':
                f = fassungen[name]
                bauname = f['bau']
                if f['alias'] or not gueltiger_name(name):
                    # Die Quelle liegt fuer den Bau- und Diagnosenamen an einer eigenen Stelle
                    wurzel = out / 'quellen' / f"{gid}--{sha(name.encode())[:10]}" if f['alias'] else ziel
                    quelle = wurzel / Path(*bauname.split('.')).with_suffix('.lean')
                    quelle.parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(ablage[name], quelle)
                if f['alias']:
                    faelle = [(f"{gid}/{name}", eigener_ordner(name), None)]
                elif f['gegen']:
                    faelle = [(f"{gid}/{name}@{g}", eigener_ordner(g), g) for g in f['gegen']]
                else:
                    faelle = [(f"{gid}/{name}", gruppenordner, None)]
            elif rollen[name] not in NICHT_GEBAUT and not gueltiger_name(name):
                # Hilfsname auch fuer strenge Zeilen und Pruefaufbauten mit Ziffer am Namensanfang
                bauname = hilfsname(name, ablage[name])
                quelle = ziel / Path(*bauname.split('.')).with_suffix('.lean')
                quelle.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(ablage[name], quelle)
                faelle = [(f"{gid}/{name}", out / 'bau', None)]
            else:
                faelle = [(f"{gid}/{name}", out / 'bau', None)]
            for rid, ordner_, gegen in faelle:
                need(rid not in zeilen, f"Doppelte Zeile {rid}")
                zeilen[rid] = {'id': rid, 'gruppe': gid, 'modul': bauname, 'name': name, 'rolle': rollen[name], 'pfad': rel,
                               'wurzel': wurzel, 'quelle': quelle, 'ordner': ordner_, 'gruppenordner': gruppenordner,
                               'korrekturen': [k for k in korrekturen if name in k['modul']], 'grund': grund,
                               'ziel': ziele.get(name), 'gegen': gegen,
                               'tor_erwartet': tore_erwartet.get(name) if rollen[name] == 'tor' else None,
                               'negativbasis': name in tore_basis, 'negativ': []}
        fehlt = sorted(set(rollen) - set(herkunft))
        need(not fehlt, f"gefuehrte, aber fehlende Module in {gid}: {fehlt}")
    return zeilen


def abhaengigkeiten(zeilen):
    """Lokale Importe je Zeile. Strenge Zeilen sehen nur strenge Zeilen: gleiche Gruppe zuerst, sonst ein eindeutiger
    fremder Bauender. Fassungen sehen darueber hinaus die Fassungen ihrer Gruppe unter ihrem Bauamen, und zwar in ihrem
    eigenen Bauverzeichnis und im Gruppenverzeichnis. Ein Name mit mehreren Anbietern ist mehrdeutig und ein Fehler
    (vorher wurde der Import stumm uebergangen und das Modul lief ohne Warten). `importnamen` haelt die gelesenen
    Namen fuer namensgleichheiten."""
    gefuehrt, fassungen = {}, {}
    for z in zeilen.values():
        if z['rolle'] == 'fassung':
            fassungen.setdefault((z['gruppe'], z['modul']), []).append(z['id'])
        else:
            gefuehrt.setdefault(z['modul'], []).append(z['id'])
    for z in zeilen.values():
        z['importe'], z['importnamen'] = [], []
        for name in IMPORT.findall(z['quelle'].read_text(encoding='utf-8')):
            if name == z['modul']:
                continue
            # eigene Gruppe zuerst (auch eine nicht bauende Zeile ist dort das genannte Modul); fremd nur bauende
            eigene = sorted(i for i in gefuehrt.get(name, []) if zeilen[i]['gruppe'] == z['gruppe'])
            fremd = sorted(i for i in gefuehrt.get(name, []) if zeilen[i]['gruppe'] != z['gruppe']
                           and zeilen[i]['rolle'] not in NICHT_GEBAUT)
            if z['rolle'] == 'fassung':
                sichtbar = {z['ordner'], z['gruppenordner']}
                eigene += [i for i in fassungen.get((z['gruppe'], name), []) if i != z['id'] and zeilen[i]['ordner'] in sichtbar]
            need(len(set(eigene)) <= 1, f"mehrdeutiger Import {name} in {z['id']}: " + ', '.join(sorted(set(eigene))))
            if not eigene and len(fremd) > 1:
                raise SystemExit(f"REPLAY_FAIL mehrdeutiger Import {name} in {z['id']}: " + ', '.join(fremd))
            if not eigene and not fremd and z['rolle'] == 'fassung':
                verdeckt = sorted(i for i in fassungen.get((z['gruppe'], name), []))
                need(not verdeckt, f"Import {name} in {z['id']} gibt es nur als Fassung mit Alias ({', '.join(verdeckt)}): "
                                   f"`gegen` angeben")
            if eigene or fremd:
                z['importe'].append((eigene or fremd)[0])
                z['importnamen'].append(name)
        z['importe'], z['importnamen'] = sorted(set(z['importe'])), sorted(set(z['importnamen']))
    for z in zeilen.values():
        need(z['gegen'] is None or zeilen[f"{z['gruppe']}/{z['gegen']}"]['modul'] in z['importnamen'],
             f"Pruefstueck {z['id']} importiert die Fassung {z['gegen']} nicht")


def namensgleichheiten(zeilen):
    """Bauziele mehrerer zu bauender Zeilen: {(Bauverzeichnis, Name): [Zeilen]}. Sie teilen sich das Bauziel und laufen
    deshalb in main nacheinander. Importiert werden darf ein solcher Name von keinem anderen Modul: Sonst hing die
    aufgeloeste Fassung von der Reihenfolge ab. Nicht gebaute Zeilen bauen nichts und zaehlen nicht."""
    gebaut = {}
    for z in zeilen.values():
        if z['rolle'] not in NICHT_GEBAUT:
            gebaut.setdefault((z['ordner'], z['modul']), []).append(z['id'])
    gleich = {k: sorted(v) for k, v in gebaut.items() if len(v) > 1}
    for (ordner, name), besitzer in sorted(gleich.items()):
        nutzer = sorted(z['id'] for z in zeilen.values() if name in z['importnamen'] and z['id'] not in besitzer)
        need(not nutzer, f"Modulname in mehreren Zeilen am selben Bauziel {ordner.name}/{name} "
                         f"({', '.join(besitzer)}) und importiert von {nutzer[:6]}")
    return gleich


def negativkette(zeilen, out):
    """Tore der Negativbasis und ihre Kettenglieder. Ein Tor in tore_basis wird nachsichtig gebaut; jede Zeile, die ein
    solches Tor unmittelbar oder ueber ein anderes Kettenglied importiert, gehoert zur Kette und bekommt die nachsichtig
    gebauten .olean (negativ-<Gruppe>) vorangestellt. Eine nicht als Tor gefuehrte Zeile darf eine Kette nicht importieren:
    Sie koennte nie bestehen. `negativ` je Zeile nennt ihre Negativverzeichnisse."""
    for z in zeilen.values():
        z['negativ'] = []
    while True:
        neu = 0
        for z in zeilen.values():
            # Das eigene Verzeichnis gehoert dazu: Ein Tor der Basis sieht seines auch, wenn es selbst nichts importiert.
            eigen = {out / f"negativ-{z['gruppe']}"} if z['negativbasis'] else set()
            sichtbar = sorted(eigen | {n for b in z['importe'] for n in zeilen[b]['negativ']}, key=str)
            if sichtbar != z['negativ']:
                z['negativ'], neu = sichtbar, neu + 1
        if not neu:
            break
    falsch = sorted(i for i, z in zeilen.items() if z['negativ'] and z['rolle'] != 'tor')
    need(not falsch, "eine Zeile, die kein Tor ist, importiert die Negativbasis: " + ', '.join(falsch))
    return {i for i, z in zeilen.items() if z['negativ']}


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ('bin', 'packages', 'out'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--nanoda-jobs', type=int, metavar='K', help='maximal K parallele Exporte samt Nanoda (Standard wie --jobs)')
    parser.add_argument('--nur', action='append', default=[], metavar='GRUPPE', help='diese Gruppe mit ihren Importen')
    parser.add_argument('--belegverzeichnis', default=None, metavar='belege/replay-JJJJMMTT', help='wird in der Quittung als Ablageort der Rohbelege vermerkt')
    parser.add_argument('--liste', type=Path, default=LISTE, metavar='DATEI',
                        help='abweichende Modulliste, etwa ein Entwurf außerhalb des Repos (Voreinstellung forschung/module.json)')
    args = parser.parse_args()
    need(args.jobs > 0 and (args.nanoda_jobs is None or args.nanoda_jobs > 0), 'Parallelitaet muss positiv sein')
    export_slots = threading.BoundedSemaphore(min(args.jobs, args.nanoda_jobs or args.jobs))
    eingabe = args.liste.read_bytes()
    werkzeug = sha_datei(Path(__file__))
    data = json.loads(eingabe)
    erlaubt = set(data['axiome'])
    need(erlaubt == {'propext', 'Classical.choice', 'Quot.sound'}, 'unerwartete Axiomliste')
    tools, out, packages = args.bin.resolve(), args.out.resolve(), args.packages.resolve()
    for name in ('lean', 'leanexport', 'nanoda_bin'):
        need((tools / name).is_file(), f'Werkzeug fehlt: {tools / name}')
    version = sp.check_output([str(tools / 'lean'), '--version'], text=True).strip()
    need(f"version {data['lean'].split(':v', 1)[1]}," in version, f'Toolchain weicht ab: {version}')
    pins = {}
    for name, rev in data['bibliotheken'].items():
        ort = (packages / name).resolve()
        kopf = sp.check_output(['git', '-c', f'safe.directory={ort}', '-C', str(ort), 'rev-parse', 'HEAD'], text=True).strip()
        need(kopf == rev, f'Bibliotheksrevision weicht ab: {name} {kopf}')
        pins[name] = kopf
    libs = sorted(p / '.lake/build/lib/lean' for p in (packages / n for n in data['bibliotheken']) if (p / '.lake/build/lib/lean').is_dir())
    need(any((lib / 'Mathlib.olean').is_file() for lib in libs), 'Mathlib.olean fehlt')
    need(not out.exists(), f'Ausgabeverzeichnis existiert bereits: {out}')
    for name in ('bau', 'logs', 'sonden', 'export', 'typen'):
        (out / name).mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [out / 'bau', *libs])),
               PATH=str(tools) + os.pathsep + os.environ.get('PATH', ''))   # leanexport ruft lean ueber PATH
    lean = str(tools / 'lean')

    def umgebung(zeile=None):
        """LEAN_PATH einer Zeile: Eine Fassung sieht ihr Bauverzeichnis und das ihrer Gruppe vor dem gemeinsamen;
        jede andere Zeile (und die Negativkontrollen) nur das gemeinsame. Strenge Module sehen Fassungen nie. Ein
        Kettenglied einer Negativbasis sieht deren Verzeichnisse zuerst."""
        if zeile is None or (zeile['ordner'] == out / 'bau' and not zeile['negativ']):
            return env
        pfad = [*zeile['negativ']] + ([zeile['ordner']] if zeile['ordner'] != out / 'bau' else [])
        pfad += ([zeile['gruppenordner']] if zeile['ordner'] != zeile['gruppenordner'] else []) + [out / 'bau', *libs]
        return dict(env, LEAN_PATH=os.pathsep.join(map(str, pfad)))
    zeilen = tabelle(data, out)
    abhaengigkeiten(zeilen)
    gleich = namensgleichheiten(zeilen)
    negativkette(zeilen, out)
    namensschloss = {name: threading.Lock() for name in gleich}
    gruppen = {g['id'] for g in data['gruppen']}
    need(set(args.nur) <= gruppen, f'unbekannte Gruppe: {sorted(set(args.nur) - gruppen)}')
    todo = {z['id'] for z in zeilen.values() if not args.nur or z['gruppe'] in args.nur}
    stack = list(todo)
    while stack:
        for dep in zeilen[stack.pop()]['importe']:
            if dep not in todo:
                todo.add(dep)
                stack.append(dep)
    rest = {i: {d for d in zeilen[i]['importe'] if d in todo} for i in todo}
    nutzen = {i: {u for u in todo if i in rest[u]} for i in todo}
    zustand = {'aktiv': 0, 'fertig': 0}
    ergebnis, defekt, verflucht = {}, set(), set()
    lock = threading.Condition()
    bereit = deque(sorted(i for i in todo if not rest[i]))
    for z in zeilen.values():
        z['kennung'] = kennung(z['id'])

    def laufen(cmd, log, stdout=None, cwd=None, umg=None):
        with log.open('wb') as handle:
            proc = sp.run(list(map(str, cmd)), cwd=cwd or out, env=umg or env, stdout=handle if stdout is None else stdout,
                          stderr=sp.STDOUT if stdout is None else sp.PIPE, timeout=1800)
            if stdout is not None:
                handle.write(proc.stderr)
        return proc.returncode

    def diagnostizieren(modul, log, sonde, umg=None):
        sonde.write_text(DIAGNOSE.replace('@MODUL@', modul), encoding='utf-8')
        code = laufen([lean, '-DwarningAsError=true', sonde], log, umg=umg)
        saetze, axiome, ende = [], [], []
        for line in log.read_text(encoding='utf-8', errors='replace').splitlines():
            line = re.sub(r'^.+?:\d+:\d+: info: ', '', line, count=1)
            if line.startswith('MV_ROW '):
                saetze.append(json.loads(line[7:]))
            elif line.startswith('MV_DECLARED_AXIOM '):
                axiome.append(json.loads(line[17:]))
            elif re.fullmatch(r'MV_END (\d+)', line):
                ende.append(line[7:])
        ok = code == 0 and ende == [str(len(saetze))] and len({s['name'] for s in saetze}) == len(saetze)
        return ok, saetze, axiome

    def tor_pruefen(zeile, row):
        """Ein Tor besteht nur dann als rot, wenn es aus dem in der Liste vorgesehenen Grund rot ist (tore_erwartet).
        Ein Tor der Negativbasis (tore_basis) wird zusaetzlich nachsichtig gebaut, damit Kettenglieder es importieren
        koennen; seine eigene Pruefung schreibt deshalb an einen anderen Ort und raeumt die Basis nicht weg."""
        modul, erwartet = zeile['modul'], zeile['tor_erwartet']
        rel = Path(*modul.split('.')).with_suffix('.olean')
        umg = umgebung(zeile)
        if zeile['negativbasis']:
            ziel = zeile['negativ'][0] / rel
            ziel.parent.mkdir(parents=True, exist_ok=True)
            log = out / 'logs' / f"{zeile['kennung']}.basis.log"
            start = time.time()
            code = laufen([lean, '-j1', '-R', zeile['wurzel'], '-o', ziel, zeile['quelle']], log, umg=umg)
            row.update(basis_exit=code, basis_log_sha256=sha(log.read_bytes()), basis_sekunden=round(time.time() - start, 1))
            if code != 0 or not ziel.is_file():
                return row | {'status': 'NEGATIVBASIS_NICHT_GEBAUT', 'tor_erwartet': erwartet}
        wohnort = out / 'torpruefung' if zeile['negativbasis'] else (zeile['negativ'][0] if zeile['negativ'] else out / 'bau')
        ziel = wohnort / rel
        for alt in (ziel, ziel.with_suffix('.ilean')):
            alt.unlink(missing_ok=True)
        ziel.parent.mkdir(parents=True, exist_ok=True)
        log = out / 'logs' / f"{zeile['kennung']}.compile.log"
        start = time.time()
        code = laufen([lean, '-j1', '-DwarningAsError=true', '-R', zeile['wurzel'], '-o', ziel, zeile['quelle']], log, umg=umg)
        row.update(exit=code, compile_log_sha256=sha(log.read_bytes()), olean_sha256=None,
                   sekunden=round(time.time() - start, 1), tor_erwartet=erwartet)
        bild = [re.sub(r'^.*?\.lean:', '', z)[:240] for z in log.read_text(encoding='utf-8', errors='replace').splitlines()
                if ': error' in z]
        row['fehlerbild'] = bild[:8]
        if isinstance(erwartet, dict):
            # Das Rot liegt in der Axiombasis: Das Tor kompiliert gegen die Negativbasis, und die Volldiagnose findet
            # genau die genannten Axiome ausserhalb der erlaubten.
            if code != 0:
                return row | {'status': 'TOR_FALSCHES_FEHLERBILD', 'abweichung': 'kompiliert gegen die Negativbasis nicht'}
            audit_log, sonde = out / 'logs' / f"{zeile['kennung']}.audit.log", out / 'sonden' / f"{zeile['kennung']}.lean"
            ok, saetze, axiome = diagnostizieren(modul, audit_log, sonde, umg=umg)
            fremd = sorted({a for s in saetze for a in s['axioms']} - erlaubt)
            row.update(audit_log_sha256=sha(audit_log.read_bytes()), axiome=fremd, theoreme=len(saetze))
            if not ok or fremd != sorted(set(erwartet['axiome'])):
                return row | {'status': 'TOR_FALSCHES_FEHLERBILD', 'abweichung': f'Axiome außerhalb der erlaubten: {fremd}' if ok else 'Volldiagnose scheitert'}
            return row | {'status': 'OFFEN_ERWARTET_ROT', 'fehlerbild': [f"Axiome außerhalb der erlaubten Menge: {', '.join(fremd)}"]}
        if code == 0:
            raise RuntimeError(f"Tor ist gruen geworden und gehoert geprueft: {zeile['id']}")
        fehlend = [t for t in (erwartet if isinstance(erwartet, list) else [erwartet]) if not any(t in z for z in bild)]
        if fehlend:
            return row | {'status': 'TOR_FALSCHES_FEHLERBILD', 'fehlende_teile': fehlend}
        return row | {'status': 'OFFEN_ERWARTET_ROT'}

    def verarbeiten(zeile):
        modul, rolle = zeile['modul'], zeile['rolle']
        kennung = zeile['kennung']
        quelle, olean = zeile['quelle'], zeile['ordner'] / Path(*modul.split('.')).with_suffix('.olean')
        row = {k: zeile[k] for k in ('id', 'gruppe', 'modul', 'rolle', 'pfad', 'importe', 'korrekturen', 'grund')}
        row.update(name=zeile['name'], source_sha256=sha(quelle.read_bytes()), gegen=zeile['gegen'],
                   bauordner=zeile['ordner'].relative_to(out).as_posix())
        if rolle == 'ausgenommen':
            return row | {'status': 'AUSGENOMMEN'}
        if rolle in ('identisch', 'vorlage'):
            # vorlaeufig; der Nachlauf am Laufende vergleicht den Hash mit dem streng geprueften Ziel (oder der Herkunftsliste)
            return row | {'status': 'IDENTISCH_STRENG' if rolle == 'identisch' else 'VORLAGE_GEPRUEFT', 'ziel': zeile['ziel']}
        if rolle == 'tor':
            return tor_pruefen(zeile, row)
        for alt in (olean, olean.with_suffix('.ilean')):
            alt.unlink(missing_ok=True)
        olean.parent.mkdir(parents=True, exist_ok=True)
        log = out / 'logs' / f'{kennung}.compile.log'
        start = time.time()
        code = laufen([lean, '-j1', '-DwarningAsError=true', '-R', zeile['wurzel'], '-o', olean, quelle], log, umg=umgebung(zeile))
        row.update(exit=code, compile_log_sha256=sha(log.read_bytes()), olean_sha256=sha(olean.read_bytes()) if olean.is_file() else None,
                   sekunden=round(time.time() - start, 1))
        if rolle == 'kontrolle':
            audit_log, sonde = out / 'logs' / f'{kennung}.audit.log', out / 'sonden' / f'{kennung}.lean'
            ok, saetze, axiome = diagnostizieren(modul, audit_log, sonde)
            # `#print axioms` druckt ein Axiom mit kurzem Namen, wenn sein Namensraum offen ist; erwartet sind volle Namen.
            # Die Volldiagnose fuehrt je Satz die volle Axiombasis; auch sie muss der Erwartung genau entsprechen.
            vollauf = lambda a: next((d for d in axiome if d.endswith('.' + a)), a)
            erwartet = {n: sorted(a) for n, a in zeile['ziel']['erwartet'].items()}
            gedruckt = {n: sorted(vollauf(a) for a in liste_) for n, liste_ in aufgeloest(log.read_text(encoding='utf-8', errors='replace'))}
            kernel = {s['name']: sorted(s['axioms']) for s in saetze}
            frei = sorted(set(axiome) - erlaubt - {a for w in erwartet.values() for a in w})
            row.update(audit_log_sha256=sha(audit_log.read_bytes()), deklarierte_axiome=axiome, abfrage_axiome=gedruckt,
                       kernel_abfragen=kernel)
            if code != 0 or not ok or frei or gedruckt != erwartet or kernel != erwartet:
                return row | {'status': 'KONTROLLE_ABGELEHNT', 'freie_axiome': frei, 'ziel': zeile['ziel']}
            return row | {'status': 'KONTROLLE_BESTANDEN', 'theoreme': len(saetze), 'ziel': zeile['ziel']}
        if code != 0 or not olean.is_file():
            return row | {'status': 'FEHLGESCHLAGEN'}
        audit_log, sonde = out / 'logs' / f'{kennung}.audit.log', out / 'sonden' / f'{kennung}.lean'
        ok, saetze, axiome = diagnostizieren(modul, audit_log, sonde, umg=umgebung(zeile))
        row.update(audit_log_sha256=sha(audit_log.read_bytes()), deklarierte_axiome=axiome)
        if not ok:
            return row | {'status': 'DIAGNOSE_FEHLER'}
        fremd = sorted({a for s in saetze for a in s['axioms']} - erlaubt)
        text = quelle.read_text(encoding='utf-8')
        gefragt = AXIOM_FRAGE.findall(ohne_kommentare(text))
        gedruckt = aufgeloest(log.read_text(encoding='utf-8', errors='replace'))
        namen = {s['name'] for s in saetze}
        # Saetze, die im Quelltext stehen (theoreme zaehlen zusaetzlich automatisch erzeugte Hilfssaetze)
        quelldatei_saetze = QUELLSATZ.findall(ohne_kommentare(text))
        fehlen = sorted(n for n in set(quelldatei_saetze)
                        if not any(t == n or t.endswith('.' + n) for t in namen))
        if fehlen:
            return row | {'status': 'DIAGNOSE_FEHLER', 'nicht_gefunden': fehlen}
        if fremd or axiome:
            return row | {'status': 'AXIOM_AUSSERHALB', 'fremde_axiome': fremd}
        saetze.sort(key=lambda s: s['name'])
        typen = out / 'typen' / f'{kennung}.json'
        typen.write_text(json.dumps(saetze, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
        alle = [s['name'] for s in saetze]
        row.update(theoreme=len(saetze), quelldatei_saetze=len(set(quelldatei_saetze)), privat=sum(n.startswith('_private.') for n in alle), abfragen=len(gefragt),
                   deklarationen=[n for n, _ in gedruckt if n in namen], fremdabfragen=sorted({n for n, _ in gedruckt if n not in namen}),
                   abfrage_axiome=dict(gedruckt), typen_sha256=sha(typen.read_bytes()))
        status = {'basis': 'STRENG_DIAGNOSE', 'fassung': 'STRENG_FASSUNG'}.get(rolle, 'STRENG_NANODA')
        if not alle:
            return row | {'status': status, 'nanoda': 0}
        export = out / 'export' / f'{kennung}.ndjson'
        export_log = out / 'logs' / f'{kennung}.export.log'
        cfg = out / 'export' / f'{kennung}.json'
        nano_log = out / 'logs' / f'{kennung}.nano.log'
        with export_slots:
            try:
                with export.open('wb') as ziel:
                    ecode = laufen([tools / 'leanexport', modul, '--', *alle], export_log, stdout=ziel, umg=umgebung(zeile))
                row.update(export_sha256=sha_datei(export), export_bytes=export.stat().st_size,
                           export_log_sha256=sha_datei(export_log))
                if ecode != 0 or not row['export_bytes']:
                    return row | {'status': 'EXPORT_FEHLER'}
                cfg.write_text(json.dumps(dict(export_file_path=str(export), permitted_axioms=sorted(erlaubt),
                                               unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                                               pp_declars=alle, pp_to_stdout=True)))
                ncode = laufen([tools / 'nanoda_bin', cfg], nano_log)
                row.update(nanoda_config_sha256=sha_datei(cfg), nanoda_log_sha256=sha_datei(nano_log))
                if ncode != 0 or not nanoda_namen_stimmen(alle, nano_log.read_text(encoding='utf-8')):
                    return row | {'status': 'NANODA_ABGELEHNT'}
                return row | {'status': status, 'nanoda': len(alle)}
            finally:
                # Ausschliesslich der von diesem Worker erzeugte temporaere Export.
                export.unlink(missing_ok=True)

    def kontrolle():
        """Drei Gegenproben: Axiom muss auffallen, sorry muss rot sein, Nanoda muss ablehnen."""
        sonden, bau = out / 'sonden', out / 'bau'
        (sonden / 'Kontrolle_Axiom.lean').write_text(KONTROLLE_AXIOM, encoding='utf-8')
        (sonden / 'Kontrolle_Nanoda.lean').write_text(KONTROLLE_AXIOM, encoding='utf-8')
        (sonden / 'Kontrolle_Sorry.lean').write_text(KONTROLLE_SORRY, encoding='utf-8')
        kompilieren = lambda name: laufen([lean, '-DwarningAsError=true', '-R', sonden, '-o', bau / f'{name}.olean', sonden / f'{name}.lean'],
                                         out / 'logs' / f'{name}.compile.log')
        code = kompilieren('Kontrolle_Axiom')
        ok, saetze, _ = diagnostizieren('Kontrolle_Axiom', out / 'logs' / 'Kontrolle_Axiom.audit.log', sonden / 'Kontrolle_AxiomAudit.lean')
        apex = {s['name']: s['axioms'] for s in saetze}.get('archiveApex', [])
        scode = kompilieren('Kontrolle_Sorry')
        sorry_datei = (bau / 'Kontrolle_Sorry.olean').is_file()
        export, cfg = out / 'export' / 'Kontrolle.ndjson', out / 'export' / 'Kontrolle.json'
        ecode = ncode = -1
        if kompilieren('Kontrolle_Nanoda') == 0:
            with export.open('wb') as ziel:
                ecode = laufen([tools / 'leanexport', 'Kontrolle_Nanoda', '--', 'archiveApex'], out / 'logs' / 'Kontrolle.export.log', stdout=ziel)
            cfg.write_text(json.dumps(dict(export_file_path=str(export), permitted_axioms=sorted(erlaubt),
                                           unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                                           pp_declars=['archiveApex'], pp_to_stdout=True)))
            ncode = laufen([tools / 'nanoda_bin', cfg], out / 'logs' / 'Kontrolle_Nanoda.nano.log')
        for alt in (bau / 'Kontrolle_Axiom.olean', bau / 'Kontrolle_Sorry.olean', bau / 'Kontrolle_Nanoda.olean'):
            alt.unlink(missing_ok=True)
        return {'axiom_sichtbar': code == 0 and set(apex) == {'archiveContamination'},
                'sorry_rot': scode != 0 and not sorry_datei,
                'nanoda_lehnt_ab': ecode == 0 and ncode != 0}

    def auflösen(name):
        for nutzer in nutzen[name]:
            rest[nutzer].discard(name)
            if not rest[nutzer]:
                bereit.append(nutzer)

    def arbeit(name):
        try:
            ziel = (zeilen[name]['ordner'], zeilen[name]['modul'])
            if ziel in gleich:
                with namensschloss[ziel]:    # gleiches Bauziel: erst fertig pruefen, dann die naechste Zeile
                    row = verarbeiten(zeilen[name])
            else:
                row = verarbeiten(zeilen[name])
        except Exception as exc:  # ein kaputtes Modul darf den Gesamtlauf nicht verhindern
            row = {'id': name, 'gruppe': zeilen[name]['gruppe'], 'modul': zeilen[name]['modul'], 'rolle': zeilen[name]['rolle'],
                   'pfad': zeilen[name]['pfad'], 'importe': zeilen[name]['importe'], 'status': 'LAUFZEITFEHLER', 'fehler': repr(exc)[:400]}
        with lock:
            ergebnis[name] = row
            if row['status'] not in ERLAUBT:
                defekt.add(name)
                verflucht.update(nutzen[name])
            zustand['aktiv'] -= 1
            zustand['fertig'] += 1
            print(f"{row['status']:<22} {name:<40} {row.get('theoreme', '-'):>4}", flush=True)
            auflösen(name)
            lock.notify_all()

    begonnen = utc()
    need(args.belegverzeichnis is None or re.fullmatch(r'belege/replay-\d{8}', args.belegverzeichnis), '--belegverzeichnis muss belege/replay-JJJJMMTT sein')
    kontrollen = kontrolle()
    print('NEGATIVKONTROLLEN', kontrollen, flush=True)
    need(all(kontrollen.values()), f'Negativkontrollen nicht bestanden: {kontrollen}')
    jobs = max(1, args.jobs)
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        with lock:
            while zustand['fertig'] < len(todo):
                fortschritt = True
                while fortschritt:
                    fortschritt = False
                    for name in list(bereit):
                        bereit.remove(name)
                        if defekt & rest[name] or name in verflucht:
                            fortschritt = True
                            ergebnis[name] = {'id': name, 'gruppe': zeilen[name]['gruppe'], 'modul': zeilen[name]['modul'],
                                              'rolle': zeilen[name]['rolle'], 'pfad': zeilen[name]['pfad'], 'importe': zeilen[name]['importe'],
                                              'status': 'ABHAENGIGKEIT_FEHLT'}
                            defekt.add(name)
                            zustand['fertig'] += 1
                            verflucht.update(nutzen[name])
                            print(f"{'ABHAENGIGKEIT_FEHLT':<22} {name:<40}", flush=True)
                            auflösen(name)
                        elif zustand['aktiv'] < jobs:
                            fortschritt = True
                            zustand['aktiv'] += 1
                            pool.submit(arbeit, name)
                        else:
                            bereit.append(name)
                if zustand['fertig'] < len(todo):
                    need(zustand['aktiv'] > 0 or bereit, f"Ablaufplan steckt: {sorted(todo - set(ergebnis))}")
                    lock.wait()
    rows = sorted(ergebnis.values(), key=lambda r: r['id'])
    # Nachlauf: Doppelgaben und Vorlagen sind erst durch den Vergleich mit dem streng geprueften Ziel erledigt.
    nach_id = {r['id']: r for r in rows}
    nach_pfad = {r['pfad']: r for r in rows if r['rolle'] in ('forschung', 'nachtrag', 'basis', 'fassung')}
    herkunft = json.loads((ROOT / data['herkunft']).read_text(encoding='utf-8'))['dateien'] if data.get('herkunft') else []
    for r in rows:
        if r['rolle'] == 'identisch':
            ziel = nach_id.get(r['ziel'])
            if ziel is None or ziel['status'] not in STRENG or ziel['source_sha256'] != r['source_sha256']:
                r['status'] = 'IDENTISCH_UNBELEGT'
        elif r['rolle'] == 'vorlage':
            if not any(e['sha256_original'] == r['source_sha256'] and e['repo'] in nach_pfad and nach_pfad[e['repo']]['status'] in STRENG
                       for e in herkunft):
                r.update(status='VORLAGE_UNGEBUNDEN')
    bekannt = {}
    for r in rows:
        if r['status'] in ERLAUBT and 'typen_sha256' in r:
            for s in json.loads((out / 'typen' / f"{kennung(r['id'])}.json").read_text(encoding='utf-8')):
                bekannt[s['name']] = sorted(s['axioms'])
    for r in rows:
        if r['status'] in ERLAUBT and 'abfrage_axiome' in r and r['rolle'] != 'kontrolle':
            # Jede Abfrage muss vom Kernel aufgeloest worden sein und dieselbe Axiombasis zeigen wie die Volldiagnose
            # (ein Pruefaufbau hat keine Typdatei; seine Abfragen sind beim Pruefen gegen die Erwartung geprueft worden)
            falsch = sorted(n for n, a in r['abfrage_axiome'].items() if bekannt.get(n) != sorted(a))
            if len(r['abfrage_axiome']) != r['abfragen'] or falsch or len(r['deklarationen']) + len(r['fremdabfragen']) != r['abfragen']:
                r.update(status='AXIOMABFRAGE_UNBEKANNT', unbekannte_abfragen=falsch)
    gezaehlt = [r for r in rows if r['rolle'] in ('forschung', 'nachtrag')]
    zahlen = {'gruppen': len({r['gruppe'] for r in gezaehlt}), 'module': len(gezaehlt),
              'deklarationen': sum(len(r.get('deklarationen', [])) for r in gezaehlt),
              'theoreme': sum(r.get('theoreme', 0) for r in gezaehlt),
              'nanoda': sum(r.get('nanoda', 0) for r in gezaehlt),
              'quelldatei_saetze': sum(r.get('quelldatei_saetze', 0) for r in gezaehlt),
              'basis': sum(r['rolle'] == 'basis' for r in rows), 'tore': sum(r['rolle'] == 'tor' for r in rows),
              'fassungen': sum(r['status'] == 'STRENG_FASSUNG' for r in rows), 'identisch': sum(r['status'] == 'IDENTISCH_STRENG' for r in rows),
              'vorlagen': sum(r['status'] == 'VORLAGE_GEPRUEFT' for r in rows),
              'kontrollen': sum(r['status'] == 'KONTROLLE_BESTANDEN' for r in rows),
              'ausgenommen': sum(r['status'] == 'AUSGENOMMEN' for r in rows)}
    need(sha_datei(Path(__file__)) == werkzeug and args.liste.read_bytes() == eingabe,
         'Modulliste oder Replay-Werkzeug waehrend des Laufs geaendert')
    kaputt = sorted(r['id'] for r in rows if r['status'] not in ERLAUBT)
    quittung = {'status': 'ABGESCHLOSSEN' if not kaputt else 'FEHLGESCHLAGEN', 'lean': version,
                'begonnen_utc': begonnen, 'beendet_utc': utc(), 'bibliothek_revisionen': pins,
                'werkzeug_sha256': {n: sha((tools / n).read_bytes()) for n in ('lean', 'leanexport', 'nanoda_bin')},
                'mathlib_olean_sha256': {str((lib / 'Mathlib.olean').relative_to(packages)): sha_datei(lib / 'Mathlib.olean') for lib in libs if (lib / 'Mathlib.olean').is_file()},
                'negativkontrollen': kontrollen, 'umfang': sorted(args.nur) or 'alle', 'modulliste_sha256': sha(eingabe),
                'replay_sha256': werkzeug, 'nanoda_umfang': 'alle_theoreme',
                'kontrolllogs_sha256': {p.name: sha(p.read_bytes()) for p in sorted((out / 'logs').glob('Kontrolle_*.log'))},
                'belegverzeichnis': args.belegverzeichnis,
                'zahlen': zahlen, 'fehlgeschlagen': kaputt, 'module': rows}
    (out / 'quittung.json').write_text(json.dumps(quittung, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
    (out / 'nanoda.json').write_text(json.dumps(gezaehlt, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
    shutil.rmtree(out / 'export')
    print('REPLAY', quittung['status'], json.dumps(zahlen), 'fehlgeschlagen:', kaputt, flush=True)
    sys.exit(1 if kaputt else 0)


if __name__ == '__main__':
    main()
