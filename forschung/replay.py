#!/usr/bin/env python3
"""Strikter Replay der in forschung/module.json gefuehrten Lean-Module: Compile, Volldiagnose, Nanoda.

    python3 -IB forschung/replay.py --bin TOOLCHAIN/bin --packages PROJEKT/.lake/packages --out NEUES_VERZEICHNIS
        [--jobs N] [--nur GRUPPE …] [--liste ENTWURF.json] [--belegverzeichnis belege/replay-JJJJMMTT]

Je Modul, in Abhaengigkeitsreihenfolge:
  1. Quelle bytegenau nach --out kopieren und mit -DwarningAsError=true kompilieren; ein .olean muss entstehen.
     Ein `sorry` ist in Lean nur eine Warnung – strikt gemacht macht er den Lauf rot.
  2. Volldiagnose: jedes im Modul deklarierte Theorem mit elaboriertem Typ und Axiombasis lesen.
     Erlaubt sind nur die Axiome aus module.json; deklarierte Axiome sind verboten.
     `#print axioms`-Zeilen der Quelle werden aufgeloest: Abfragen eigener Theoreme zaehlen als
     Schnittstelle, Abfragen fremder Theoreme (Audit-Dateien) muessen am Laufende in der Vereinigung
     aller diagnostizierten Theoreme vorkommen.
  3. Nanoda: alle oeffentlichen Theoreme exportieren (leanexport) und mit nanoda_bin nachrechnen lassen.
Tore bleiben rot: ein als "tore" gefuehrtes Modul MUSS scheitern; kompiliert es, bricht der Lauf ab.
Vorab drei Negativkontrollen: eingeschmuggeltes Axiom, `sorry`, Nanoda-Ablehnung.
Rollen neben module/tore/ausgenommen (je Gruppe, alle mit Angabe in der Liste):
  fassungen  {Name: Text}     byteverschiedene Fassung eines Moduls: wird unter dem Hilfsnamen fassungen.f<Hash12>.<Blatt>
                             denselben drei Schichten unterzogen (STRENG_FASSUNG) – der flache Name ist anderswo vergeben,
                             und ein Hash-Präfix ist als Lean-Bezeichner ungueltig. Auch Module, deren Name mit einer Ziffer
                             beginnt, bauen unter einem Hilfsnamen.
  identisch  {Name: Gruppe/Modul}   bytegleiche Doppelgabe: per SHA-256 gegen das streng gepruefte Modul nachgewiesen.
  vorlagen   {Name: Text}    Original einer dokumentierten Korrektur: per Herkunftsliste (sha256_original) an die korrigierte,
                             streng gepruefte Fassung gebunden.
  kontrollen {Name: {erwartet: {Satz: [Axiome]}, grund: Text}}   Pruefaufbau mit eigener Axiomdeklaration: Compile und
                             Volldiagnose muessen genau die erwartete Axiombasis je Abfrage zeigen (KONTROLLE_BESTANDEN).
`#print axioms` zaehlt nur ausserhalb von Kommentaren (ohne_kommentare). Fuehren mehrere Gruppen denselben Modulnamen
(Sie teilen sich das Bauziel bau/<Name>.olean), darf ihn kein Modul importieren, und diese Module laufen nacheinander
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
    """Eine Zeile je Lean-Datei: Gruppe, Modul, Rolle und Herkunftspfad im Repo."""
    zeilen = {}
    for gruppe in data['gruppen']:
        ziel, herkunft, ablage = einziehen(gruppe, out)
        rollen, ziele = {}, {}
        for eintrag in gruppe.get('module', []):
            name = eintrag if isinstance(eintrag, str) else eintrag['modul']
            need(name not in rollen, f"Modul doppelt gefuehrt: {gruppe['id']}/{name}")
            rollen[name] = 'forschung' if isinstance(eintrag, str) else eintrag.get('rolle', 'forschung')
        rollen.update({t: 'tor' for t in gruppe.get('tore', [])})
        rollen.update({m: 'ausgenommen' for m in gruppe.get('ausgenommen', {})})
        for schluessel, rolle in (('fassungen', 'fassung'), ('vorlagen', 'vorlage')):
            for name in gruppe.get(schluessel, {}):
                need(name not in rollen, f"Modul doppelt gefuehrt: {gruppe['id']}/{name}")
                rollen[name] = rolle
        for name, ziel_id in gruppe.get('identisch', {}).items():
            need(name not in rollen, f"Modul doppelt gefuehrt: {gruppe['id']}/{name}")
            rollen[name], ziele[name] = 'identisch', ziel_id
        for name, eintrag in gruppe.get('kontrollen', {}).items():
            need(name not in rollen and set(eintrag) == {'erwartet', 'grund'}, f"Kontrolle ungueltig: {gruppe['id']}/{name}")
            rollen[name], ziele[name] = 'kontrolle', eintrag
        korrekturen = gruppe.get('korrekturen', [])
        need(all(k['art'] in KORREKTURARTEN and k['modul'] and set(k['modul']) <= set(rollen) and k['text'].strip() for k in korrekturen),
             f"ungueltige Korrektur in Gruppe {gruppe['id']}")
        for name, rel in sorted(herkunft.items()):
            need(name in rollen, f"nicht gefuehrte Lean-Datei in Gruppe {gruppe['id']}: {rel}")
            # Grund: Tore und ausgenommene Module brauchen eine Begruendung in der Modulliste
            if rollen[name] == 'ausgenommen':
                grund = gruppe['ausgenommen'][name]
            elif rollen[name] == 'tor':
                grund = gruppe.get('tore_grund', {}).get(name)
                need(grund, f"Tor ohne Grund: {gruppe['id']}/{name}")
            elif rollen[name] in ('fassung', 'vorlage', 'identisch'):
                grund = gruppe[{'fassung': 'fassungen', 'vorlage': 'vorlagen', 'identisch': 'identisch'}[rollen[name]]][name]
            else:
                grund = None
            quelle, bauname = ablage[name], name
            if rollen[name] not in NICHT_GEBAUT and (rollen[name] == 'fassung' or not gueltiger_name(name)):
                # Hilfsname: die Quelle liegt dann unter fassungen/f<Hash12>/<Blatt>.lean im Wurzelordner der Gruppe
                bauname = hilfsname(name, quelle)
                ablage_hilf = ziel / Path(*bauname.split('.')).with_suffix('.lean')
                ablage_hilf.parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(quelle, ablage_hilf)
                quelle = ablage_hilf
            zeile = {'id': f"{gruppe['id']}/{name}", 'gruppe': gruppe['id'], 'modul': bauname,
                     'name': name, 'rolle': rollen[name], 'pfad': rel, 'wurzel': ziel, 'quelle': quelle,
                     'korrekturen': [k for k in korrekturen if name in k['modul']], 'grund': grund,
                     'ziel': ziele.get(name)}
            need(name not in {z['name'] for z in zeilen.values() if z['gruppe'] == gruppe['id']}, f"Duplikat {name}")
            zeilen[zeile['id']] = zeile
        fehlt = sorted(set(rollen) - set(herkunft))
        need(not fehlt, f"gefuehrte, aber fehlende Module in {gruppe['id']}: {fehlt}")
    return zeilen


def abhaengigkeiten(zeilen):
    """Lokale Importe je Modul (gleiche Gruppe zuerst, sonst eindeutiger fremder Modul). `importnamen` haelt die
    gelesenen Namen fuer namensgleichheiten. Ein Name, den mehrere fremde bauende Zeilen tragen, ist mehrdeutig
    und ein Fehler (vorher wurde der Import stumm uebergangen und das Modul lief ohne Warten)."""
    nach_name = {}
    for z in zeilen.values():
        nach_name.setdefault(z['modul'], set()).add(z['id'])
    for z in zeilen.values():
        z['importe'], z['importnamen'] = [], []
        for name in IMPORT.findall(z['quelle'].read_text(encoding='utf-8')):
            if name == z['modul']:
                continue
            eigene = [i['id'] for i in zeilen.values() if i['gruppe'] == z['gruppe'] and i['modul'] == name]
            bauende = [i['id'] for i in zeilen.values() if i['gruppe'] != z['gruppe'] and i['modul'] == name
                       and i['rolle'] != 'ausgenommen']
            if not eigene and len(bauende) > 1:
                raise SystemExit(f"REPLAY_FAIL mehrdeutiger Import {name} in {z['id']}: " + ', '.join(sorted(bauende)))
            treffer = eigene or sorted(bauende)
            if len(treffer) == 1:
                z['importe'].append(treffer[0])
                z['importnamen'].append(name)
        z['importe'], z['importnamen'] = sorted(set(z['importe'])), sorted(set(z['importnamen']))


def namensgleichheiten(zeilen):
    """Modulnamen mehrerer zu bauender Zeilen: {Name: [Zeilen]}. Sie teilen sich das Bauziel und laufen deshalb in
    main nacheinander. Importiert werden darf ein solcher Name von keinem Modul (gleiche Gruppe eingeschlossen):
    Sonst hing die aufgeloeste Fassung von der Reihenfolge ab. Ausgenommene Zeilen bauen nichts und zaehlen nicht."""
    gebaut = {}
    for z in zeilen.values():
        if z['rolle'] != 'ausgenommen':
            gebaut.setdefault(z['modul'], []).append(z['id'])
    gleich = {n: sorted(i) for n, i in gebaut.items() if len(i) > 1}
    for name, zeilen_ids in sorted(gleich.items()):
        nutzer = sorted(z['id'] for z in zeilen.values() if name in z['importnamen'])
        need(not nutzer, f"Modulname in mehreren Gruppen gefuehrt und importiert: {name} ({', '.join(zeilen_ids)}) "
                         f"von {nutzer[:6]}")
    return gleich


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    for name in ('bin', 'packages', 'out'):
        parser.add_argument('--' + name, type=Path, required=True)
    parser.add_argument('--jobs', type=int, default=4)
    parser.add_argument('--nur', action='append', default=[], metavar='GRUPPE', help='diese Gruppe mit ihren Importen')
    parser.add_argument('--belegverzeichnis', default=None, metavar='belege/replay-JJJJMMTT', help='wird in der Quittung als Ablageort der Rohbelege vermerkt')
    parser.add_argument('--liste', type=Path, default=LISTE, metavar='DATEI',
                        help='abweichende Modulliste, etwa ein Entwurf außerhalb des Repos (Voreinstellung forschung/module.json)')
    args = parser.parse_args()
    data = json.loads(args.liste.read_text(encoding='utf-8'))
    erlaubt = set(data['axiome'])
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
    zeilen = tabelle(data, out)
    abhaengigkeiten(zeilen)
    gleich = namensgleichheiten(zeilen)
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

    def laufen(cmd, log, stdout=None, cwd=None):
        with log.open('wb') as handle:
            proc = sp.run(list(map(str, cmd)), cwd=cwd or out, env=env, stdout=handle if stdout is None else stdout,
                          stderr=sp.STDOUT if stdout is None else sp.PIPE, timeout=1800)
            if stdout is not None:
                handle.write(proc.stderr)
        return proc.returncode

    def diagnostizieren(modul, log, sonde):
        sonde.write_text(DIAGNOSE.replace('@MODUL@', modul), encoding='utf-8')
        code = laufen([lean, '-DwarningAsError=true', sonde], log)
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

    def verarbeiten(zeile):
        modul, rolle = zeile['modul'], zeile['rolle']
        kennung = zeile['kennung']
        quelle, olean = zeile['quelle'], out / 'bau' / Path(*modul.split('.')).with_suffix('.olean')
        row = {k: zeile[k] for k in ('id', 'gruppe', 'modul', 'rolle', 'pfad', 'importe', 'korrekturen', 'grund')}
        row.update(name=zeile['name'], source_sha256=sha(quelle.read_bytes()))
        if rolle == 'ausgenommen':
            return row | {'status': 'AUSGENOMMEN'}
        if rolle in ('identisch', 'vorlage'):
            # vorlaeufig; der Nachlauf am Laufende vergleicht den Hash mit dem streng geprueften Ziel (oder der Herkunftsliste)
            return row | {'status': 'IDENTISCH_STRENG' if rolle == 'identisch' else 'VORLAGE_GEPRUEFT', 'ziel': zeile['ziel']}
        for alt in (olean, olean.with_suffix('.ilean')):
            alt.unlink(missing_ok=True)
        olean.parent.mkdir(parents=True, exist_ok=True)
        log = out / 'logs' / f'{kennung}.compile.log'
        start = time.time()
        code = laufen([lean, '-j1', '-DwarningAsError=true', '-R', zeile['wurzel'], '-o', olean, quelle], log)
        row.update(exit=code, compile_log_sha256=sha(log.read_bytes()), olean_sha256=sha(olean.read_bytes()) if olean.is_file() else None,
                   sekunden=round(time.time() - start, 1))
        if rolle == 'tor':
            if code == 0 or olean.is_file():
                raise RuntimeError(f"Tor ist gruen geworden und gehoert geprueft: {zeile['id']}")
            # Das Fehlerbild gehoert in die Quittung: Ein Tor muss aus der vorgesehenen Gruendung rot sein.
            bild = [re.sub(r'^.*?\.lean:', '', z)[:240] for z in log.read_text(encoding='utf-8', errors='replace').splitlines() if ': error' in z]
            return row | {'status': 'OFFEN_ERWARTET_ROT', 'fehlerbild': bild[:3], 'compile_log_sha256': row['compile_log_sha256']}
        if rolle == 'kontrolle':
            audit_log, sonde = out / 'logs' / f'{kennung}.audit.log', out / 'sonden' / f'{kennung}.lean'
            ok, saetze, axiome = diagnostizieren(modul, audit_log, sonde)
            erwartet = {n: sorted(a) for n, a in zeile['ziel']['erwartet'].items()}
            gedruckt = {n: a for n, a in aufgeloest(log.read_text(encoding='utf-8', errors='replace'))}
            frei = sorted(set(axiome) - erlaubt - {a for w in erwartet.values() for a in w})
            row.update(audit_log_sha256=sha(audit_log.read_bytes()), deklarierte_axiome=axiome, abfrage_axiome=gedruckt)
            if code != 0 or not ok or frei or gedruckt != erwartet:
                return row | {'status': 'KONTROLLE_ABGELEHNT', 'freie_axiome': frei}
            return row | {'status': 'KONTROLLE_BESTANDEN', 'theoreme': len(saetze)}
        if code != 0 or not olean.is_file():
            return row | {'status': 'FEHLGESCHLAGEN'}
        audit_log, sonde = out / 'logs' / f'{kennung}.audit.log', out / 'sonden' / f'{kennung}.lean'
        ok, saetze, axiome = diagnostizieren(modul, audit_log, sonde)
        row.update(audit_log_sha256=sha(audit_log.read_bytes()), deklarierte_axiome=axiome)
        if not ok:
            return row | {'status': 'DIAGNOSE_FEHLER'}
        fremd = sorted({a for s in saetze for a in s['axioms']} - erlaubt)
        text = quelle.read_text(encoding='utf-8')
        gefragt = AXIOM_FRAGE.findall(ohne_kommentare(text))
        gedruckt = aufgeloest(log.read_text(encoding='utf-8', errors='replace'))
        namen = {s['name'] for s in saetze}
        # Saetze, die im Quelltext stehen (theoreme zaehlen zusaetzlich automatisch erzeugte Hilfssaetze)
        quelldatei_saetze = QUELLSATZ.findall(text)
        fehlen = sorted(set(quelldatei_saetze) - {n.rsplit('.', 1)[-1] for n in namen})
        if fehlen:
            return row | {'status': 'DIAGNOSE_FEHLER', 'nicht_gefunden': fehlen}
        if fremd or axiome:
            return row | {'status': 'AXIOM_AUSSERHALB', 'fremde_axiome': fremd}
        saetze.sort(key=lambda s: s['name'])
        typen = out / 'typen' / f'{kennung}.json'
        typen.write_text(json.dumps(saetze, ensure_ascii=False, indent=1) + '\n', encoding='utf-8')
        oeffentlich = [s['name'] for s in saetze if not s['name'].startswith('_private.')]
        row.update(theoreme=len(saetze), quelldatei_saetze=len(set(quelldatei_saetze)), privat=len(saetze) - len(oeffentlich), abfragen=len(gefragt),
                   deklarationen=[n for n, _ in gedruckt if n in namen], fremdabfragen=sorted({n for n, _ in gedruckt if n not in namen}),
                   abfrage_axiome=dict(gedruckt), typen_sha256=sha(typen.read_bytes()))
        if rolle == 'basis':
            return row | {'status': 'STRENG_DIAGNOSE'}
        if not oeffentlich:
            return row | {'status': 'STRENG_FASSUNG' if rolle == 'fassung' else 'STRENG_NANODA', 'nanoda': 0}
        export, export_log = out / 'export' / f'{kennung}.ndjson', out / 'logs' / f'{kennung}.export.log'
        with export.open('wb') as ziel:
            ecode = laufen([tools / 'leanexport', modul, '--', *oeffentlich], export_log, stdout=ziel)
        roh = export.read_bytes()
        row.update(export_sha256=sha(roh), export_bytes=len(roh), export_log_sha256=sha(export_log.read_bytes()))
        if ecode != 0 or not roh:
            return row | {'status': 'EXPORT_FEHLER'}
        cfg = out / 'export' / f'{kennung}.json'
        cfg.write_text(json.dumps(dict(export_file_path=str(export), permitted_axioms=sorted(erlaubt),
                                       unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
                                       pp_declars=oeffentlich, pp_to_stdout=True)))
        nano_log = out / 'logs' / f'{kennung}.nano.log'
        ncode = laufen([tools / 'nanoda_bin', cfg], nano_log)
        gedruckt = set(GEDRUCKT.findall(nano_log.read_text(encoding='utf-8', errors='replace')))
        export.unlink()   # nur Pruefsumme und Groesse bleiben; die Datei ist vielfach grosser als das Repo
        row.update(nanoda_config_sha256=sha(cfg.read_bytes()), nanoda_log_sha256=sha(nano_log.read_bytes()))
        if ncode != 0 or not set(oeffentlich) <= gedruckt:
            return row | {'status': 'NANODA_ABGELEHNT'}
        return row | {'status': 'STRENG_FASSUNG' if rolle == 'fassung' else 'STRENG_NANODA', 'nanoda': len(oeffentlich)}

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
            if zeilen[name]['modul'] in gleich:
                with namensschloss[zeilen[name]['modul']]:    # gleiches Bauziel: erst fertig pruefen, dann die naechste Gruppe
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
        if r['status'] in ERLAUBT and 'abfrage_axiome' in r:
            # Jede Abfrage muss vom Kernel aufgeloest worden sein und dieselbe Axiombasis zeigen wie die Volldiagnose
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
    kaputt = sorted(r['id'] for r in rows if r['status'] not in ERLAUBT)
    quittung = {'status': 'ABGESCHLOSSEN' if not kaputt else 'FEHLGESCHLAGEN', 'lean': version,
                'begonnen_utc': begonnen, 'beendet_utc': utc(), 'bibliothek_revisionen': pins,
                'werkzeug_sha256': {n: sha((tools / n).read_bytes()) for n in ('lean', 'leanexport', 'nanoda_bin')},
                'mathlib_olean_sha256': {str(lib / 'Mathlib.olean'): sha((lib / 'Mathlib.olean').read_bytes()) for lib in libs if (lib / 'Mathlib.olean').is_file()},
                'negativkontrollen': kontrollen, 'umfang': sorted(args.nur) or 'alle', 'modulliste_sha256': sha(args.liste.read_bytes()),
                'replay_sha256': sha((ROOT / 'forschung/replay.py').read_bytes()),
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
