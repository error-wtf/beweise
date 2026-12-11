"""Generate and verify the research module register (forschung/REGISTER.md) from the replay receipt.

Sources of truth: forschung/module.json (which Lean files belong to which group and in which role) and
forschung/belege/quittung.json (written by forschung/replay.py after a strict compile, a full axiom diagnosis of
every theorem and a Nanoda check). Without --check the register is written after all verifications pass. With
--check nothing is written, and any drift fails the release gate:
  - a source whose bytes no longer match the receipt, or a listed file that is missing;
  - a Lean file under forschung/ or under a source root of module.json (own source sets under eigen/)
    that module.json does not list (an unregistered proof); the only exception are the proof attempts of the
    nine target dossiers under forschung/abdeckung/dossiers/beweisversuche/, each of which needs its own
    compile log and is listed in the register as "not in the replay";
  - a module list edited after the replay (its hash is recorded in the receipt);
  - a replay that is not complete, failed negative controls, a module that is not in an allowed state,
    or a gate ("tore") that is not red;
  - stored evidence (compile/Nanoda logs, elaborated types) that differs from the hashes in the receipt,
    or type evidence that contradicts the receipt (number of theorems, names, allowed axioms);
  - an axiom query that the replay did not resolve (own theorem of the module, or a theorem diagnosed elsewhere);
  - a gate or excluded module without a stated reason, or a correction entry that names a module outside its group;
  - a provenance list that names a file outside the replay, a corrected source without a provenance entry, or an
    original kept in the repo (or in a named Git revision) whose bytes no longer match the recorded hash.
  - a stale count marker in forschung/PRUEFSTAND.md, or a register page that differs from the regenerated one.
Two pages are generated: forschung/REGISTER.md (modules, hashes, counts) and forschung/SATZREGISTER.md
(every theorem with its elaborated type and axiom basis). No Lean build happens here; both report exactly
what the receipt and the stored type evidence certify.
"""
import argparse
import hashlib
import json
import re
import subprocess as sp
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LISTE = ROOT / 'forschung/module.json'
QUITTUNG = ROOT / 'forschung/belege/quittung.json'
OUTPUT = ROOT / 'forschung/REGISTER.md'
SAETZE = ROOT / 'forschung/SATZREGISTER.md'
INDEX = ROOT / 'forschung/SATZINDEX.json'
STATUS = ROOT / 'forschung/PRUEFSTAND.md'
AXIOMZEILE = re.compile(r"'([^'\n]+)' (?:depends on axioms: \[([^\[\]]*)\]|does not depend on any axioms)$")
MARKER = re.compile(r'<!--\s*research-register:\s*gruppen=(\d+)\s+module=(\d+)\s+deklarationen=(\d+)\s+theoreme=(\d+)\s*-->')
GEZAHLT = ('forschung', 'nachtrag')
# Beweisversuche der Einzeldossiers (forschung/abdeckung/dossiers/): Arbeitsstand außerhalb des Replays; jeder braucht
# sein Compile-Protokoll mit Endecode neben der Datei.
VERSUCHE = 'forschung/abdeckung/dossiers/beweisversuche/'
ROLLEN = {'forschung': 'Forschung', 'nachtrag': 'Nachtrag', 'basis': 'Basis (Abhängigkeit oder Kontrolle)', 'tor': 'Tor (offen)',
          'ausgenommen': 'ausgenommen (mit Begründung)',
          'fassung': 'Fassung (streng geprüft unter Hilfsname)', 'identisch': 'Doppelgabe (bytegleich mit streng geprüftem Modul)',
          'vorlage': 'Vorlage (Original einer korrigierten Fassung)', 'kontrolle': 'Prüfaufbau (erwartete Axiombasis gezeigt)'}
STATUSSEN = {'forschung': {'STRENG_NANODA'}, 'nachtrag': {'STRENG_NANODA'}, 'basis': {'STRENG_DIAGNOSE'},
             'tor': {'OFFEN_ERWARTET_ROT'}, 'ausgenommen': {'AUSGENOMMEN'},
             'fassung': {'STRENG_FASSUNG'}, 'identisch': {'IDENTISCH_STRENG'}, 'vorlage': {'VORLAGE_GEPRUEFT'},
             'kontrolle': {'KONTROLLE_BESTANDEN'}}
MIT_GRUND = ('tor', 'ausgenommen', 'fassung', 'vorlage', 'identisch', 'kontrolle')


def need(ok, reason):
    if not ok:
        raise SystemExit('RESEARCH_REGISTER_FAIL ' + reason)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def kennung(name):
    return name.replace('/', '__').replace('.', '_')


def aufgeloest(text):
    """Die `#print axioms`-Zeilen eines Compile-Protokolls als (vom Kernel aufgeloester Name, Axiome); wie im Replay."""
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


def load_liste(path=LISTE):
    data = json.loads(Path(path).read_text(encoding='utf-8'))
    ids = [g['id'] for g in data['gruppen']]
    need(data['gruppen'] and len(set(ids)) == len(ids), 'group ids must be unique and non-empty')
    return data


def load_receipt(path=QUITTUNG):
    receipt = json.loads(Path(path).read_text(encoding='utf-8'))
    rows = receipt.get('module')
    need(isinstance(rows, list) and rows, 'receipt must hold a non-empty list of modules')
    for row in rows:
        need({'id', 'gruppe', 'modul', 'rolle', 'pfad', 'source_sha256', 'status'} <= set(row), 'receipt row lacks fields: ' + str(row)[:80])
        need(len(row['source_sha256']) == 64, 'receipt hash must be 64 hex characters: ' + row['id'])
    ids = [row['id'] for row in rows]
    need(len(set(ids)) == len(ids), 'duplicate module in receipt')
    return receipt


def erwartete(liste):
    """{id: (rolle, pfad-oder-None)} aus der Modulliste; Tore und Ausgenommene eingeschlossen."""
    result = {}
    for gruppe in liste['gruppen']:
        rollen = {}
        for eintrag in gruppe.get('module', []):
            name = eintrag if isinstance(eintrag, str) else eintrag['modul']
            rollen[name] = 'forschung' if isinstance(eintrag, str) else eintrag.get('rolle', 'forschung')
        rollen.update({t: 'tor' for t in gruppe.get('tore', [])})
        rollen.update({m: 'ausgenommen' for m in gruppe.get('ausgenommen', {})})
        rollen.update({m: 'fassung' for m in gruppe.get('fassungen', {})})
        rollen.update({m: 'vorlage' for m in gruppe.get('vorlagen', {})})
        rollen.update({m: 'identisch' for m in gruppe.get('identisch', {})})
        rollen.update({m: 'kontrolle' for m in gruppe.get('kontrollen', {})})
        for name, rolle in rollen.items():
            need(f"{gruppe['id']}/{name}" not in result, f'module listed twice: {gruppe["id"]}/{name}')
            result[f"{gruppe['id']}/{name}"] = rolle
    return result


def verify_receipt(receipt, liste, listen_hash=None):
    """Der Lauf muss vollständig, gegen genau diese Modulliste und mit bestandenen Kontrollen gelaufen sein."""
    need(receipt.get('status') == 'ABGESCHLOSSEN', 'replay is not complete: ' + str(receipt.get('status')))
    need(receipt.get('fehlgeschlagen') == [], 'replay lists failed modules: ' + str(receipt.get('fehlgeschlagen'))[:200])
    kontrollen = receipt.get('negativkontrollen', {})
    need(set(kontrollen) == {'axiom_sichtbar', 'sorry_rot', 'nanoda_lehnt_ab'} and all(kontrollen.values()),
         'negative controls missing or failed: ' + str(kontrollen))
    aktueller = sha(LISTE.read_bytes()) if listen_hash is None else listen_hash
    need(receipt.get('modulliste_sha256') == aktueller, 'module.json changed after the replay')
    need(receipt.get('replay_sha256') == sha((ROOT / 'forschung/replay.py').read_bytes()), 'replay tool changed after the replay')
    erwartet = erwartete(liste)
    # Ein Pruefstueck mit `gegen` steht je Gegenstand einmal in der Quittung (Kennung `Gruppe/Name@Gegenstand`); Liste ist der Name.
    ist = {row['id'].split('@')[0]: row['rolle'] for row in receipt['module']}
    need(all(row['rolle'] == ist[row['id'].split('@')[0]] for row in receipt['module']), 'a check script is listed with different roles')
    need(ist == erwartet, f'replay/list drift: missing from receipt {sorted(set(erwartet) - set(ist))[:6]}, '
                          f'not in list {sorted(set(ist) - set(erwartet))[:6]}, role differs '
                          f'{sorted(k for k in set(ist) & set(erwartet) if ist[k] != erwartet[k])[:6]}')
    for row in receipt['module']:
        need(row['status'] in STATUSSEN[row['rolle']], f"module not in an allowed state: {row['id']} {row['status']}")
        if row['rolle'] in GEZAHLT:
            need(row.get('theoreme', 0) >= len(row.get('deklarationen', [])) and row.get('nanoda', 0) == row.get('theoreme', 0) - row.get('privat', 0)
                 and 0 <= row.get('quelldatei_saetze', 0) <= row.get('theoreme', 0), f'theorem/Nanoda counts inconsistent: {row["id"]}')
    for row in receipt['module']:
        if row['rolle'] in MIT_GRUND:
            grund = row.get('grund')
            if row['rolle'] == 'kontrolle' and grund is None:
                # Der Lauf 13 schreibt die Begruendung eines Pruefaufbaus nicht in die Zeile; sie steht im Listeneintrag,
                # an den die Quittung ueber den Hash der Modulliste gebunden ist.
                eintrag = next(g for g in liste['gruppen'] if g['id'] == row['gruppe'])['kontrollen'][row['name']]
                grund = eintrag['grund']
            need(isinstance(grund, str) and grund.strip(), f'gate, excluded module, version, twin, template or control without a reason: {row["id"]}')
        need(isinstance(row.get('korrekturen', []), list) and all(k['art'] in ('Aussage', 'Deklaration', 'Beweis', 'Sonde') and k['text'].strip()
                                                                for k in row.get('korrekturen', [])), f'invalid correction entry: {row["id"]}')
    tore = [row for row in receipt['module'] if row['rolle'] == 'tor']
    need(all(row['status'] == 'OFFEN_ERWARTET_ROT' and not row.get('olean_sha256') for row in tore), 'a gate is not red')
    zahlen = receipt.get('zahlen', {})
    gezaehlt = [row for row in receipt['module'] if row['rolle'] in GEZAHLT]
    soll = {'gruppen': len({row['gruppe'] for row in gezaehlt}), 'module': len(gezaehlt),
            'deklarationen': sum(len(row.get('deklarationen', [])) for row in gezaehlt),
            'theoreme': sum(row.get('theoreme', 0) for row in gezaehlt), 'nanoda': sum(row.get('nanoda', 0) for row in gezaehlt),
            'quelldatei_saetze': sum(row.get('quelldatei_saetze', 0) for row in gezaehlt),
            'basis': sum(row['rolle'] == 'basis' for row in receipt['module']), 'tore': len(tore),
            'fassungen': sum(row['status'] == 'STRENG_FASSUNG' for row in receipt['module']),
            'identisch': sum(row['status'] == 'IDENTISCH_STRENG' for row in receipt['module']),
            'vorlagen': sum(row['status'] == 'VORLAGE_GEPRUEFT' for row in receipt['module']),
            'kontrollen': sum(row['status'] == 'KONTROLLE_BESTANDEN' for row in receipt['module']),
            'ausgenommen': sum(row['status'] == 'AUSGENOMMEN' for row in receipt['module'])}
    need(zahlen == soll, f'counts in receipt differ from its rows: {zahlen} vs {soll}')


def verify_sources(rows, root=ROOT):
    for row in rows:
        path = root / row['pfad']
        need(path.is_file(), 'source missing: ' + row['pfad'])
        need(sha(path.read_bytes()) == row['source_sha256'], 'source bytes differ from receipt: ' + row['id'])


def verify_provenanz(receipt, root=ROOT, herkunft=None):
    """Herkunftsliste (Pfad steht in module.json): jede eingetragene Repo-Datei ist Replay-Quelle, jede korrigierte
    Quelle hat einen Eintrag, und eine im Repo oder in einer genannten Git-Revision liegende Vorlage hat noch den
    festgehaltenen Hash."""
    pfad = Path(herkunft or root / load_liste()['herkunft']) if not isinstance(herkunft, dict) else None
    data = herkunft if pfad is None else json.loads(pfad.read_text(encoding='utf-8'))
    eintraege = data['dateien']
    repos = [e['repo'] for e in eintraege]
    need(repos == sorted(set(repos)), 'provenance list has duplicates or is unsorted')
    pfade = {row['pfad'] for row in receipt['module']}
    need(set(repos) <= pfade, f'provenance entry is not a replay source: {sorted(set(repos) - pfade)[:4]}')
    need({row['pfad'] for row in receipt['module'] if row.get('korrekturen')} <= set(repos), 'corrected source without provenance entry')
    for e in eintraege:
        need(len(e['sha256_original']) == 64, 'provenance hash must be 64 hex characters: ' + e['repo'])
        if e['fundort'].startswith('lokale'):
            continue
        original = Path(root) / e['original']
        if e['fundort'].startswith('Git'):
            if (Path(root) / '.git').exists():   # in einem Git-Archiv gibt es keine Revision; dann bleibt nur der Hash
                roh = sp.run(['git', '-C', str(root), 'show', f"{e['fundort'].split()[1]}:{e['original']}"], check=True, capture_output=True).stdout
                need(sha(roh) == e['sha256_original'], f'provenance original mismatch (Git): {e["repo"]}')
        else:
            need(original.is_file() and sha(original.read_bytes()) == e['sha256_original'], f'provenance original mismatch: {e["repo"]}')
    return len(eintraege)


def quellmodule(liste, root=ROOT):
    """{Gruppen-ID: {Modulname: Repo-Pfad}} der .lean-Dateien unter den Quellwurzeln der Modulliste, wie der Replay
    sie einzieht (nur/ohne beachtet). Liegt ein Modul in mehreren Quellen einer Gruppe, gewinnt die spaetere."""
    root = Path(root)
    funde = {}
    for gruppe in liste['gruppen']:
        module = funde.setdefault(gruppe['id'], {})
        for quelle in gruppe['quellen']:
            wurzel = root / quelle['wurzel']
            need(wurzel.is_dir(), f'source root missing: {quelle["wurzel"]}')
            for datei in sorted(wurzel.rglob('*.lean')):
                rel = datei.relative_to(root).as_posix()
                if '.lake' in datei.parts or 'nur' in quelle and rel not in quelle['nur']:
                    continue
                if any(rel.startswith(ohne) for ohne in quelle.get('ohne', [])):
                    continue
                module['.'.join(datei.relative_to(wurzel).with_suffix('').parts)] = rel
    return funde


def beweisversuche(root=ROOT):
    """Beweisversuche der Einzeldossiers unter VERSUCHE: {Pfad: Endecode oder None}. Sie sind nicht im Replay, sondern
    werden bei Bedarf gegen die Bauausgaben eines abgeschlossenen Replays kompiliert; das Protokoll (<Name>.compile.log)
    liegt neben der Datei: erste Zeile „QUELLE <SHA-256 der übersetzten Datei>“, je Mitmodul eine Zeile
    „MITMODUL <Name> <SHA-256 seiner Datei>“, letzte Zeile „ENDE <Code>“. Ohne Protokoll oder Endecode ist ein Versuch ein
    unregistrierter Beweis (None). Ein Protokoll mit Endecode muss zum Stand der Dateien passen: Die Quellangabe gleich der
    Datei, und jedes erfolgreich übersetzte Mitmodul desselben Ordners mit seinem Stand aufgeführt (sonst ValueError)."""
    root = Path(root)
    funde, koepfe = {}, {}
    for p in sorted((root / VERSUCHE).rglob('*.lean')):
        log = p.with_name(p.stem + '.compile.log')
        zeilen = log.read_text(encoding='utf-8', errors='replace').splitlines() if log.is_file() else []
        letzte = zeilen[-1].removeprefix('ENDE ').strip() if zeilen else ''
        funde[p.relative_to(root).as_posix()] = int(letzte) if letzte.isdigit() else None
        koepfe[p] = [z.split() for z in zeilen if z.startswith(('QUELLE ', 'MITMODUL '))]
    for p, kopf in koepfe.items():
        if funde[p.relative_to(root).as_posix()] is None:
            continue
        name = p.relative_to(root).as_posix()
        need([x[1:] for x in kopf if x[0] == 'QUELLE'] == [[sha(p.read_bytes())]], f'compile log does not match the source: {name}')
        mit = {x[1]: x[2] for x in kopf if x[0] == 'MITMODUL' and len(x) == 3}
        for q in sorted(p.parent.glob('*.lean')):
            if q == p:
                continue
            if funde[q.relative_to(root).as_posix()] == 0:
                need(mit.get(q.stem) == sha(q.read_bytes()), f'compile log does not reflect sibling module {q.stem}: {name}')
            else:
                need(q.stem not in mit, f'compile log names sibling module {q.stem} without its own successful log: {name}')
    return funde


def versuchsaxiome(versuche, erlaubt, root=ROOT):
    """Axiomprüfung der übersetzten Beweisversuche: {Pfad: Zahl der Sätze}. Ein Versuch mit Endecode 0 gilt nur als geprüft,
    wenn sein Protokoll kein sorryAx nennt, jede Axiombasis im Protokoll nur aus den erlaubten Axiomen besteht und jeder Satz
    der Datei (theorem/lemma außerhalb von Kommentaren) eine Axiomzeile hat (sonst SystemExit). Übersetzte Versuche sind
    Kernel-geprüft, aber erst diese Prüfung schließt ein hinter einer Fehlerstelle stehendes sorry und nicht gedruckte Sätze aus."""
    root, erlaubt = Path(root), set(erlaubt)
    pruefung = {}
    for pfad, code in versuche.items():
        if code != 0:
            continue
        p = root / pfad
        text = p.with_name(p.stem + '.compile.log').read_text(encoding='utf-8', errors='replace')
        need('sorryAx' not in text, f'translated proof attempt uses sorry: {pfad}')
        basis = {n: {a.strip() for a in b.split(',')} for n, b in
                 re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, flags=re.S)}
        basis.update((n, set()) for n in re.findall(r"'([^']+)' does not depend on any axioms", text))
        fremd = sorted(k for k, b in basis.items() if not b <= erlaubt)
        need(not fremd, f'translated proof attempt depends on other axioms: {fremd[:4]} ({pfad})')
        quelltext = re.sub(r'/-.*?-/|--[^\n]*', '', p.read_text(encoding='utf-8'), flags=re.S)
        saetze = re.findall(r'^\s*(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s+([^\s:({\[\]]+)', quelltext, flags=re.M)
        fehlt = [n for n in saetze if not any(k.split('.')[-1] == n for k in basis)]
        need(not fehlt, f'translated proof attempt without axiom audit line: {fehlt[:4]} ({pfad})')
        pruefung[pfad] = len(saetze)
    return pruefung


def verify_coverage(liste, receipt, root=ROOT):
    """Jede .lean-Datei unter forschung/ ist als Quelle gefuehrt – mit einer benannten Ausnahme: Beweisversuche der
    Einzeldossiers unter VERSUCHE, die nicht im Replay sind und je einen eigenen Compile-Protokoll mit Endecode brauchen.
    Unter den Quellwurzeln der Modulliste (auch ausserhalb von forschung/, z. B. eigene Quellsaetze unter eigen/) ist jede
    Datei als Modul ihrer Gruppe gefuehrt; eine von einer spaeteren Quelle ueberdeckte Datei (Korrektur-Overlay) zaehlt als
    mitgefuehrt. Jede gefuehrte Datei liegt unter forschung/ oder in einem Quellwurzel ihrer Gruppe."""
    root = Path(root)
    gefuehrt = {row['pfad'] for row in receipt['module']}
    vorkommen = {p.relative_to(root).as_posix() for p in (root / 'forschung').rglob('*.lean') if '.lake' not in p.parts}
    versuche = beweisversuche(root)
    need(all(code is not None for code in versuche.values()),
         f'proof attempt without compile log: {sorted(p for p, c in versuche.items() if c is None)[:6]}')
    need(vorkommen - set(versuche) <= gefuehrt, f'unregistered Lean file under forschung/: {sorted(vorkommen - set(versuche) - gefuehrt)[:6]}')
    quellen = quellmodule(liste, root)
    gefuehrte_module = {}
    for row in receipt['module']:
        # Massgebend ist der Name in der Liste (Pfad unter der Quellwurzel), nicht der Bau- und Diagnosename, unter dem
        # Fassungen mit Hilfsname und Pruefstuecke mit `gegen` gebaut werden.
        gefuehrte_module.setdefault(row['gruppe'], set()).add(row.get('name') or row['modul'])
    for gid, module in quellen.items():
        fehlt = sorted(set(module) - gefuehrte_module.get(gid, set()))
        need(not fehlt, f'unregistered Lean file in a source root of group {gid}: {fehlt[:4]}')
    zugehoerig = vorkommen | {pfad for module in quellen.values() for pfad in module.values()}
    need(gefuehrt <= zugehoerig, f'listed Lean file outside forschung/ and the source roots: {sorted(gefuehrt - zugehoerig)[:6]}')


def verify_evidence(receipt, root=ROOT, erlaubt=None):
    """Die abgelegten Rohbelege (Laufprotokolle, Typen) muessen bytegleich zur Quittung sein.
    Zurueck kommen ihre Anzahl und die Saetze je Modul (Name, elaborierter Typ, Axiome) aus den Typendateien."""
    erlaubt = set(load_liste()['axiome']) if erlaubt is None else set(erlaubt)
    name = receipt.get('belegverzeichnis')
    need(isinstance(name, str) and re.fullmatch(r'belege/replay-\d{8}', name), 'receipt names no evidence directory')
    base = root / 'forschung' / name
    geprueft, namen = 0, {}
    for row in receipt['module']:
        if row['rolle'] in ('ausgenommen', 'identisch', 'vorlage'):     # nicht gebaut: kein Protokoll, nichts zu vergleichen
            continue
        k = kennung(row['id'])
        for feld, datei in (('compile_log_sha256', f'logs/{k}.compile.log'), ('typen_sha256', f'typen/{k}.json'),
                            ('nanoda_log_sha256', f'logs/{k}.nano.log'), ('audit_log_sha256', f'logs/{k}.audit.log')):
            if feld in row:
                path = base / datei
                need(path.is_file(), f'evidence file missing: {datei}')
                raw = path.read_bytes()
                need(sha(raw) == row[feld], f'evidence digest mismatch: {datei}')
                if feld == 'typen_sha256':
                    saetze = json.loads(raw)
                    namen[row['id']] = saetze if isinstance(saetze, list) else []
                    need(isinstance(saetze, list) and all(isinstance(s, dict) for s in saetze) and len(saetze) == row.get('theoreme')
                         and [s.get('name') for s in saetze] == sorted({s.get('name') for s in saetze})
                         and all(isinstance(s.get('name'), str) and isinstance(s.get('type'), str) and isinstance(s.get('axioms'), list)
                                 and set(s['axioms']) <= erlaubt for s in saetze),
                         f'type evidence contradicts the receipt: {row["id"]}')
                geprueft += 1
    for name, wert in receipt.get('kontrolllogs_sha256', {}).items():   # Rohbelege der drei Negativkontrollen
        path = base / 'logs' / name
        need(path.is_file(), f'evidence file missing: {name}')
        need(sha(path.read_bytes()) == wert, f'evidence digest mismatch: {name}')
        geprueft += 1
    return geprueft, namen


def verify_queries(receipt, namen, root=ROOT):
    """`#print axioms`-Abfragen: Die Zeilen stehen im abgelegten Compile-Protokoll, mit dem vom Kernel aufgeloesten
    Namen. Eigene Theoreme sind die Schnittstelle des Moduls, fremde muessen in einem anderen Modul diagnostiziert
    sein; jede Abfrage muss dieselbe Axiombasis zeigen wie die Volldiagnose."""
    bekannt = {s['name']: sorted(s['axioms']) for saetze in namen.values() for s in saetze}
    base = Path(root) / 'forschung' / receipt['belegverzeichnis']
    for row in receipt['module']:
        if row['rolle'] in GEZAHLT:
            eigene = {s['name'] for s in namen.get(row['id'], [])}
            fremd = set(row.get('fremdabfragen', []))
            need(set(row.get('deklarationen', [])) <= eigene and fremd <= set(bekannt) and not fremd & eigene,
                 f'axiom query not resolved by the replay: {row["id"]}')
            gedruckt = aufgeloest((base / f'logs/{kennung(row["id"])}.compile.log').read_text(encoding='utf-8', errors='replace'))
            need(len(gedruckt) == row.get('abfragen') and [n for n, _ in gedruckt if n in eigene] == row.get('deklarationen')
                 and {n for n, _ in gedruckt if n not in eigene} == fremd and all(bekannt.get(n) == a for n, a in gedruckt),
                 f'axiom receipts in the compile log contradict the receipt: {row["id"]}')


def verify_marker(zahlen, text=None):
    text = STATUS.read_text(encoding='utf-8') if text is None else text
    found = MARKER.search(text)
    need(found is not None, 'count marker missing in PRUEFSTAND.md')
    assert found is not None
    ist = tuple(int(x) for x in found.groups())
    soll = (zahlen['gruppen'], zahlen['module'], zahlen['deklarationen'], zahlen['theoreme'])
    need(ist == soll, f'count marker {ist} differs from receipt {soll}')


def render(receipt, liste, versuche=None):
    titel = {g['id']: g['titel'] for g in liste['gruppen']}
    zahlen = receipt['zahlen']
    zeilen = [
        '# Register der Forschungsmodule',
        '',
        'Generiert aus der Replay-Quittung [belege/quittung.json](belege/quittung.json) und der Modulliste '
        '[module.json](module.json) durch `tools/build_research_register.py`; `--check` läuft im Release-Tor '
        '(`tools/check_release.py`). Keine handgeschriebene Zeile. Fachliche Einordnung, Grenzen und Korrekturen: '
        '[PRUEFSTAND.md](PRUEFSTAND.md) und [belege/kontrollen.txt](belege/kontrollen.txt).',
        '',
        f"Stand des Laufs: **{receipt['status']}**, {receipt['beendet_utc']}, Lean {re.search(r'version ([^,]+)', receipt['lean']).group(1)}. "
        f"Jedes Modul wurde mit `-DwarningAsError=true` frisch kompiliert, jedes im Modul deklarierte Theorem mit "
        f"elaboriertem Typ und Axiombasis eingelesen ({zahlen['theoreme']} Theoreme, davon {zahlen['quelldatei_saetze']} direkt "
        f"im Quelltext deklariert, der Rest automatisch erzeugte Hilfssätze; {zahlen['nanoda']} öffentliche zusätzlich mit Nanoda "
        f"nachgerechnet) und die `#print axioms`-Zeilen der Quellen vom Kernel aufgelöst ({zahlen['deklarationen']} Abfragen "
        f"eigener Sätze). Erlaubte Axiome: nur `propext`, `Classical.choice`, "
        f"`Quot.sound`; deklarierte Axiome und `sorry` sind ausgeschlossen. Negativkontrollen des Laufs: "
        f"{receipt['negativkontrollen']}. Rohbelege: [{receipt.get('belegverzeichnis', 'belege/')}]"
        f"({receipt.get('belegverzeichnis', '')}).",
        '',
        f"**{zahlen['gruppen']} Gruppen, {zahlen['module']} gezählte Module, {zahlen['basis']} Basisabhängigkeiten, "
        f"{zahlen['tore']} {'offenes Tor' if zahlen['tore'] == 1 else 'offene Tore'}.** Ein Modulbuild ist kein Beweis der physikalischen Zielaussage; "
        f"die Tore bleiben rot, bis die ursprünglichen Zieltypen bewiesen sind. "
        f"Korrekturen gegenüber der Vorlage sind je Modul aufgeführt: **Aussage** (ein Typ wurde geändert oder eine "
        f"falsche Aussage entfernt), **Deklaration** (Binder, Schlüsselwort, Sonde – der Typ ist gleich oder nur "
        f"alpha-äquivalent), **Beweis** (nur Taktiken und Hilfssätze im Beweis).",
        '',
    ]
    for gruppe in sorted({row['gruppe'] for row in receipt['module']}):
        rows = sorted((r for r in receipt['module'] if r['gruppe'] == gruppe), key=lambda r: (r['rolle'] not in GEZAHLT, r['modul']))
        zeilen += [f"## {gruppe} – {titel.get(gruppe, gruppe)}", '',
                   '| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |', '|---|---|---|---:|---:|---:|---|']
        for row in rows:
            satze = f"{row['theoreme']} ({row['quelldatei_saetze']})" if 'quelldatei_saetze' in row else row.get('theoreme', '–')
            fremd = f" ({len(row['fremdabfragen'])} fremd)" if row.get('fremdabfragen') else ''
            zeilen.append(f"| {ROLLEN[row['rolle']]} | `{row['modul']}` | `{row['pfad']}` | {satze} | {row.get('nanoda', '–')} | "
                          f"{len(row.get('deklarationen', []))}{fremd} | `{row['source_sha256']}` |")
        hinweise = [f"- **{k['art']}** `{row['modul']}`: {k['text']}" for row in rows for k in row.get('korrekturen', [])]
        hinweise += [f"- **{ROLLEN[row['rolle']]}** `{row['name'] if 'name' in row else row['modul']}` (Modul `{row['modul']}`): {row['grund']}"
                     for row in rows if row['rolle'] in MIT_GRUND]
        if hinweise:
            zeilen += ['', 'Korrekturen und Ausnahmen:'] + hinweise
        zeilen.append('')
    zeilen += render_versuche(beweisversuche() if versuche is None else versuche, load_liste()['axiome'])
    return '\n'.join(zeilen)


def render_versuche(versuche, erlaubt, root=ROOT):
    """Abschnitt der Beweisversuche: nicht im Replay, je Datei Hashes von Quelle und Protokoll, der Endecode und die Zahl
    der axiomgeprüften Sätze."""
    if not versuche:
        return []
    axiome = versuchsaxiome(versuche, erlaubt, root)
    gut = sum(code == 0 for code in versuche.values())
    zeilen = ['## Beweisversuche der Einzeldossiers (nicht im Replay)', '',
              f'{len(versuche)} Dateien unter `{VERSUCHE}` – Arbeitsstand der Einzeldossiers zu den neun analytischen Zielen '
              f'(`forschung/abdeckung/dossiers/`). Sie sind **nicht Teil des strikten Replays**: kein Nanoda-Lauf, keine '
              f'Typdiagnose, kein Beleg in der Quittung. Jede Datei wurde einzeln gegen die Bauausgaben eines abgeschlossenen '
              f'Replays mit `-DwarningAsError=true` kompiliert; das Protokoll liegt neben der Datei. {gut} Dateien übersetzt, '
              f'{len(versuche) - gut} gescheitert. Axiomprüfung der übersetzten Dateien: {sum(axiome.values())} Sätze in '
              f'{len(axiome)} Dateien, jeder mit Axiomzeile und nur den erlaubten Axiomen ({", ".join(sorted(erlaubt))}). '
              f'Ein übersetzter Versuch ist vom Lean-Kernel geprüft, aber noch kein '
              f'Replay-Beleg; was die Sätze leisten, steht im jeweiligen Dossier. Sie zählen nicht zu den Theoremen des Replays. Dateien mit dem Namen `Kontrolle` sind '
              f'Umgebungskontrollen (Positiv- und Negativprobe der Bauumgebung), keine Beweisversuche.', '',
              '| Datei | SHA-256 der Datei | SHA-256 des Protokolls | Ende | Sätze mit Axiomprüfung |', '|---|---|---|---:|---:|']
    for pfad, code in versuche.items():
        quelldatei = Path(root) / pfad
        protokoll = quelldatei.with_name(quelldatei.stem + '.compile.log')
        zeilen.append(f'| `{pfad}` | `{sha(quelldatei.read_bytes())}` | '
                      f'{f"`{sha(protokoll.read_bytes())}`" if protokoll.is_file() else "–"} | {code if code is not None else "–"} | '
                      f'{axiome.get(pfad, "–")} |')
    zeilen.append('')
    return zeilen


def render_saetze(namen, liste, receipt):
    """Satzregister: je Theorem Modul, elaborierter Typ und Axiombasis aus den Typendateien des Laufs."""
    titel = {g['id']: g['titel'] for g in liste['gruppen']}
    gruppen = {}
    for id_, saetze in namen.items():
        gruppen.setdefault(id_.split('/')[0], []).extend((id_.split('/', 1)[1], s) for s in saetze)
    zelle = lambda text: re.sub(r'\s+', ' ', text).replace('|', '\\|')   # Zeilenumbrueche und Einrueckungen der Ausgabe einebnen
    basis = {row['id'] for row in receipt['module'] if row['rolle'] == 'basis'}
    n_basis = sum(len(namen[i]) for i in basis & set(namen))
    zeilen = [
        '# Satzregister',
        '',
        'Generiert aus den Typendateien des Replays ([belege/quittung.json](belege/quittung.json)) durch '
        '`tools/build_research_register.py`; `--check` läuft im Release-Tor (`tools/check_release.py`). '
        'Keine handgeschriebene Zeile. Je Satz der vom Kernel elaborierte Typ und die Axiome, von denen er '
        'abhängt, gelesen mit `Lean.collectAxioms`. Zugelassen sind nur `propext`, `Classical.choice` und '
        '`Quot.sound`; `sorry` und deklarierte Axiome sind ausgeschlossen. Die Axiombasis sagt nichts über die '
        'Tragweite der Voraussetzungen und über die physikalische Bedeutung – dazu '
        '[PRUEFSTAND.md](PRUEFSTAND.md) und [REGISTER.md](REGISTER.md).',
        '',
        f"Stand des Laufs: {len(gruppen)} Gruppen, {sum(len(v) for v in gruppen.values())} diagnostizierte Theoreme, "
        f"davon {n_basis} in der Basisabhängigkeit (nicht in der Quittung gezählt: {receipt['zahlen']['theoreme']} in den gezählten Modulen). "
        f"Automatisch erzeugte Hilfssätze (z. B. `._proof_1`, `._simp_1_1`, `.eq_1`) stehen mit im Verzeichnis.",
        '',
    ]
    for gruppe in sorted(gruppen):
        zeilen += [f"## {gruppe} – {titel.get(gruppe, gruppe)}", '',
                   '| Satz | Modul | Elaborierter Typ | Axiome |', '|---|---|---|---|']
        for modul, satz in sorted(gruppen[gruppe], key=lambda m_s: (m_s[0], m_s[1]['name'])):
            axiome = ', '.join(satz['axioms']) or '–'
            zeilen.append(f"| `{zelle(satz['name'])}` | `{modul}` | `{zelle(satz['type'])}` | {zelle(axiome)} |")
        zeilen.append('')
    return '\n'.join(zeilen)


def render_index(namen, receipt):
    """Maschinenlesbarer Satzindex: je diagnostiziertem Theorem Modul, Gruppe, elaborierter Typ, Axiome und Status."""
    id_von = {row['id']: row for row in receipt['module']}
    zeilen = []
    for id_, saetze in namen.items():
        row = id_von[id_]
        for s in saetze:
            oeffentlich = not s['name'].startswith('_private.')
            zeilen.append({'name': s['name'], 'gruppe': row['gruppe'], 'modul': row['modul'], 'typ': re.sub(r'\s+', ' ', s['type']),
                           'axiome': s['axioms'], 'status': row['status'] if oeffentlich else 'PRIVAT_NUR_LEAN',
                           'korrekturarten': sorted({k['art'] for k in row.get('korrekturen', [])})})
    return json.dumps(sorted(zeilen, key=lambda z: (z['gruppe'], z['modul'], z['name'])), ensure_ascii=False, indent=1) + '\n'


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='fail if the register is stale or any binding drifted')
    args = parser.parse_args()
    liste = load_liste()
    receipt = load_receipt()
    verify_receipt(receipt, liste)
    verify_sources(receipt['module'])
    verify_coverage(liste, receipt)
    versuche = beweisversuche()
    belege, namen = verify_evidence(receipt)
    verify_queries(receipt, namen)
    herkunft = verify_provenanz(receipt, herkunft=ROOT / liste['herkunft'])
    verify_marker(receipt['zahlen'])
    content = render(receipt, liste, versuche)
    saetze = render_saetze(namen, liste, receipt)
    if args.check:
        need(OUTPUT.exists() and OUTPUT.read_text(encoding='utf-8') == content, 'register page is stale')
        need(SAETZE.exists() and SAETZE.read_text(encoding='utf-8') == saetze, 'theorem register is stale')
        need(INDEX.exists() and INDEX.read_text(encoding='utf-8') == render_index(namen, receipt), 'theorem index is stale')
        z = receipt['zahlen']
        print(f"RESEARCH_REGISTER_OK {z['gruppen']} groups; {z['module']} modules; {z['theoreme']} theorems "
              f"({z['nanoda']} Nanoda); {z['deklarationen']} interface declarations; {z['basis']} basis; {z['tore']} open gates; "
              f'{belege} evidence files and {herkunft} provenance entries bound; source hashes, module list, counts and pages consistent')
    else:
        OUTPUT.write_text(content, encoding='utf-8')
        SAETZE.write_text(saetze, encoding='utf-8')
        INDEX.write_text(render_index(namen, receipt), encoding='utf-8')
        print(f'wrote {OUTPUT.relative_to(ROOT).as_posix()} ({receipt["zahlen"]["module"]} modules) and '
              f'{SAETZE.relative_to(ROOT).as_posix()} ({len(namen)} modules with type evidence)')


if __name__ == '__main__':
    sys.exit(main())
