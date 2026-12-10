#!/usr/bin/env python3
"""Fassungsabgleich: jede Lean-Datei der gelisteten Ortsordner liegt bytegleich im Repo.

    python3 -IB tools/verify_versions.py [--check]

Die Ortsordner liegen außerhalb des Repos (Wurzel und Pfade stehen in der Abgleichsdatei). Ohne --check – nur
dort, wo sie vorhanden sind – liest das Werkzeug jeden Ordner, sucht zu jeder Lean-Datei die bytegleiche im Repo
und schreibt quellen/ssz-vorlagen/fassungen-v1-bis-v11/ABGLEICH.json. Mit --check wird nichts geschrieben:
  - jede gespeicherte Repo-Datei existiert noch und hat den festgehaltenen SHA-256;
  - jede Datei ist gedeckt: Sie ist selbst Quelle des strikten Replays, oder sie ist Vorlage mit
    Herkunftseintrag, deren Fassung Quelle des strikten Replays ist;
  - die festgehaltene Zählung stimmt mit dieser Einordnung;
  - sind die Ortsordner vorhanden, müssen sie noch genau den gespeicherten Bestand ergeben; fehlen sie
    (frischer Klon, CI), wird nur die Repo-Seite geprüft.
Der Abgleich ist kein Beweis: Er sagt, wo eine Datei liegt und ob eine strenge Prüfung sie deckt.
"""
import argparse
import hashlib
import json
import subprocess as sp
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUSGABE = ROOT / 'quellen/ssz-vorlagen/fassungen-v1-bis-v11/ABGLEICH.json'
STAND, WURZEL = '2026-12-10', '/home/error/Dokumente/'
# Reihenfolge wie in der Liste des Nutzers vom 10.12.2026
ORDNER = ['SSZ_V24/formal', 'SSZ_V23/formal', 'SSZ_V22/formal', 'SSZ_V21/formal', 'SSZ_V20/formal', 'SSZ_V19/formal',
          'SSZ_V18/formal', 'SSZ_V17/formal', 'SSZ_V16/formal', 'SSZ_V15_Back_to_the_Core/core/CarmenCore',
          'SSZ_Carmen_Core_Lean_0.1/CarmenCore', 'V13/originalarchive/SSZ_Lean_Formalisierung/lean', 'V13/originalarchive/lean',
          'V13/originalarchive/SSZ_Lean_Formalisierung_v4/lean', 'V13/originalarchive/SSZ_Lean_Formalisierung_v5/lean',
          'V13/originalarchive/SSZ_Lean_Formalisierung_v6/lean', 'V13/originalarchive/SSZ_Lean_Formalisierung_v7/lean',
          'V13/originalarchive/SSZ_Lean_Formalisierung_v8/lean', 'V13/originalarchive/SSZ_Lean_Formalisierung_v9/lean',
          'V13/originalarchive/SSZ_Lean_Formalisierung_v10/lean', 'V13/originalarchive/SSZ_Lean_Formalisierung_v11/lean',
          'lean', 'V11-Fortsetzung/SSZ_Lean_Formalisierung_v11/lean', 'SSZ_Lean_Formalisierung_v12/lean']
VORZUG = ('quellen/ssz-vorlagen/', 'forschung/', 'quellen/', 'projekte/', 'eigen/')


def need(ok, reason):
    if not ok:
        raise SystemExit('VERSIONS_FAIL ' + reason)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def text(data):
    return json.dumps(data, ensure_ascii=False, indent=1) + '\n'


def repo_dateien(root):
    """{SHA-256: [Repo-Pfade]} aller Dateien des Repos (im Git-Baum über den Index einschließlich neuer Dateien, sonst Dateisystem)."""
    root = Path(root)
    if (root / '.git').exists():
        namen = sp.run(['git', '-C', str(root), 'ls-files', '-z', '--cached', '--others', '--exclude-standard'],
                       capture_output=True, check=True).stdout.decode().split('\0')
    else:
        namen = [p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file() and '.git' not in p.parts]
    funde = {}
    ziel = AUSGABE.relative_to(ROOT).as_posix()      # die Abgleichsdatei selbst ist kein Vergleichsgegenstand
    for name in namen:
        p = root / name
        if name and name != ziel and p.is_file():
            funde.setdefault(sha(p.read_bytes()), []).append(name)
    return {k: sorted(v, key=lambda n: (VORZUG.index(next((v for v in VORZUG if n.startswith(v)), 'eigen/')), n))
            for k, v in funde.items()}


def sammeln(root, wurzel=WURZEL, ordner=ORDNER, index=None):
    """Den Abgleich aus den Ortsordnern bilden; None, wenn die Wurzel auf diesem Rechner nicht vorhanden ist."""
    wurzel = Path(wurzel)
    if not wurzel.is_dir():
        return None
    index = repo_dateien(root) if index is None else index
    funde, pfade = {}, []
    for rel in ordner:
        base = wurzel / rel
        need(base.is_dir(), f'missing local folder: {rel}')
        dateien = sorted(p for p in base.rglob('*.lean') if '.lake' not in p.parts)
        need(dateien, f'no Lean file in local folder: {rel}')
        pfade.append({'pfad': rel, 'dateien': len(dateien)})
        for p in dateien:
            h = sha(p.read_bytes())
            funde.setdefault(h, {'sha256': h, 'name': p.name, 'repo': None, 'orte': []})['orte'].append(p.relative_to(wurzel).as_posix())
    eintraege = []
    for h in sorted(funde):
        e = funde[h]
        need(h in index, f'Lean file missing from the repo: {e["orte"][0]}')
        e['repo'] = index[h][0]
        eintraege.append(e)
    return {'stand': STAND, 'wurzel': str(wurzel), 'ordner': pfade, 'zahlen': None, 'dateien': eintraege}


def deckung(root, eintraege):
    """Je Eintrag 'STRENG' (selbst Replay-Quelle) oder 'VORLAGE' (Fassung mit Herkunftseintrag ist Replay-Quelle)."""
    root = Path(root)
    quittung = json.loads((root / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))
    liste = json.loads((root / 'forschung/module.json').read_text(encoding='utf-8'))
    streng = {r['source_sha256'] for r in quittung['module'] if r['status'].startswith('STRENG')}
    herkunft = json.loads((root / liste['herkunft']).read_text(encoding='utf-8'))['dateien']
    fassung_von = {e['sha256_original']: sha((root / e['repo']).read_bytes()) for e in herkunft}
    arten = {}
    for e in eintraege:
        if e['sha256'] in streng:
            arten[e['sha256']] = 'STRENG'
        elif fassung_von.get(e['sha256']) in streng:
            arten[e['sha256']] = 'VORLAGE'
        else:
            arten[e['sha256']] = None
    return arten


def pruefen(root, bericht):
    """Die gespeicherte Abgleichsdatei gegen das Repo prüfen; liefert die Einordnung je Datei."""
    arten = deckung(root, bericht['dateien'])
    for e in bericht['dateien']:
        p = Path(root) / e['repo']
        need(p.is_file() and sha(p.read_bytes()) == e['sha256'], f'stored repo file differs: {e["repo"]}')
        need(arten[e['sha256']] is not None, f'file not covered by the strict replay: {e["orte"][0]}')
    need(len({e['sha256'] for e in bericht['dateien']}) == len(bericht['dateien']), 'duplicate file in stored comparison')
    soll = {'ordner': len(bericht['ordner']), 'vorkommen': sum(len(e['orte']) for e in bericht['dateien']),
            'verschieden': len(bericht['dateien']), 'streck': sum(a == 'STRENG' for a in arten.values()),
            'vorlage': sum(a == 'VORLAGE' for a in arten.values())}
    need(bericht['zahlen'] == soll, f'stored counts are stale: {bericht["zahlen"]} vs {soll}')
    return soll


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen sind Fehler')
    args = parser.parse_args()
    if args.check:
        need(AUSGABE.is_file(), 'stored comparison missing: ' + AUSGABE.relative_to(ROOT).as_posix())
        bericht = json.loads(AUSGABE.read_text(encoding='utf-8'))
        z = pruefen(ROOT, bericht)
        frisch = sammeln(ROOT)
        if frisch is None:
            print('Herkunftsordner nicht vorhanden; nur die Repo-Seite geprüft.')
        else:
            frisch['zahlen'] = z
            need(frisch == bericht, 'stored comparison is stale')
    else:
        bericht = sammeln(ROOT)
        need(bericht is not None, 'local folders are not available on this machine')
        arten = deckung(ROOT, bericht['dateien'])
        need(all(arten.values()), 'file not covered by the strict replay: ' +
             str([e['orte'][0] for e in bericht['dateien'] if not arten[e['sha256']]])[:300])
        bericht['zahlen'] = {'ordner': len(bericht['ordner']), 'vorkommen': sum(len(e['orte']) for e in bericht['dateien']),
                             'verschieden': len(bericht['dateien']), 'streck': sum(a == 'STRENG' for a in arten.values()),
                             'vorlage': sum(a == 'VORLAGE' for a in arten.values())}
        AUSGABE.write_text(text(bericht), encoding='utf-8')
        z = bericht['zahlen']
    print(f"VERSIONS_OK {z['ordner']} folders; {z['vorkommen']} file occurrences; {z['verschieden']} distinct files; "
          f"{z['streck']} strict sources; {z['vorlage']} drafts whose corrected version is a strict source")
    return 0


if __name__ == '__main__':
    sys.exit(main())
