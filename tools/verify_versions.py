#!/usr/bin/env python3
"""Fassungsabgleich: die 24 historischen Ortsordner vom 10.12.2026 mit ihren damaligen Lean-Dateien.

    python3 -IB tools/verify_versions.py [--check]

Die Ortsordner liegen außerhalb des Repos (Wurzel und Pfade stehen in der Abgleichsdatei). Ohne --check – nur
dort, wo sie vorhanden sind – liest das Werkzeug jeden Ordner, sucht zu jeder damaligen Lean-Datei die bytegleiche im Repo
und schreibt quellen/ssz-vorlagen/fassungen-v1-bis-v11/ABGLEICH.json. Mit --check wird nichts geschrieben:
  - jede gespeicherte Repo-Datei existiert noch und hat den festgehaltenen SHA-256;
  - jede Datei ist gedeckt: Sie ist selbst Quelle des strikten Replays, oder sie ist Vorlage mit
    Herkunftseintrag, deren Fassung Quelle des strikten Replays ist;
  - die festgehaltene Zählung stimmt mit dieser Einordnung;
  - der Aufbau der Abgleichsdatei stimmt (aufbau): Felder, Stand, Wurzel und Ordnerliste des Werkzeugs, jede
    Ortsangabe liegt in einem gelisteten Ordner und trägt den Namen ihres Eintrags, die Vorkommen je Ordner sind
    richtig gezählt, die Einträge sind nach SHA-256 geordnet;
  - sind die Ortsordner vorhanden, müssen sie noch genau den gespeicherten Bestand ergeben; fehlen sie
    (frischer Klon, CI), wird die Lage der Dateien außerhalb des Repos nicht nachgeprüft; das nennt die Schlusszeile.
Unter lean/ liegen zusätzlich drei später entpackte Verzeichnisse. Wir prüfen deren Dateinamen und Inhalte
getrennt gegen die beiden festgeschriebenen ZIP-Bestände. Fremde Dateien und abweichende Inhalte scheitern.
Für diese Nachträge ist das eine Integritätsprüfung. Die 285 historischen Vorkommen bleiben unverändert.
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
FELDER = {'stand', 'wurzel', 'ordner', 'zahlen', 'dateien'}
EINTRAGSFELDER = {'sha256', 'name', 'repo', 'orte'}
NICHT_NACHGEPRUEFT = '; AUF DIESEM RECHNER NICHT NACHGEPRUEFT: Ortsangaben (Lage der Dateien außerhalb des Repos)'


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


# Je Verzeichnis die Anzahl und der SHA-256 des sortierten Verzeichnisses seiner Lean-Dateien.
# Grundlage sind die Mitglieder von 11.12.2026.zip (m0-pruefung, m1) und quellen.zip (quellen).
# Ein neuer Name, Umbenennen oder ein fehlendes bzw. geändertes Byte verändert den Hash.
NACHTRAEGE = {
    'm0-pruefung': (16, '5afb7c68c9c555fa9edd0a0e3fef50d35a1200e3f06677a5c070f9832e356ab4'),
    'm1': (1471, '8a2562f62532de3c8ff6e497f707c15a503a0c767cb163e29e33582a296af72a'),
    'quellen': (190, '0195c0dd9f6ba70e2f72de76d8f764d08bb4ec35d7d269c9c0107e8064f4587a'),
}


def nachtraege_pruefen(base, dateien, soll=NACHTRAEGE):
    """Prüft nur die drei bekannten Zusatzbestände. Die übrigen Pfade bleiben im historischen Abgleich."""
    erfasst = {}
    for name, (anzahl, digest) in soll.items():
        ordner = base / name
        if not ordner.exists() and not ordner.is_symlink():
            continue
        need(ordner.is_dir() and not ordner.is_symlink(), f'invalid supplementary directory: {name}')
        pfade = [p for p in dateien if p.is_relative_to(ordner)]
        need(len(pfade) == anzahl, f'supplementary Lean file count differs: {name}')
        zeilen = []
        for p in pfade:
            need(p.is_file() and not p.is_symlink(), f'invalid supplementary file: {p.name}')
            zeilen.append((p.relative_to(base).as_posix(), sha(p.read_bytes())))
        inhalt = ''.join(f'{rel}\0{h}\n' for rel, h in sorted(zeilen))
        need(sha(inhalt.encode('utf-8')) == digest, f'supplementary paths or contents differ: {name}')
        erfasst[name] = anzahl
    return erfasst


def sammeln(root, wurzel=WURZEL, ordner=ORDNER, index=None, *, nachtraege=None):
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
        if rel == 'lean':
            erfasst = nachtraege_pruefen(base, dateien)
            if nachtraege is not None:
                nachtraege.update(erfasst)
            dateien = [p for p in dateien if p.relative_to(base).parts[0] not in erfasst]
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


def ordner_index(pfad, ordner=ORDNER):
    """Nummer des Ortsordners, in dem ein Pfad liegt; None außerhalb aller."""
    return next((i for i, rel in enumerate(ordner) if pfad.startswith(rel + '/')), None)


def aufbau(bericht, ordner=ORDNER):
    """Den Aufbau der gespeicherten Abgleichsdatei prüfen – das, was auch ohne Ortsordner feststeht. Ob eine Datei
    wirklich an dem genannten Ort liegt, prüft nur ein Rechner mit den Ortsordnern (sammeln)."""
    need(isinstance(bericht, dict) and set(bericht) == FELDER, 'unexpected fields in stored comparison')
    need(bericht['stand'] == STAND and bericht['wurzel'] == str(Path(WURZEL)), 'stored date or root differs')
    need(isinstance(bericht['ordner'], list) and all(isinstance(o, dict) for o in bericht['ordner'])
         and [o['pfad'] for o in bericht['ordner']] == ordner and all(set(o) == {'pfad', 'dateien'} for o in bericht['ordner']),
         'stored folder list differs from the list of the tool')
    vorkommen = [0] * len(ordner)
    for e in bericht['dateien']:
        need(isinstance(e, dict) and set(e) == EINTRAGSFELDER and isinstance(e['orte'], list) and e['orte']
             and all(isinstance(o, str) for o in e['orte']), 'unexpected fields or no local place in a stored entry')
        stellen = [ordner_index(o) for o in e['orte']]
        need(None not in stellen, 'local path outside the listed folders: '
             + next((o for o, i in zip(e['orte'], stellen) if i is None), ''))
        need(stellen == sorted(stellen), 'local places of a stored entry are not in folder order')
        need(all(Path(o).name == e['name'] for o in e['orte']), 'file name differs between a stored entry and its local places')
        for i in stellen:
            vorkommen[i] += 1
    need(vorkommen == [o['dateien'] for o in bericht['ordner']] and min(vorkommen) > 0, 'stored file counts of the folders are stale')
    need([e['sha256'] for e in bericht['dateien']] == sorted(e['sha256'] for e in bericht['dateien']), 'stored entries are not sorted by SHA-256')


def pruefen(root, bericht):
    """Die gespeicherte Abgleichsdatei gegen das Repo prüfen (Inhalt, Zählung, Aufbau); liefert die Zählung."""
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
    aufbau(bericht)
    return soll


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen sind Fehler')
    args = parser.parse_args()
    nachtraege = {}
    if args.check:
        need(AUSGABE.is_file(), 'stored comparison missing: ' + AUSGABE.relative_to(ROOT).as_posix())
        bericht = json.loads(AUSGABE.read_text(encoding='utf-8'))
        z = pruefen(ROOT, bericht)
        frisch = sammeln(ROOT, nachtraege=nachtraege)
        if frisch is None:
            print('Herkunftsordner nicht vorhanden; geprueft sind Repo-Seite, Zaehlung und Aufbau der Abgleichsdatei, '
                  'nicht die Lage der Dateien außerhalb des Repos.')
        else:
            frisch['zahlen'] = z
            need(frisch == bericht, 'stored comparison is stale')
    else:
        bericht = sammeln(ROOT, nachtraege=nachtraege)
        need(bericht is not None, 'local folders are not available on this machine')
        arten = deckung(ROOT, bericht['dateien'])
        need(all(arten.values()), 'file not covered by the strict replay: ' +
             str([e['orte'][0] for e in bericht['dateien'] if not arten[e['sha256']]])[:300])
        bericht['zahlen'] = {'ordner': len(bericht['ordner']), 'vorkommen': sum(len(e['orte']) for e in bericht['dateien']),
                             'verschieden': len(bericht['dateien']), 'streck': sum(a == 'STRENG' for a in arten.values()),
                             'vorlage': sum(a == 'VORLAGE' for a in arten.values())}
        AUSGABE.write_text(text(bericht), encoding='utf-8')
        z = bericht['zahlen']
        frisch = bericht
    if nachtraege:
        print('SUPPLEMENT_INTEGRITY_OK', sum(nachtraege.values()), 'additional Lean files, paths and bytes checked',
              nachtraege, '(outside the historical replay count)')
    print(f"VERSIONS_OK {z['ordner']} folders; {z['vorkommen']} file occurrences; {z['verschieden']} distinct files; "
          f"{z['streck']} strict sources; {z['vorlage']} drafts whose corrected version is a strict source"
          + ('' if frisch is not None else NICHT_NACHGEPRUEFT))
    return 0


if __name__ == '__main__':
    sys.exit(main())
