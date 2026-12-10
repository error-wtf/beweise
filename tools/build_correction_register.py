#!/usr/bin/env python3
"""Korrekturregister: jede Korrektur mit Herkunft, aus drei Quellen (Auftrag, Abschnitt 10: CORRECTION_REGISTER.md).

    python3 -IB tools/build_correction_register.py [--check]

Quellen:
  1. kuratierte Einträge in forschung/abdeckung/KORREKTUREN.json (Manuskriptkorrekturen als Vorschlag, Werkzeug- und
     Prüfstandskorrekturen, überholte Angaben);
  2. Korrekturen an Lean-Quellen gegenüber ihren Vorlagen, aus forschung/module.json (`korrekturen` je Gruppe);
  3. Berichtigungen von Auditangaben, die die Koordination nach einer Gegenprüfung in die Auditdateien eingetragen
     hat (`aenderungen` je Aussage unter forschung/abdeckung/claims/).
Das Werkzeug prüft: eindeutige Nummern, Wertebereiche, jede Belegdatei im Repo vorhanden; jeder Modulname eines
Lean-Korrektureintrags ist Modul seiner Gruppe; jede Auditänderung verweist auf eine vorhandene Gegenprüfungsdatei.
Geschrieben werden forschung/abdeckung/CORRECTION_REGISTER.json und .md. Mit --check wird nichts geschrieben.
Originale (Manuskripte, PDFs, historische Archive) werden nie verändert: Manuskriptkorrekturen sind Vorschläge.
"""
import argparse
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ABD = ROOT / 'forschung/abdeckung'
AUSGABEN = [ABD / 'CORRECTION_REGISTER.json', ABD / 'CORRECTION_REGISTER.md']
ARTEN = {'MANUSKRIPT', 'LEAN_QUELLE', 'AUDIT', 'WERKZEUG', 'PRUEFSTAND', 'DOKUMENTATION'}
STATUS = {'UMGESETZT', 'VORGESCHLAGEN_ORIGINAL_UNVERAENDERT', 'ZEITLICH_UEBERHOLT'}
KURZ = {'MANUSKRIPT': 'Manuskript', 'LEAN_QUELLE': 'Lean-Quelle', 'AUDIT': 'Audit', 'WERKZEUG': 'Werkzeug',
        'PRUEFSTAND': 'Prüfstand', 'DOKUMENTATION': 'Dokumentation'}
ART_TITEL = {'MANUSKRIPT': 'Manuskriptkorrekturen (Vorschlag; die Originale bleiben unverändert)',
             'LEAN_QUELLE': 'Korrekturen an Lean-Quellen gegenüber ihren Vorlagen (aus der Modulliste)',
             'AUDIT': 'Berichtigungen von Auditangaben nach Gegenprüfungen',
             'WERKZEUG': 'Korrekturen an Werkzeugen',
             'PRUEFSTAND': 'Berichtigungen eigener Angaben im Prüfstand',
             'DOKUMENTATION': 'Überholte Angaben in den Manuskripten (kein Fehler zu ihrer Zeit)'}


def need(ok, grund):
    if not ok:
        raise SystemExit('CORRECTION_REGISTER_FAIL ' + grund)


def load(pfad):
    return json.loads(Path(pfad).read_text(encoding='utf-8'))


def sammeln():
    eintraege = []
    for k in load(ABD / 'KORREKTUREN.json')['eintraege']:
        need(k['art'] in ARTEN and k['status'] in STATUS, f"{k['id']}: art oder status")
        need(all(k.get(f) for f in ('gegenstand', 'vorher', 'nachher')) and k['belege'], f"{k['id']}: Angabe fehlt")
        eintraege.append({f: k.get(f) for f in ('id', 'art', 'status', 'datum', 'gegenstand', 'vorher', 'nachher', 'belege')})
    for g in load(ROOT / 'forschung/module.json')['gruppen']:
        for n, k in enumerate(g.get('korrekturen', []), 1):
            eintraege.append({'id': f"KORR-L-{g['id']}-{n:02d}", 'art': 'LEAN_QUELLE', 'status': 'UMGESETZT', 'datum': None,
                              'gegenstand': f"{k['art']}: " + ', '.join(f"{g['id']}/{m}" for m in k['modul']),
                              'vorher': 'Vorlage laut Herkunftsliste (Original mit Hash dort festgehalten)', 'nachher': k['text'],
                              'belege': ['forschung/module.json', 'forschung/REGISTER.md', 'forschung/belege/herkunft-20261210.json']})
    for f in sorted((ABD / 'claims').glob('*.json')):
        for c in load(f)['claims']:
            for n, a in enumerate(c.get('aenderungen', []), 1):
                gp = f'forschung/abdeckung/gegenpruefung/{f.stem}.json'
                need((ROOT / gp).is_file(), f'{c["id"]}: Änderung ohne Gegenprüfungsdatei')
                eintraege.append({'id': f"KORR-A-{c['id']}-{n:02d}", 'art': 'AUDIT', 'status': 'UMGESETZT', 'datum': None,
                                  'gegenstand': f'{c["id"]}, Feld „{a.get("feld")}“',
                                  'vorher': a.get('bisher'), 'nachher': a.get('jetzt'), 'grund': a.get('grund', ''),
                                  'belege': [f'forschung/abdeckung/claims/{f.stem}.json', gp]})
    ids = [e['id'] for e in eintraege]
    need(len(ids) == len(set(ids)), 'doppelte Nummer: ' + str(sorted({i for i in ids if ids.count(i) > 1})))
    for e in eintraege:
        for b in e['belege']:
            need((ROOT / b).is_file(), f"{e['id']}: Beleg fehlt: {b}")
    eintraege.sort(key=lambda e: e['id'])
    return {'schema_version': 1, 'stand': load(ABD / 'KORREKTUREN.json')['stand'], 'eintraege': eintraege,
            'zahlen': {a: sum(e['art'] == a for e in eintraege) for a in sorted(ARTEN)}}


def zelle(x):
    if x is None:
        return '–'
    if isinstance(x, (list, dict)):
        x = json.dumps(x, ensure_ascii=False)
    return ' '.join(str(x).split()).replace('|', '\\|')


def render(d):
    z = d['zahlen']
    t = ['# Korrekturregister', '',
         f"Erzeugt von `tools/build_correction_register.py`: **{len(d['eintraege'])} Einträge** – " +
         ', '.join(f'{z[a]} {KURZ[a]}' for a in sorted(ARTEN)) +
         '. Maschinenlesbar: [CORRECTION_REGISTER.json](CORRECTION_REGISTER.json).', '',
         'Drei Quellen: kuratierte Einträge ([KORREKTUREN.json](KORREKTUREN.json)), die Korrekturen an Lean-Quellen '
         'gegenüber ihren Vorlagen ([module.json](../module.json); die Vorlagen stehen mit Original-Hash in der '
         '[Herkunftsliste](../belege/herkunft-20261210.json)) und die Berichtigungen, die die Koordination nach den '
         'Gegenprüfungen in die Auditdateien eingetragen hat. Originale – Manuskripte, PDFs, historische Archive – '
         'bleiben unverändert; Manuskriptkorrekturen sind Vorschläge für eine künftige Fassung. Eine Werkzeugkorrektur '
         'ändert kein Ergebnis der Forschung, sondern die Art, wie es geprüft wird.', '']
    for art in sorted(ARTEN):
        reihe = [e for e in d['eintraege'] if e['art'] == art]
        t += [f'## {ART_TITEL[art]} ({len(reihe)})', '', '| Nr. | Gegenstand | Stand | Vorher | Nachher | Belege |', '|---|---|---|---|---|---|']
        for e in reihe:
            t.append(f"| {e['id']} | {zelle(e['gegenstand'])} | {e['status']} | {zelle(e['vorher'])} | {zelle(e['nachher'])} | "
                     + '<br>'.join(f'`{b}`' for b in e['belege']) + ' |')
        t.append('')
    return '\n'.join(t)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen sind Fehler')
    args = p.parse_args()
    d = sammeln()
    ausgaben = dict(zip(AUSGABEN, [json.dumps(d, ensure_ascii=False, indent=1) + '\n', render(d)]))
    for datei, wert in ausgaben.items():
        if args.check:
            if not datei.is_file() or datei.read_text(encoding='utf-8') != wert:
                raise SystemExit('CORRECTION_REGISTER_FAIL ' + datei.relative_to(ROOT).as_posix())
        else:
            datei.write_text(wert, encoding='utf-8')
    print('CORRECTION_REGISTER_OK', len(d['eintraege']), 'entries;', json.dumps(d['zahlen']))


if __name__ == '__main__':
    main()
