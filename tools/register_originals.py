#!/usr/bin/env python3
"""Register der Originalarbeiten von Carmen (Bestandsaufnahme, Punkt INV-05).

    python3 -IB tools/register_originals.py [--check]

Eingabe ist die gepflegte Titelliste forschung/abdeckung/ORIGINALTITEL.json: die 21 in der Quellenliste des Auftrags
genannten Titel mit ihrer Einheit und die zusaetzlich gefundenen Arbeiten. Das Werkzeug prueft jede Angabe und schreibt
forschung/abdeckung/ORIGINALPAPIER_REGISTER.json und .md:
  - die Datei ist vorhanden und hat den SHA-256 aus EINHEITEN.json;
  - der gedruckte Titel steht am Anfang der Textgrundlage (Wort fuer Wort; Grossschreibung und Satzzeichen egal);
  - Dubletten: jeder andere Fundort desselben Inhalts (gleicher SHA-256) in der Quelleninventur;
  - ob ein Exemplar im Repo liegt (laut Inventur) und ob die Einheit eine Auditdatei und eine Gegenpruefung hat.
Mit --check wird nichts geschrieben; Abweichungen sind Fehler. Das Register ist eine Bestandsaufnahme und sagt nichts
darueber, ob eine Arbeit stimmt. Autorenzeilen werden nicht gefuehrt: sie sind Teil der Rechte- und Freigabepruefung.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
ABD = ROOT / 'forschung/abdeckung'
TITEL = ABD / 'ORIGINALTITEL.json'
AUSGABEN = [ABD / 'ORIGINALPAPIER_REGISTER.json', ABD / 'ORIGINALPAPIER_REGISTER.md']


def need(ok, grund):
    if not ok:
        raise SystemExit('ORIGINALS_FAIL ' + grund)


def load(pfad):
    return json.loads(Path(pfad).read_text(encoding='utf-8'))


def sha(pfad):
    return hashlib.sha256(Path(pfad).read_bytes()).hexdigest()


def norm(s):
    return ' '.join(re.sub(r'[^\w]+', ' ', s.lower()).split())


def sammeln():
    titel = load(TITEL)
    einheiten = load(ABD / 'EINHEITEN.json')
    inventar = run_path(str(ROOT / 'tools/build_source_inventory.py'))['load'](ABD / 'COMPLETE_SOURCE_INVENTORY.json')
    fundorte = {}
    for z in inventar['dateien']:
        fundorte.setdefault(z[1], []).append(z)
    gedruckt = titel['gedruckte_titel']

    def eintrag(e):
        d = einheiten[e]
        doc, txt = d['dokument'], d['text']
        need(doc['art'] == 'pdf', f'{e}: keine PDF-Grundlage')
        need(Path(doc['pfad']).is_file(), f'{e}: Datei fehlt: {doc["pfad"]}')
        need(sha(doc['pfad']) == doc['sha256'], f'{e}: SHA-256 weicht von EINHEITEN.json ab')
        need(sha(txt['pfad']) == txt['sha256'], f'{e}: Textgrundlage weicht von EINHEITEN.json ab')
        basis = Path(txt['pfad']).read_text(encoding='utf-8', errors='replace')
        need(norm(gedruckt[e]) in norm(basis[:900]), f'{e}: gedruckter Titel steht nicht am Anfang der Textgrundlage')
        mine = fundorte.get(doc['sha256'], [])
        return {'titel_einheit': d['titel'], 'gedruckter_titel': gedruckt[e], 'pfad': doc['pfad'], 'sha256': doc['sha256'],
                'seiten': doc['seiten'], 'herkunft_laut_inventur': sorted({str(z[6]) for z in mine}),
                'datum_laut_inventur': sorted({z[3] for z in mine if z[3]}),
                'fundorte': [z[0] for z in mine], 'dubletten': [z[0] for z in mine if z[0] != doc['pfad']],
                'im_repo_anzahl': max([z[7] or 0 for z in mine] or [0]),
                'textgrundlage': {'pfad': txt['pfad'], 'zeilen': txt['zeilen']}, 'audit': d['audit'],
                'auditdatei': (ABD / 'claims' / f'{e}.json').is_file(),
                'gegenpruefung': (ABD / 'gegenpruefung' / f'{e}.json').is_file()}

    dateien = {e: eintrag(e) for e in sorted(gedruckt)}
    genannt = [{'titel': g['titel'], 'einheit': g['einheit'], 'fund': g.get('fund', ''),
                'status': 'GEFUNDEN_UNTER_ANDEREM_TITEL' if g.get('fund') else 'GEFUNDEN'} for g in titel['genannt']]
    weitere = [{'einheit': w['einheit']} for w in titel['weitere']]
    benutzt = {g['einheit'] for g in genannt} | {w['einheit'] for w in weitere}
    need(benutzt == set(dateien), f'Einheiten ohne Zuordnung oder Zuordnung ohne Titel: {sorted(benutzt ^ set(dateien))}')
    need(len({g['titel'] for g in genannt}) == len(genannt), 'genannte Titel enthalten Duplikate')
    zahlen = {'genannte_titel': len(genannt), 'gefunden': sum(g['status'] == 'GEFUNDEN' for g in genannt),
              'gefunden_unter_anderem_titel': sum(g['status'] == 'GEFUNDEN_UNTER_ANDEREM_TITEL' for g in genannt),
              'nicht_gefunden': sum(g['einheit'] is None for g in genannt), 'weitere_gefundene': len(weitere),
              'dateien': len(dateien), 'seiten': sum(int(d['seiten']) for d in dateien.values() if str(d['seiten']).isdigit()),
              'dateien_mit_dublette': sum(bool(d['dubletten']) for d in dateien.values()),
              'dubletten_fundorte': sum(len(d['dubletten']) for d in dateien.values()),
              'im_repo': sum(d['im_repo_anzahl'] for d in dateien.values()),
              'mit_auditdatei': sum(d['auditdatei'] for d in dateien.values()),
              'mit_gegenpruefung': sum(d['gegenpruefung'] for d in dateien.values())}
    return {'schema_version': 1, 'stand': titel['stand'], 'quelle_der_titelliste': titel['quelle_der_titelliste'],
            'inventur_stand': inventar['stand'], 'zahlen': zahlen, 'genannt': genannt, 'weitere': weitere, 'dateien': dateien}


def zelle(s):
    return str(s).replace('|', '\\|')


def render(d):
    z = d['zahlen']
    t = ['# Register der Originalarbeiten', '',
         f"Erzeugt von `tools/register_originals.py` aus [ORIGINALTITEL.json](ORIGINALTITEL.json), "
         f"[EINHEITEN.json](EINHEITEN.json) und der Quelleninventur ({d['inventur_stand']}). Maschinenlesbar: "
         '[ORIGINALPAPIER_REGISTER.json](ORIGINALPAPIER_REGISTER.json).', '',
         f"**{z['genannte_titel']} in der Quellenliste des Auftrags genannte Titel: {z['gefunden']} als eigene Datei gefunden, "
         f"{z['gefunden_unter_anderem_titel']} unter anderem Titel, {z['nicht_gefunden']} nicht gefunden. Dazu "
         f"{z['weitere_gefundene']} weitere Originalarbeiten, die nicht in der Liste stehen. Zusammen {z['dateien']} Dateien "
         f"mit {z['seiten']} Seiten.** Jede Angabe ist geprüft: Datei und Hash gegen die Einheitentabelle, der gedruckte Titel "
         'gegen den Anfang der extrahierten Textgrundlage, Dubletten gegen die Quelleninventur.', '',
         'Dieses Register ist eine Bestandsaufnahme. Es sagt nichts darüber, ob eine Arbeit stimmt; das leistet der '
         'Abdeckungsaudit je Einheit. Autorenzeilen werden hier nicht geführt: Sie sind Teil der Rechte- und '
         'Freigabeprüfung vor jeder Veröffentlichung.', '',
         '## Genannte Titel', '', '| Nr. | Genannter Titel | Einheit | Gedruckter Titel | Seiten | Status |', '|---:|---|---|---|---:|---|']
    for n, g in enumerate(d['genannt'], 1):
        e = d['dateien'][g['einheit']]
        t.append(f"| {n} | {zelle(g['titel'])} | {g['einheit']} | {zelle(e['gedruckter_titel'])} | {e['seiten']} | {g['status']} |")
    t += ['', f"## Zusätzlich gefundene Originalarbeiten ({z['weitere_gefundene']})", '',
          '| Einheit | Gedruckter Titel | Seiten |', '|---|---|---:|']
    for w in d['weitere']:
        e = d['dateien'][w['einheit']]
        t.append(f"| {w['einheit']} | {zelle(e['gedruckter_titel'])} | {e['seiten']} |")
    hinweise = [g['fund'] for g in d['genannt'] if g['fund']]
    t += [''] + [f'- {h}' for h in hinweise] + ['', '## Fundorte, Dubletten und Auditstand', '',
         f"{z['dateien_mit_dublette']} der {z['dateien']} Arbeiten liegen mehrfach vor ({z['dubletten_fundorte']} weitere "
         f"Fundorte desselben Inhalts); im Repo liegt kein Exemplar ({z['im_repo']}). Auditdateien liegen für "
         f"{z['mit_auditdatei']}, Gegenprüfungen für {z['mit_gegenpruefung']} der {z['dateien']} Einheiten vor.", '',
         '| Einheit | Datei | SHA-256 | Weitere Fundorte | Auditdatei | Gegenprüfung |', '|---|---|---|---|---|---|']
    for e, d_ in sorted(d['dateien'].items()):
        t.append(f"| {e} | `{d_['pfad']}` | `{d_['sha256']}` | {len(d_['dubletten'])} | "
                 f"{'ja' if d_['auditdatei'] else 'nein'} | {'ja' if d_['gegenpruefung'] else 'nein'} |")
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
                raise SystemExit('ORIGINALS_FAIL ' + datei.relative_to(ROOT).as_posix())
        else:
            datei.write_text(wert, encoding='utf-8')
    z = d['zahlen']
    print(f"ORIGINALS_OK {z['genannte_titel']} named titles: {z['gefunden']} found, {z['gefunden_unter_anderem_titel']} under another title, "
          f"{z['nicht_gefunden']} missing; {z['weitere_gefundene']} additional; {z['dateien']} files, {z['dubletten_fundorte']} duplicate locations")


if __name__ == '__main__':
    main()
