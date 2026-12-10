#!/usr/bin/env python3
"""Pfade ohne strengen Replay-Beleg klassifizieren (Bestandsaufnahme, Punkt INV-06).

    python3 -IB tools/classify_unverified.py [--check]

Grundlage sind der maschinenlesbare Belegindex (register/datei-pruefstatus.json) und die Quittung des
strikten Replays. Jeder Pfad ohne Beleg ``STRICT_FULL`` erhaelt genau eine Klasse; die erste passende Regel
gewinnt:

    TOR_BEWUSST_ROT                Tor oder Ausnahme des strikten Replays (OFFEN_ERWARTET_ROT, AUSGENOMMEN)
    BYTEGLEICH_MIT_STRENGER_QUELLE  SHA-256 wie eine Quelle des strikten Replays (der Inhalt ist dort geprueft)
    VORLAGE_STRENG_GEPRUEFTER_KORREKTUR  Original einer korrigierten Fassung, die im selben Lauf streng geprueft ist
    KONTROLLE_BESTANDEN            Prüfaufbau mit Axiomdeklaration: die erwartete Axiombasis ist im Lauf gezeigt
    NEGATIVKONTROLLE               Ordner ``abnahme-und-negativtests`` oder Datei ``Negative*`` (soll scheitern)
    MIT_AXIOMDEKLARATION           erklaert mindestens ein ``axiom``
    MIT_SORRY                      enthaelt ``sorry`` ausserhalb von Kommentaren
    SONDE                          Pruefskript (``run_cmd``/``run_meta``) ohne eigene Saetze
    PRUEFSTUECK                    nur Importe, ``example``, ``#check``, ``#print``: keine benannte Deklaration
    NUR_DEFINITIONEN               Definitionen oder ``example``, aber kein benannter Satz
    EIGENE_SAETZE                  mindestens ein ``theorem``/``lemma`` ohne strengen Beleg

``EIGENE_SAETZE`` und ``MIT_SORRY`` sind die Luecke im Pruefstand: dort steht eigene Mathematik, die in keinem
erfassten strengen Lauf war. Die Einteilung liest nur den Dateiinhalt; sie sagt nichts darueber, ob ein Satz
stimmt. Mit --check wird nichts geschrieben; Abweichungen sind Fehler.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
INDEX = ROOT / 'register/datei-pruefstatus.json'
REGISTER = ROOT / 'register/eigene-lean-dateien.json'
QUELLEN = ['forschung/belege/quittung.json']
AUSGABEN = [ROOT / 'forschung/abdeckung/PFADE_OHNE_STRENGEN_BELEG.json',
            ROOT / 'forschung/abdeckung/PFADE_OHNE_STRENGEN_BELEG.md']
REGELN = [
    ('TOR_BEWUSST_ROT', 'Tor oder Ausnahme des strikten Replays: bewusst rot, kein Beweis'),
    ('BYTEGLEICH_MIT_STRENGER_QUELLE', 'SHA-256 wie eine Quelle des strikten Replays'),
    ('VORLAGE_STRENG_GEPRUEFTER_KORREKTUR', 'Original einer korrigierten Fassung, die im selben Lauf streng geprüft ist (Herkunftsliste)'),
    ('KONTROLLE_BESTANDEN', 'Prüfaufbau mit Axiomdeklaration: Compile und Volldiagnose zeigen genau die erwartete Axiombasis'),
    ('NEGATIVKONTROLLE', 'Abnahme- und Negativtests; die Datei soll scheitern oder ein Scheitern prüfen'),
    ('MIT_AXIOMDEKLARATION', 'erklärt mindestens ein `axiom`; kann den strikten Replay nicht bestehen'),
    ('MIT_SORRY', 'enthält `sorry` außerhalb von Kommentaren; kann den strikten Replay nicht bestehen'),
    ('SONDE', 'Prüfskript (`run_cmd`/`run_meta`) ohne eigene Sätze'),
    ('PRUEFSTUECK', 'nur Importe, `example`, `#check`, `#print`; keine benannte Deklaration'),
    ('NUR_DEFINITIONEN', 'Definitionen oder `example`, aber kein benannter Satz'),
    ('EIGENE_SAETZE', 'mindestens ein `theorem`/`lemma` ohne strengen Beleg'),
]
SAETZE = {'theorem', 'lemma'}
DEFINITIONEN = {'def', 'abbrev', 'structure', 'inductive', 'class', 'instance', 'opaque'}
VORSATZ = r'(?:@\[[^\]]*\]\s*|@\S+\s*|private\s+|protected\s+|noncomputable\s+|unsafe\s+|partial\s+)*'
DEKL = re.compile(r'(?m)^\s*' + VORSATZ + r'(theorem|lemma|def|abbrev|structure|inductive|class|instance|axiom|opaque|example)\b')


def ohne_kommentare(text):
    """Den Quelltext ohne Kommentare (-- bis Zeilenende, geschachtelt /- … -/) und ohne Zeichenketten."""
    aus, i, n, tiefe = [], 0, len(text), 0
    while i < n:
        if tiefe:
            if text.startswith('/-', i):
                tiefe += 1; i += 2
            elif text.startswith('-/', i):
                tiefe -= 1; i += 2
            else:
                i += 1
        elif text.startswith('--', i):
            while i < n and text[i] != '\n':
                i += 1
        elif text.startswith('/-', i):
            tiefe = 1; i += 2
        elif text[i] == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            i += 1
        else:
            aus.append(text[i]); i += 1
    return ''.join(aus)


def klasse(pfad, sha, strenge, code, dekl, rote=()):
    """Die erste passende Regel; `strenge` ist {SHA-256: [Modul]} der Quellen des strikten Replays,
    `rote` die Menge der Module des strikten Replays, die fuer diesen Pfad bewusst rot sind."""
    name = Path(pfad).name
    if rote & {'OFFEN_ERWARTET_ROT', 'AUSGENOMMEN'}:
        return 'TOR_BEWUSST_ROT'
    if sha in strenge or 'IDENTISCH_STRENG' in rote:
        return 'BYTEGLEICH_MIT_STRENGER_QUELLE'
    if 'VORLAGE_GEPRUEFT' in rote:
        return 'VORLAGE_STRENG_GEPRUEFTER_KORREKTUR'
    if 'KONTROLLE_BESTANDEN' in rote:
        return 'KONTROLLE_BESTANDEN'
    if 'abnahme-und-negativtests' in pfad.split('/') or name.startswith('Negative'):
        return 'NEGATIVKONTROLLE'
    if dekl['axiom']:
        return 'MIT_AXIOMDEKLARATION'
    if re.search(r'\bsorry\b', code):
        return 'MIT_SORRY'
    if not (dekl['theorem'] or dekl['lemma']) and re.search(r'\brun_(?:cmd|meta)\b', code):
        return 'SONDE'
    if not any(dekl.values()):
        return 'PRUEFSTUECK'
    if not (dekl['theorem'] or dekl['lemma']):
        return 'NUR_DEFINITIONEN'
    return 'EIGENE_SAETZE'


def sammeln():
    index = json.loads(INDEX.read_text(encoding='utf-8'))['files']
    register = {x['path']: x for x in json.loads(REGISTER.read_text(encoding='utf-8'))}
    quittung = json.loads((ROOT / QUELLEN[0]).read_text(encoding='utf-8'))
    strenge = defaultdict(list)
    for z in quittung['module']:
        if z['status'].startswith('STRENG'):
            strenge[z['source_sha256']].append(z['modul'])
    pfade = []
    for x in index:
        if any(e['status'] == 'STRICT_FULL' for e in x['evidence']):
            continue
        roh = (ROOT / x['path']).read_bytes()
        if hashlib.sha256(roh).hexdigest() != x['sha256']:
            raise ValueError('catalogue source drift: ' + x['path'])
        code = ohne_kommentare(roh.decode('utf-8'))
        dekl = Counter(DEKL.findall(code))
        satz = dekl['theorem'] + dekl['lemma']
        pfade.append({
            'pfad': x['path'], 'sha256': x['sha256'],
            'familie': register.get(x['path'], {}).get('family', ''),
            'klasse': klasse(x['path'], x['sha256'], strenge, code, dekl,
                            {e['status'] for e in x['evidence'] if e['run'] == 'forschung-replay'}),
            'bytegleich_mit': sorted(strenge.get(x['sha256'], [])),
            'saetze': satz, 'private_saetze': len(re.findall(r'(?m)^\s*private\s+(?:theorem|lemma)\b', code)),
            'definitionen': sum(dekl[k] for k in DEFINITIONEN), 'beispiele': dekl['example'],
            'axiome': dekl['axiom'], 'sorry': len(re.findall(r'\bsorry\b', code)),
            'aeltere_laeufe': sorted({f"{e['title']} ({e['status']})" for e in x['evidence']
                                      if e['run'] != 'forschung-replay'}),
        })
    pfade.sort(key=lambda z: z['pfad'])
    klassen = {}
    for name, _ in REGELN:
        reihe = [z for z in pfade if z['klasse'] == name]
        klassen[name] = {
            'anzahl': len(reihe),
            'davon_mit_aelterem_beleg': sum(bool(z['aeltere_laeufe']) for z in reihe),
            'saetze': sum(z['saetze'] for z in reihe), 'definitionen': sum(z['definitionen'] for z in reihe),
            'beispiele': sum(z['beispiele'] for z in reihe),
        }
    return {
        'schema_version': 1,
        'quittung_sha256': hashlib.sha256((ROOT / QUELLEN[0]).read_bytes()).hexdigest(),
        'belegindex_sha256': hashlib.sha256(INDEX.read_bytes()).hexdigest(),
        'replay_beendet_utc': quittung['beendet_utc'],
        'indizierte_pfade': len(index),
        'mit_strengem_beleg': len(index) - len(pfade),
        'ohne_strengen_beleg': len(pfade),
        'ohne_jeden_beleg': sum(not z['aeltere_laeufe'] and z['klasse'] != 'BYTEGLEICH_MIT_STRENGER_QUELLE'
                                for z in pfade),
        'regeln': [{'klasse': n, 'bedeutung': b} for n, b in REGELN],
        'klassen': klassen,
        'pfade': pfade,
    }


def render(d):
    text = ['# Lean-Pfade ohne strengen Replay-Beleg', '',
            f"Erzeugt von `tools/classify_unverified.py` aus dem Belegindex ({d['indizierte_pfade']} Pfade) und der "
            f"Quittung des strikten Replays vom {d['replay_beendet_utc']}. Maschinenlesbar: "
            '[PFADE_OHNE_STRENGEN_BELEG.json](PFADE_OHNE_STRENGEN_BELEG.json).', '',
            f"**{d['mit_strengem_beleg']} Pfade** tragen den strengen Beleg, **{d['ohne_strengen_beleg']}** nicht "
            f"(davon {d['ohne_jeden_beleg']} ohne jeden erfassten Lauf). Gezählt werden Pfade, nicht Sätze. "
            '„Ohne Beleg“ heißt nicht „falsch“, sondern: In keinem erfassten strengen Lauf gewesen.', '',
            '## Klassen', '', '| Klasse | Pfade | davon nur ältere Läufe | eigene Sätze | Definitionen | `example` | Bedeutung |',
            '|---|---:|---:|---:|---:|---:|---|']
    for n, _ in REGELN:
        k = d['klassen'][n]
        text.append(f"| `{n}` | {k['anzahl']} | {k['davon_mit_aelterem_beleg']} | {k['saetze']} | {k['definitionen']} | "
                    f"{k['beispiele']} | {next(r['bedeutung'] for r in d['regeln'] if r['klasse'] == n)} |")
    text += ['', 'Die erste passende Regel gewinnt. `private`-Sätze sind in den Sätzen enthalten. Ältere Läufe sind '
             'Builds mit Axiomabfragen oder Modulaudits vom 2. und 3.12.2026; sie bleiben als Historie sichtbar und '
             'ersetzen den strikten Replay nicht.', '']
    for n, _ in REGELN:
        reihe = [z for z in d['pfade'] if z['klasse'] == n]
        if not reihe:
            continue
        text += [f'## `{n}` ({len(reihe)} Pfade)', '', '| Pfad | Sätze | Def. | `example` | ältere Läufe |',
                 '|---|---:|---:|---:|---|']
        for z in reihe:
            text.append(f"| `{z['pfad']}` | {z['saetze']} | {z['definitionen']} | {z['beispiele']} | "
                        f"{'; '.join(z['aeltere_laeufe']) or '—'} |")
        text.append('')
    return '\n'.join(text)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen sind Fehler')
    args = p.parse_args()
    daten = sammeln()
    ausgaben = dict(zip(AUSGABEN, [json.dumps(daten, ensure_ascii=False, indent=1) + '\n', render(daten)]))
    for datei, wert in ausgaben.items():
        if args.check:
            if not datei.is_file() or datei.read_text(encoding='utf-8') != wert:
                raise SystemExit('CLASSIFY_UNVERIFIED_FAIL ' + datei.relative_to(ROOT).as_posix())
        else:
            datei.write_text(wert, encoding='utf-8')
    print('CLASSIFY_UNVERIFIED_OK', daten['indizierte_pfade'], 'paths', daten['mit_strengem_beleg'], 'strict',
          daten['ohne_strengen_beleg'], 'without;', ', '.join(f"{n} {daten['klassen'][n]['anzahl']}" for n, _ in REGELN))


if __name__ == '__main__':
    main()
