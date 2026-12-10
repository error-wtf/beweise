#!/usr/bin/env python3
"""Vergleich der Aussagen zwischen Vorlage und korrigierter Fassung (Nachtrag 10.12.2026).

    python3 -IB tools/compare_statements.py [--check]

Zu jedem Eintrag der Herkunftsliste (Pfad in forschung/module.json) liest das Werkzeug die unveränderte Vorlage
und die im Replay geprüfte Fassung, prüft beide gegen ihre SHA-256 und vergleicht Deklaration für Deklaration:
Name, Sorte (theorem, lemma, def, …) und Aussagetext bis zum Beweis; bei Definitionen zusätzlich den Rumpf
(ohne Kommentare). Das Ergebnis ist forschung/belege/aussagen-abgleich-20261210.json. Mit --check wird nichts
geschrieben; das Release-Tor schlägt an, wenn
  - eine Vorlage oder Fassung nicht mehr dem Hash in der Herkunftsliste entspricht,
  - eine geänderte Datei ohne Korrektureintrag geführt wird oder eine bytegleiche mit Korrektureintrag,
  - die Menge der Deklarationen anders ist als in der Vorlage, ohne dass eine Aussage-Korrektur vorliegt,
  - eine Aussage abweicht, obwohl das Modul als "nur Beweisinternes" geführt wird,
  - eine `example`-Aussage abweicht oder Examples dazukommen oder verschwinden (sie tragen keinen Namen und werden in
    ihrer Reihenfolge verglichen; Nachtrag 11.12.2026, Anlass: ein Korrekturvorschlag änderte zwei Examples),
  - die gespeicherte Datei vom neu gebildeten Vergleich abweicht.
Grenzen: Kommentare, Attribute vor einer Deklaration, Deklarationen ohne Namen (z. B. instance) und Beweistexte werden
nicht verglichen. Eine `set_option … in`-Zeile vor einer Deklaration gehört zu dieser, nicht zum Rumpf der vorigen.
"""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
AUSGABE = ROOT / 'forschung/belege/aussagen-abgleich-20261210.json'
START = re.compile(r'^[ \t]*(?:private[ \t]+|protected[ \t]+|noncomputable[ \t]+)*(theorem|lemma|def|abbrev|instance|axiom|opaque|structure|class)[ \t]+([^\s:(\[{]+)', re.M)
MIT_RUMPF = {'def', 'abbrev'}
BEISPIEL = re.compile(r'^[ \t]*example\b', re.M)
# Beginn dessen, was nicht mehr zum Rumpf einer Definition gehört: eine Zeile höchstens so weit eingerückt wie das def
ANSCHLUSS = re.compile(r'^[ \t]*(?:set_option\b[^\n]*\bin[ \t]*$|@\[|example\b)', re.M)
OHNE_KOMMENTAR = lambda text: re.sub(r'--[^\n]*', '', re.sub(r'/-.*?-/', '', text, flags=re.S))
DECKEN_MENGE = {'Aussage'}                       # Deklarationen entfernt oder hinzugefügt: nur mit Aussage-Korrektur
DECKEN_ABWEICHUNG = {'Aussage', 'Deklaration', 'Sonde'}   # Aussagetext abweichend: nicht in "nur Beweisinternes"
VERFAHREN = ('Deklarationen werden zeilenanfangs am Schlüsselwort erkannt (theorem, lemma, def, abbrev, instance, axiom, opaque, '
             'structure, class; davor private/protected/noncomputable). Verglichen werden Name, Sorte und der Text bis zum ersten '
             '":=" bzw. ":= by" (Leerraum vereinheitlicht); bei def und abbrev zusätzlich der ganze Rumpf ohne Kommentare, der vor '
             'einer nachfolgenden set_option- oder Attributzeile und vor einem example endet. Die example-Aussagen einer Datei '
             'werden in ihrer Reihenfolge verglichen (Text bis zum ersten ":="). Nicht verglichen: Kommentare, Attribute vor der '
             'Deklaration, Beweistexte, Deklarationen ohne Namen außer example (z. B. instance).')


def need(ok, reason):
    if not ok:
        raise SystemExit('STATEMENT_COMPARE_FAIL ' + reason)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def norm(text):
    return re.sub(r'\s+', ' ', text).strip()


def zerlegen(text):
    """[(sorte, name, aussage)] in Quelltext-Reihenfolge; bei Definitionen ist die Aussage der ganze Rumpf."""
    stellen = [m.start() for m in START.finditer(text)]
    funde = []
    for a, b in zip(stellen, stellen[1:] + [len(text)]):
        sorte, name = START.match(text, a).groups()
        block = text[a:b]
        if sorte in MIT_RUMPF:
            rand = text.rfind('\n', 0, a) + 1                 # Einrueckung des Schluesselworts
            for m in ANSCHLUSS.finditer(block, block.find('\n') + 1):
                if m.start() - (block.rfind('\n', 0, m.start()) + 1) <= a - rand:
                    block = block[:m.start()]
                    break
            aussage = norm(OHNE_KOMMENTAR(block))
        else:
            end = re.search(r':=(?:\s*by)?', block)
            aussage = norm(block[:end.end()] if end else block)
        funde.append((sorte, name, aussage))
    return funde


def beispiele(text):
    """Die `example`-Aussagen einer Datei in Reihenfolge: Text vom Schluesselwort bis zum ersten ":=" (mit "by")."""
    text = OHNE_KOMMENTAR(text)
    funde = []
    for m in BEISPIEL.finditer(text):
        ende = re.search(r':=(?:\s*by)?', text[m.start():m.start() + 4000])
        funde.append(norm(text[m.start():m.start() + ende.end()] if ende else text[m.start():m.start() + 600]))
    return funde


def vergleichen(vorlage, fassung):
    """Abweichungen der Fassung gegenüber der Vorlage: je gemeinsamer Deklaration, der `example`-Aussagen in ihrer
    Reihenfolge und als Mengenänderung."""
    a, b = zerlegen(vorlage), zerlegen(fassung)
    nach_name = {}
    for eintrag in b:
        nach_name.setdefault(eintrag[1], eintrag)
    abweich = []
    for sorte_a, name, text_a in a:
        if name not in nach_name:
            continue
        sorte_b, _, text_b = nach_name[name]
        if sorte_a != sorte_b or text_a != text_b:
            abweich.append({'name': name, 'art': 'Definition' if {sorte_a, sorte_b} & MIT_RUMPF else 'Aussage',
                            'vorlage': text_a[:600], 'fassung': text_b[:600]})
    namen_a, namen_b = {n for _, n, _ in a}, {n for _, n, _ in b}
    # `example`-Aussagen tragen keinen Namen: Vergleich in Reihenfolge; eine andere Zahl ist eine Mengenänderung.
    ea, eb = beispiele(vorlage), beispiele(fassung)
    for k, (x, y) in enumerate(zip(ea, eb), 1):
        if x != y:
            abweich.append({'name': f'example {k}', 'art': 'Aussage', 'vorlage': x[:600], 'fassung': y[:600]})
    return {'deklarationen': len(a), 'entfernt': sorted(namen_a - namen_b) + [f'example {k}' for k in range(len(eb) + 1, len(ea) + 1)],
            'hinzugefuegt': sorted(namen_b - namen_a) + [f'example {k}' for k in range(len(ea) + 1, len(eb) + 1)],
            'beispiele': [len(ea), len(eb)], 'abweichungen': abweich}


def bewerten(zeile):
    """Regeln des Abgleichs für eine Datei; liefert ihre Verstöße."""
    arten = set(zeile['korrekturarten'])
    fehler = []
    if zeile['bytegleich'] and arten:
        fehler.append(f"bytegleiche Datei mit Korrektureintrag: {zeile['repo']}")
    if not zeile['bytegleich'] and not arten:
        fehler.append(f"geaenderte Datei ohne Korrektureintrag: {zeile['repo']}")
    if (zeile['entfernt'] or zeile['hinzugefuegt']) and not arten & DECKEN_MENGE:
        fehler.append(f"Deklarationsmenge geaendert ohne Aussage-Korrektur: {zeile['repo']}")
    if zeile['abweichungen'] and not arten & DECKEN_ABWEICHUNG:
        fehler.append(f"Aussage abweichend in als beweisintern gefuehrter Datei: {zeile['repo']}")
    return fehler


def sammeln(root=ROOT):
    """Bericht und Liste der Regelverletzungen aus Herkunftsliste, Quittung (Datei zu Modul) und Modulliste."""
    root = Path(root)
    liste = json.loads((root / 'forschung/module.json').read_text(encoding='utf-8'))
    herkunft = json.loads((root / liste['herkunft']).read_text(encoding='utf-8'))
    modul_von = {row['pfad']: row['id'] for row in json.loads((root / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))['module']}
    arten = {}
    for gruppe in liste['gruppen']:
        for k in gruppe.get('korrekturen', []):
            for m in k['modul']:
                arten[f"{gruppe['id']}/{m}"] = sorted({*arten.get(f"{gruppe['id']}/{m}", []), k['art']})
    bericht, probleme = {'stand': '2026-12-10', 'verfahren': VERFAHREN, 'dateien': []}, []
    for e in herkunft['dateien']:
        fassung, vorlage = root / e['repo'], root / e['original']
        need(fassung.is_file() and vorlage.is_file(), f"Vorlage oder Fassung fehlt: {e['repo']}")
        roh_vorlage, roh_fassung = vorlage.read_bytes(), fassung.read_bytes()
        need(sha(roh_vorlage) == e['sha256_original'], f"Vorlage weicht von ihrem Hash ab: {e['original']}")
        zeile = {'modul': modul_von.get(e['repo']), 'repo': e['repo'], 'original': e['original'],
                 'sha256_original': sha(roh_vorlage), 'sha256': sha(roh_fassung), 'korrekturarten': arten.get(modul_von.get(e['repo']), [])}
        zeile.update(vergleichen(roh_vorlage.decode('utf-8'), roh_fassung.decode('utf-8')))
        zeile['bytegleich'] = roh_vorlage == roh_fassung
        probleme += bewerten(zeile)
        bericht['dateien'].append(zeile)
    bericht['zahlen'] = {
        'dateien': len(bericht['dateien']), 'bytegleich': sum(x['bytegleich'] for x in bericht['dateien']),
        'geaendert': sum(not x['bytegleich'] for x in bericht['dateien']),
        'nur_beweisintern': sum(not x['bytegleich'] and x['korrekturarten'] == ['Beweis'] for x in bericht['dateien']),
        'mit_abweichung': sum(bool(x['abweichungen']) for x in bericht['dateien']),
        'abweichungen': sum(len(x['abweichungen']) for x in bericht['dateien']),
        'entfernt': sum(len(x['entfernt']) for x in bericht['dateien']), 'hinzugefuegt': sum(len(x['hinzugefuegt']) for x in bericht['dateien'])}
    return bericht, probleme


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen vom gespeicherten Bericht sind Fehler')
    args = parser.parse_args()
    bericht, probleme = sammeln()
    need(not probleme, '; '.join(probleme)[:600])
    text = json.dumps(bericht, ensure_ascii=False, indent=1) + '\n'
    if args.check:
        need(AUSGABE.exists() and AUSGABE.read_text(encoding='utf-8') == text, 'stored statement comparison is stale')
    else:
        AUSGABE.write_text(text, encoding='utf-8')
    z = bericht['zahlen']
    print(f"STATEMENT_COMPARE_OK {z['dateien']} files; {z['bytegleich']} identical; {z['geaendert']} changed "
          f"({z['nur_beweisintern']} proof-internal only); {z['mit_abweichung']} files with {z['abweichungen']} statement deviations; "
          f"{z['entfernt']} declarations removed, {z['hinzugefuegt']} added; every change carries a recorded correction")


if __name__ == '__main__':
    sys.exit(main())
