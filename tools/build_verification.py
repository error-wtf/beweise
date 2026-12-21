#!/usr/bin/env python3
"""Verifikationsberichte aus Quittung und Typprotokollen des strikten Replays: je Deklaration der Kernel-Status
(elaboriert, ohne sorry und ohne fremde Axiome) und der Nanoda-Status; dazu die Erklärung aller Zählungen.

    python3 -IB tools/build_verification.py [--check]

Ausgaben unter forschung/abdeckung/: LEAN_KERNEL_VERIFICATION.json/.md, NANODA_VERIFICATION.json/.md und
ZAEHLUNGEN.md. Alles wird aus forschung/belege/quittung.json und den Typprotokollen des Belegverzeichnisses abgeleitet;
nichts wird behauptet, was nicht dort steht. --check schreibt nichts: die gespeicherten Berichte müssen dem Stand
entsprechen.
"""
import argparse
import hashlib
import json
import re
import sys
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ABD = ROOT / 'forschung/abdeckung'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}
MODULFELDER = ['id', 'gruppe', 'modul', 'rolle', 'pfad', 'status', 'exit', 'source_sha256', 'olean_sha256', 'typen_sha256',
               'export_sha256', 'nanoda_log_sha256', 'nanoda_config_sha256', 'grund']
ZAEHLFELDER = ['theoreme', 'quelldatei_saetze', 'privat', 'abfragen', 'nanoda']


def need(ok, grund):
    if not ok:
        raise SystemExit('VERIFICATION_FAIL ' + grund)


def text(wert):
    return json.dumps(wert, ensure_ascii=False, indent=1) + '\n'


def load(pfad):
    return json.loads(Path(pfad).read_text(encoding='utf-8'))


def sammeln():
    """Quittung, Module, je Deklaration Kernel- und Nanoda-Status sowie Zählungen je Modul und Gruppe."""
    q = load(ROOT / 'forschung/belege/quittung.json')
    module = {m['id']: m for m in q['module']}
    nach_sha = defaultdict(list)
    for m in q['module']:
        if m.get('typen_sha256'):
            nach_sha[m['typen_sha256']].append(m['id'])
    saetze, je_modul, ohne_typ = [], defaultdict(Counter), []
    for datei in sorted((ROOT / 'forschung' / q['belegverzeichnis'] / 'typen').glob('*.json')):
        roh = datei.read_bytes()
        eintraege = json.loads(roh)
        if not eintraege:                      # leeres Typprotokoll (mehrere Module teilen denselben Hash): nichts zu belegen
            ohne_typ.append(datei.name)
            continue
        kandidaten = nach_sha.get(hashlib.sha256(roh).hexdigest(), [])
        # Gleicher Inhalt in zwei Gruppen (dieselbe Quelle an zwei Orten): der Dateiname entscheidet.
        # Die Typprotokolle heißen wie die Zeilenkennung (Gruppe__Listenname); ein Hilfsname aendert sie nicht.
        passend = [k for k in kandidaten if datei.stem.endswith('__' + module[k]['id'].split('/', 1)[-1].replace('.', '_'))]
        need(len(passend) == 1, f'type protocol {datei.name} matches {len(kandidaten)} modules')
        m = module[passend[0]]
        m['_typendatei'] = datei.name
        nanoda, privat, streng = int(m.get('nanoda') or 0), int(m.get('privat') or 0), m['status'].startswith('STRENG')
        for e in eintraege:
            fremd = sorted(set(e['axioms']) - STANDARD)
            if not streng:
                kernel, ns = 'NICHT_VERIFIZIERT', 'NICHT_IM_REPLAY'
            else:
                kernel = 'LEAN_OK' if not fremd else 'LEAN_MIT_AXIOMEN'
                if nanoda >= len(eintraege):
                    ns = 'NANODA_OK'
                else:
                    # oeffentliche Saetze geprueft, private nicht exportiert: gezähltes Modul wie Fassung
                    ns = 'NANODA_MODUL_TEILGEPRUEFT' if m['status'] in ('STRENG_NANODA', 'STRENG_FASSUNG') else 'NICHT_GEPRUEFT'
            saetze.append({'name': e['name'], 'modul': m['id'], 'typ': e['type'], 'axiome': e['axioms'], 'fremde_axiome': fremd,
                           'kernel': kernel, 'nanoda': ns})
            c = je_modul[m['id']]
            c['typprotokoll'] += 1
            c['unterstrich'] += e['name'].rsplit('.', 1)[-1].startswith('_')
            c['_proof'] += '._proof_' in e['name']
            c['_simp'] += '._simp' in e['name']
        je_modul[m['id']].update(nanoda_laut_quittung=nanoda, privat_laut_quittung=privat)
    return q, module, saetze, je_modul, ohne_typ


def sha(pfad):
    with Path(pfad).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def korrekturfassung(z, q, module, zieltyp):
    """Stand eines Ziels in der Korrekturfassung (Modell M1, Testklasse C^∞) für Ziele mit Eintrag `korrekturfassung_m1` in
    ANALYTISCHE_ZIELE.json. BEWIESEN verlangt: Der Zieltyp steht in korrektur.SSZAnalyticTargets wortgleich, das Modul ist im
    Replay STRENG_NANODA, der Satz ist im Modul deklariert, und sein elaborierter Typ ist ∀ p, <Zielname> p. Typ und Axiombasis
    stammen aus dem Typprotokoll des Replays. Der historische Stand (M0) bleibt in den übrigen Feldern getrennt geführt."""
    k = z.get('korrekturfassung_m1')
    if not k:
        return None
    zeile = module['SSZ-GM-Korrektur/' + k['modul']]
    zeilen = (ROOT / module['SSZ-GM-Korrektur/korrektur.SSZAnalyticTargets']['pfad']).read_text(encoding='utf-8').split('\n')
    a = next(i for i, x in enumerate(zeilen) if x.startswith(f'def {z["name"]} (p : Parameters) : Prop'))
    e = a + 1
    while e < len(zeilen) and zeilen[e].startswith(' '):
        e += 1
    wortgleich = '\n'.join(zeilen[a:e]) == zieltyp
    # "deklarationen" erfasst nur explizite #print-axioms-Abfragen. Für jedes Ziel
    # verlangen wir den exakten Satz im vollständigen Typ- und Nanoda-Protokoll.
    base = ROOT / 'forschung' / q['belegverzeichnis']
    key = zeile['id'].replace('/', '__').replace('.', '_')
    typdatei = base / 'typen' / (key + '.json')
    log = base / 'logs' / (key + '.nano.log')
    typen = load(typdatei)
    satz = next((x for x in typen if x['name'] == k['satz']), None)
    erwartet = '∀ (p : SSZPaper.Korrektur.Analytic.Parameters), SSZPaper.Korrektur.Analytic.' + z['name'] + ' p'
    gedruckt = re.findall(r'^(?:theorem|lemma)\s+([^\s:{]+?)(?:\.\{[^}]*\})?(?=\s|:)',
                           log.read_text(encoding='utf-8'), re.M)
    ok = (wortgleich and zeile['status'] == 'STRENG_NANODA' and satz is not None
          and sha(typdatei) == zeile['typen_sha256'] and sha(log) == zeile['nanoda_log_sha256']
          and sha(ROOT / zeile['pfad']) == zeile['source_sha256']
          and zeile['theoreme'] == zeile['nanoda'] == len(typen)
          and sorted(gedruckt) == sorted(t['name'] for t in typen)
          and gedruckt.count(k['satz']) == 1 and set(satz['axioms']) <= STANDARD
          and satz['type'].strip() == erwartet)
    return {'modul': k['modul'], 'satz': k['satz'], 'status': 'BEWIESEN' if ok else 'UNBELEGT', 'zieltyp_wortgleich': wortgleich,
            'modul_status': zeile['status'], 'typ': satz['type'] if satz else None, 'axioms': satz['axioms'] if satz else None,
            'datei': zeile['pfad'], 'quelle_sha256': zeile['source_sha256'], 'nanoda': zeile.get('nanoda'),
            'theoreme': zeile.get('theoreme')}


def ziele_status(q, module):
    """Die neun analytischen Hauptziele mit belegten Statuswerten: Zieltyp aus dem Quelltext (Zeile, Hash, Abgleich mit der
    Quittung), Zertifikatanforderung des Tors, Fehlerzeile aus dem Torprotokoll, Torstatus."""
    eingabe = load(ABD / 'ANALYTISCHE_ZIELE.json')
    logs = ROOT / 'forschung' / q['belegverzeichnis'] / 'logs'
    ziele = []
    for z in eingabe['ziele']:
        zielmodul = module['SSZ-GM/' + z['modul']]
        tor = module[z['tor']]
        quelle = ROOT / zielmodul['pfad']
        zeilen = quelle.read_text(encoding='utf-8').split('\n')
        start = next(i for i, x in enumerate(zeilen) if x.startswith(f'def {z["name"]} (p : Parameters) : Prop'))
        ende = start + 1
        while ende < len(zeilen) and zeilen[ende].startswith(' '):
            ende += 1
        torzeilen = (ROOT / tor['pfad']).read_text(encoding='utf-8').split('\n')
        zeile_check = next((i + 1 for i, x in enumerate(torzeilen)
                            if f'#check ({z["zertifikat"]} : ∀ p : Parameters, {z["name"]} p)' in x), None)
        protokoll = logs / (tor['id'].replace('/', '__') + '.compile.log')
        fehler = [x.split(': error', 1)[0].rsplit('/', 1)[-1] + ': error' for x in protokoll.read_text(encoding='utf-8').split('\n')
                  if f'Unknown identifier `{z["zertifikat"]}`' in x]
        h = sha(quelle)
        m1 = korrekturfassung(z, q, module, '\n'.join(zeilen[start:ende]))
        ziele.append({**z, 'korrekturfassung_m1': m1, 'datei': zielmodul['pfad'], 'zeile': start + 1, 'zieltyp_quelltext': '\n'.join(zeilen[start:ende]),
                      'quelle_sha256': h, 'quelle_sha256_laut_quittung': zielmodul['source_sha256'],
                      'quelle_stimmt_mit_quittung': h == zielmodul['source_sha256'],
                      'tor': {'id': tor['id'], 'pfad': tor['pfad'], 'zeile': zeile_check, 'status': tor['status'], 'grund': tor.get('grund')},
                      'zertifikat_fehlt_beleg': fehler[:1], 'verifikation': 'NONE' if fehler else 'UNBELEGT'})
    need(all(z['quelle_stimmt_mit_quittung'] and z['tor']['zeile'] and z['zertifikat_fehlt_beleg'] for z in ziele),
         'analytic targets: source, gate line or missing-certificate evidence not consistent')
    need(all(z['korrekturfassung_m1'] is None or z['korrekturfassung_m1']['status'] == 'BEWIESEN' for z in ziele),
         'analytic targets, Korrekturfassung (M1): Zieltyp wortgleich, Modul STRENG_NANODA und deklarierter Satz nicht belegt')
    bericht = {'stand_vom': q['beendet_utc'], 'replay': q['belegverzeichnis'],
               'zahlen': {'ziele': len(ziele), 'formal_geschlossen': sum(z['verifikation'] != 'NONE' for z in ziele),
                          'm1_bewiesen': sum(z['korrekturfassung_m1'] is not None and z['korrekturfassung_m1']['status'] == 'BEWIESEN'
                                             for z in ziele)},
               'ziele': ziele, 'ohne_formale_zieldefinition': eingabe['ohne_formale_zieldefinition'],
               'grenze': ('NONE heißt: Das Tor verlangt das Zertifikat, das Torprotokoll zeigt, dass die Konstante nicht existiert. '
                          'NOT_FORMALIZED bezieht sich auf die Zielproposition selbst. Welche Beweisschritte des Dossiers in Lean '
                          'vorliegen, ist gesondert je Ziel zu prüfen (Einzeldossiers). Die Felder ohne Zusatz geben den historischen '
                          'Stand wieder (Modell M0: analyticity test class, die Gradientenrelation ist dort vakuös). '
                          'korrekturfassung_m1 führt den Stand der Korrekturfassung (M1, Testklasse C^∞) getrennt: BEWIESEN heißt, der '
                          'wortgleich übernommene Zieltyp ist in der korrigierten Implementierung kernelgeprüft und von Nanoda '
                          'nachgerechnet. M0-Ergebnisse werden nicht auf M1 übertragen.')}
    md = ['# Status der analytischen Hauptziele', '',
          f'Stand des strikten Replays: {q["beendet_utc"]}, Beleg `{q["belegverzeichnis"]}`. Erzeugt von '
          '`tools/build_verification.py` aus [ANALYTISCHE_ZIELE.json](ANALYTISCHE_ZIELE.json) und den Belegen; Maschinenfassung '
          '[ANALYTIC_TARGETS_STATUS.json](ANALYTIC_TARGETS_STATUS.json).', '',
          f'**{bericht["zahlen"]["ziele"]} Ziele.** Die Spalten M0 geben den historischen Stand wieder (Gruppe SSZ-GM): dort ist kein '
          f'Ziel formal geschlossen ({bericht["zahlen"]["formal_geschlossen"]}); jedes Tor ist bewusst rot und verlangt ein Zertifikat '
          'ohne zusätzliche Prämissen, das Torprotokoll zeigt, dass die Konstante nicht existiert. '
          f'**In der Korrekturfassung M1 (Testklasse C^∞, Gruppe SSZ-GM-Korrektur) sind {bericht["zahlen"]["m1_bewiesen"]} von '
          f'{bericht["zahlen"]["ziele"]} Zielen bewiesen: '
          + (', '.join(z['id'] for z in ziele if z['korrekturfassung_m1'] and z['korrekturfassung_m1']['status'] == 'BEWIESEN') or 'keine')
          + '.** Der Zieltyp ist wortgleich übernommen, der Satz im Replay STRENG_NANODA. Die übrigen Ziele sind in M1 offen; '
          'M0-Ergebnisse werden nicht auf M1 übertragen.', '',
          '| ID | Ziel | Mathematik (M0) | Abdeckung (M0) | Verifikation (M0) | Zertifikat fehlt (Torprotokoll, M0) | Korrekturfassung M1 | Dossier |',
          '|---|---|---|---|---|---|---|---|']
    md += [f'| {z["id"]} | `{z["name"]}` ({z["zeile"]}. Zeile in `{z["datei"].rsplit("/", 1)[-1]}`) | {z["status_mathematik"]} | '
           f'{z["abdeckung"]} | {z["verifikation"]} | `{Path(z["zertifikat_fehlt_beleg"][0]).name}` | '
           + (f'**{z["korrekturfassung_m1"]["status"]}** – `{z["korrekturfassung_m1"]["satz"]}` in `{z["korrekturfassung_m1"]["modul"]}` '
              f'({z["korrekturfassung_m1"]["modul_status"]}, {z["korrekturfassung_m1"]["nanoda"]}/{z["korrekturfassung_m1"]["theoreme"]} '
              'Nanoda)' if z['korrekturfassung_m1'] else 'offen')
           + f' | {z["dossier"] if z["dossier"] else "kein Dossier"} |' for z in ziele]
    md += ['', 'Ohne formalen Zieltyp (laut Formalisierungsregister „zusätzlich offen“): '
           + ', '.join(f'**{x["name"]}**' for x in eingabe['ohne_formale_zieldefinition']) + '.', '',
          '## Zieltypen (Quelltext, unverändert)', '']
    for z in ziele:
        md += [f'### {z["id"]} `{z["name"]}` – Zeilen {z["zeile"]} ff. in `{z["datei"]}`', '', '```lean', z['zieltyp_quelltext'],
               '```', '', f'Inhalt: {z["inhalt"]}', '',
               f'Beleg: {z["beleg_mathematik"]} Tor `{z["tor"]["id"]}`, Status `{z["tor"]["status"]}.', '']
    for z in ziele:
        if z['korrekturfassung_m1']:
            k = z['korrekturfassung_m1']
            md += [f'Korrekturfassung M1: `{k["satz"]}` in `{k["datei"]}` ({k["quelle_sha256"][:16]}…), Modulstatus `{k["modul_status"]}`, '
                   f'Zieltyp wortgleich: {k["zieltyp_wortgleich"]}. Axiombasis: {", ".join(k["axioms"] or [])}. Typ:', '', '```lean',
                   k['typ'], '```', '']
    md += ['## Grenze', '', bericht['grenze'], '']
    return {'ANALYTIC_TARGETS_STATUS.json': text(bericht), 'ANALYTIC_TARGETS_STATUS.md': '\n'.join(md)}


def je_gruppe(module, je_modul):
    gruppen = defaultdict(Counter)
    for mid, m in module.items():
        c = gruppen[m['gruppe']]
        if m['status'] != 'STRENG_NANODA' and mid not in je_modul:
            continue
        c['module'] += 1
        c['gezaehlt'] += m['status'].startswith('STRENG_NANODA')
        for f in ZAEHLFELDER:
            c[f] += int(m.get(f) or 0)
        for f in ('typprotokoll', 'unterstrich', '_proof', '_simp'):
            c[f] += je_modul[mid][f]
    return gruppen


def berichte(q, module, saetze, je_modul, ohne_typ):
    # Namen, die in mehreren Gruppen stehen (gleiche Quelle an zwei Orten)
    namen = defaultdict(list)
    for s in saetze:
        namen[s['name']].append(s['modul'])
    doppelt = [{'name': k, 'module': v, 'quellen_bytegleich': len({module[x]['source_sha256'] for x in v}) == 1}
               for k, v in sorted(namen.items()) if len(v) > 1]
    kopf = {'stand_vom': q['beendet_utc'], 'replay': q['belegverzeichnis'], 'status': q['status'], 'lean': q['lean'],
            'werkzeug_sha256': q['werkzeug_sha256'], 'bibliothek_revisionen': q['bibliothek_revisionen'],
            'mathlib_olean_sha256': q['mathlib_olean_sha256'], 'replay_sha256': q['replay_sha256'],
            'modulliste_sha256': q['modulliste_sha256'], 'negativkontrollen': q['negativkontrollen'],
            'fehlgeschlagen': q['fehlgeschlagen']}
    module_ = [{**{f: m.get(f) for f in MODULFELDER}, **{f: int(m.get(f) or 0) for f in ZAEHLFELDER},
                'deklarierte_axiome': m.get('deklarierte_axiome'), 'fremdabfragen': m.get('fremdabfragen'),
                'abfrage_axiome': m.get('abfrage_axiome')} for m in module.values()]
    kernel = {**kopf, 'standard_axiome': sorted(STANDARD),
              'zahlen': {'saetze_im_typprotokoll': len(saetze), 'verschiedene_namen': len(namen),
                         **dict(Counter(s['kernel'] for s in saetze))},
              'in_mehreren_gruppen': doppelt,
              'saetze': saetze,
              'abweichungen': {
                  'nicht_streng': [{'modul': m['id'], 'status': m['status'], 'rolle': m['rolle'], 'grund': m.get('grund')}
                                   for m in module.values() if not m['status'].startswith('STRENG')],
                  'deklarierte_axiome': [{'modul': m['id'], 'axiome': m['deklarierte_axiome']} for m in module.values()
                                         if m.get('deklarierte_axiome') not in (None, '[]', [])],
                  'fremdabfragen': [{'modul': m['id'], 'abfragen': m.get('fremdabfragen'), 'axiome': m.get('abfrage_axiome')}
                                    for m in module.values() if m.get('fremdabfragen') not in (None, '[]', [])]},
              'grenzen': [
                  'LEAN_OK heißt: Die Deklaration wurde im strikten Lauf mit -DwarningAsError=true elaboriert; ein sorry oder ein \
admit hätte den Lauf beendet. Ihre Axiombasis enthält nur propext, Classical.choice und Quot.sound.',
                  'LEAN_OK sagt nichts über die mathematische Bedeutung: Auch eine Zifferngleichung ist LEAN_OK. Ob ein Lean-Satz eine \
Manuskriptaussage beweist, untersucht der semantische Abdeckungsaudit (MANUSCRIPT_PROOF_COVERAGE.md).',
                  'Leere Typprotokolle (Module ohne eigene Theoreme) sind über ihren Hash nicht eindeutig zuordenbar und hier nicht \
aufgeführt: ' + str(len(ohne_typ)) + ' Dateien.']}
    gruppen = je_gruppe(module, je_modul)
    nanoda = {**kopf,
              'zahlen': {'saetze_im_typprotokoll': len(saetze), **dict(Counter(s['nanoda'] for s in saetze)),
                         'nanoda_laut_quittung': sum(int(m.get('nanoda') or 0) for m in module.values()),
                         'privat_laut_quittung': sum(int(m.get('privat') or 0) for m in module.values())},
              'module_mit_privaten_deklarationen': [
                  {'modul': m['id'], 'typprotokoll': je_modul[m['id']]['typprotokoll'], 'privat': int(m.get('privat') or 0),
                   'nanoda': int(m.get('nanoda') or 0)} for m in module.values()
                  if int(m.get('privat') or 0) and m['id'] in je_modul],
              'saetze': [{'name': s['name'], 'modul': s['modul'], 'nanoda': s['nanoda']} for s in saetze],
              'grenzen': [
                  'NANODA_OK heißt: Der Nanoda-Lauf des Moduls hat so viele Sätze nachgerechnet, wie das Typprotokoll Einträge hat; \
dann ist jeder Eintrag des Moduls erfasst.',
                  'NANODA_MODUL_TEILGEPRUEFT heißt: Das Modul hat private Deklarationen, die Nanoda nicht exportsieht; die Quittung \
zählt sie je Modul, das Typprotokoll unterscheidet sie je Name nicht. Für keinen Namen des Moduls wird NANODA_OK behauptet.',
                  'NICHT_GEPRUEFT heißt: Basismodul mit diagnostischer Kompilierung ohne Nanoda-Lauf.',
                  'NANODA_OK ist eine zweite, unabhängige Prüfung desselben elaborierten Satzes, keine Aussage über dessen Inhalt.']}
    # Zählungen
    g = gruppen
    ssz = ['SSZ-GM', 'SSZ-Core', 'SSZ-V16', 'SSZ-V17', 'SSZ-V18', 'SSZ-V19', 'SSZ-V20', 'SSZ-V21', 'SSZ-V22', 'SSZ-V23', 'SSZ-V24', 'SSZ-Originale']
    z = {**kopf, 'gruppen': {k: dict(v) for k, v in sorted(g.items())}, 'gesamt': dict(sum(g.values(), Counter()))}
    return (
        {**ziele_status(q, module),
         'LEAN_KERNEL_VERIFICATION.json': text(kernel),
         'NANODA_VERIFICATION.json': text(nanoda),
         'ZAEHLUNGEN.json': text(z),
         'LEAN_KERNEL_VERIFICATION.md': kernel_seite(kernel, module, gruppen),
         'NANODA_VERIFICATION.md': nanoda_seite(nanoda, gruppen),
         'ZAEHLUNGEN.md': zaehlungen(q, module, gruppen, ssz)})


def kernel_seite(k, module, gruppen):
    t = ['# Kernel-Verifikation je Deklaration', '',
         f'Stand des strikten Replays: {k["stand_vom"]}, Beleg `{k["replay"]}` ({k["status"]}), Lean {k["lean"]}.',
         'Erzeugt von `tools/build_verification.py` aus der Quittung und den Typprotokollen; Maschinenfassung '
         '[LEAN_KERNEL_VERIFICATION.json](LEAN_KERNEL_VERIFICATION.json).', '',
         f'**{k["zahlen"]["saetze_im_typprotokoll"]} Einträge im Typprotokoll ({k["zahlen"]["verschiedene_namen"]} verschiedene Namen): '
         f'{k["zahlen"].get("LEAN_OK", 0)} LEAN_OK, '
         f'{k["zahlen"].get("LEAN_MIT_AXIOMEN", 0)} mit fremden Axiomen, {k["zahlen"].get("NICHT_VERIFIZIERT", 0)} nicht im '
         'strengen Lauf.**', '',
         '| Gruppe | Module | gezählt | Theoreme (Quittung) | Typprotokoll | davon LEAN_OK |', '|---|---:|---:|---:|---:|---:|']
    for name, c in sorted(gruppen.items()):
        ok = sum(1 for s in k['saetze'] if s['kernel'] == 'LEAN_OK' and s['modul'].startswith(name + '/'))
        t.append(f'| {name} | {c["module"]} | {c["gezaehlt"]} | {c["theoreme"]} | {c["typprotokoll"]} | {ok} |')
    t += ['', '## Abweichungen und Ausnahmen', '',
          f'- Nicht im strengen Lauf: {len(k["abweichungen"]["nicht_streng"])} Module '
          f'({", ".join(sorted({a["rolle"] for a in k["abweichungen"]["nicht_streng"]}))}). '
          'Die zwei Tore sind bewusst rot; ihre Gründe stehen in der Quittung.',
          f'- Im Quelltext deklarierte Axiome: {len(k["abweichungen"]["deklarierte_axiome"])}.',
          f'- Module mit `#print axioms`-Abfragen zu Konstanten anderer Module: {len(k["abweichungen"]["fremdabfragen"])} '
          '(' + ', '.join(f'`{a["modul"]}`' for a in k['abweichungen']['fremdabfragen']) + ').',
          f'- Negativkontrollen des Laufs: {k["negativkontrollen"]}.',
          f'- Namen, die in zwei Gruppen stehen: {len(k["in_mehreren_gruppen"])} (' + '; '.join(
              f'`{d["name"]}` in `{"` und `".join(d["module"])}`, Quellen ' + ('bytegleich' if d['quellen_bytegleich'] else 'verschieden')
              for d in k['in_mehreren_gruppen'][:4]) + ').', '']
    t += ['## Grenzen', ''] + [f'- {x}' for x in k['grenzen']] + ['']
    return '\n'.join(t)


def nanoda_seite(n, gruppen):
    t = ['# Nanoda-Verifikation je Deklaration', '',
         f'Stand des strikten Replays: {n["stand_vom"]}, Beleg `{n["replay"]}`. Erzeugt von `tools/build_verification.py`; '
         'Maschinenfassung [NANODA_VERIFICATION.json](NANODA_VERIFICATION.json).', '',
         f'**{n["zahlen"]["saetze_im_typprotokoll"]} Deklarationen: {n["zahlen"].get("NANODA_OK", 0)} NANODA_OK, '
         f'{n["zahlen"].get("NANODA_MODUL_TEILGEPRUEFT", 0)} in Modulen mit privaten Deklarationen (je Name nicht '
         f'unterscheidbar), {n["zahlen"].get("NICHT_GEPRUEFT", 0)} nicht geprüft (Basismodule).** Die Quittung zählt '
         f'{n["zahlen"]["nanoda_laut_quittung"]} mit Nanoda nachgerechnete und {n["zahlen"]["privat_laut_quittung"]} private Sätze.', '',
         '| Gruppe | Typprotokoll | NANODA_OK | Modul teilgeprüft | nicht geprüft | privat (Quittung) |', '|---|---:|---:|---:|---:|---:|']
    for name, c in sorted(gruppen.items()):
        xs = [s for s in n['saetze'] if s['modul'].startswith(name + '/')]
        a = Counter(s['nanoda'] for s in xs)
        t.append(f'| {name} | {len(xs)} | {a["NANODA_OK"]} | {a["NANODA_MODUL_TEILGEPRUEFT"]} | {a["NICHT_GEPRUEFT"]} | {c["privat"]} |')
    t += ['', '## Grenzen', ''] + [f'- {x}' for x in n['grenzen']] + ['']
    return '\n'.join(t)


def zaehlungen(q, module, gruppen, ssz):
    g = gruppen
    ges = sum(g.values(), Counter())
    forschung = [m for m in module.values() if m['status'] == 'STRENG_NANODA']
    basis = [m for m in module.values() if m['status'] == 'STRENG_DIAGNOSE']
    z = q['zahlen']
    t = ['# Erklärung der Zählungen', '',
         'Alle Zahlen stammen aus der Quittung und den Typprotokollen des aktuellen Laufs '
         f'({q["beendet_utc"]}). Erzeugt von `tools/build_verification.py`; Tabellen in [ZAEHLUNGEN.json](ZAEHLUNGEN.json).', '',
         '## Die verschiedenen Zahlen des Laufs', '',
         '| Zahl | Bedeutung |', '|---|---|',
         f'| {len(module)} | geführte Einträge in der Quittung: {z["module"]} gezählte Forschungsmodule, {len(basis)} Basismodule, '
         f'{z["tore"]} Tore und {sum(1 for m in module.values() if m["status"] == "AUSGENOMMEN")} Ausnahmen; die Modulliste '
         '`forschung/module.json` führt jede Lean-Datei einmal |',
         f'| {z["theoreme"]} | Theoreme in den gezählten Forschungsmodulen: Diagnose jedes Theorems im Lauf, einschließlich '
         'automatisch erzeugter Hilfssätze der Taktiken und als `private` erklärter Sätze |',
         f'| {ges["typprotokoll"]} | Einträge im Typprotokoll aller Gruppen: die {z["theoreme"]} Theoreme der Forschungsmodule plus '
         f'{ges["typprotokoll"] - z["theoreme"]} Theoreme der Basismodule. Vier Namen stehen in zwei Gruppen: `VolterraCore.*` '
         'in Mathverify und in den eigenen Quellsätzen (gleiche Quelle an zwei Orten, bytegleich) |',
         (f'| {z["nanoda"]} | alle Theoreme der gezählten Forschungsmodule, die Nanoda zusätzlich nachgerechnet hat '
          f'(`nanoda_umfang: alle_theoreme`, einschließlich {sum(int(m.get("privat") or 0) for m in forschung)} privater Deklarationen) |'
          if z["nanoda"] == z["theoreme"] else
          f'| {z["nanoda"]} | öffentliche Sätze, die Nanoda zusätzlich nachgerechnet hat: {z["theoreme"]} abzüglich '
          f'{sum(int(m.get("privat") or 0) for m in forschung)} privater Deklarationen der Forschungsmodule |'),
         f'| {z["quelldatei_saetze"]} | Sätze, die im Quelltext der Forschungsmodule ausdrücklich deklariert sind. Von den übrigen '
         f'{z["theoreme"] - z["quelldatei_saetze"]} tragen {sum(c["unterstrich"] for k, c in g.items() if k != "")} Namen im gesamten '
         'Typprotokoll einen führenden Unterstrich (automatisch erzeugte Hilfssätze: `_simp` aus Vereinfachungstaktiken, `_proof` aus '
         'Beweistaktiken); die übrigen sind weitere automatisch erzeugte oder private Deklarationen |',
         f'| {sum(g[k]["quelldatei_saetze"] for k in ssz)} | davon Quelltext-Sätze in den SSZ-Gruppen: Gesamtmanuskript V1–V12 '
         f'{g["SSZ-GM"]["quelldatei_saetze"]}, Carmen Core 0.4 {g["SSZ-Core"]["quelldatei_saetze"]}, Phasenmodelle V16–V24 '
         f'{sum(g[k]["quelldatei_saetze"] for k in ssz if k.startswith("SSZ-V"))}, Originalarbeiten {g["SSZ-Originale"]["quelldatei_saetze"]} |',
         f'| {z["deklarationen"]} | Abfragen (`#check`, `#print axioms` und gleichartige) im Quelltext der gezählten Module |', '',
         '## Gruppe für Gruppe', '',
         '| Gruppe | Einträge | gezählt | Theoreme | Quelltext-Sätze | Typprotokoll | Unterstrich-Namen | privat | Nanoda |',
         '|---|---:|---:|---:|---:|---:|---:|---:|---:|']
    for name, c in sorted(g.items()):
        t.append(f'| {name} | {c["module"]} | {c["gezaehlt"]} | {c["theoreme"]} | {c["quelldatei_saetze"]} | {c["typprotokoll"]} | '
                 f'{c["unterstrich"]} | {c["privat"]} | {c["nanoda"]} |')
    t.append(f'| **Summe** | {ges["module"]} | {ges["gezaehlt"]} | {ges["theoreme"]} | {ges["quelldatei_saetze"]} | {ges["typprotokoll"]} | '
             f'{ges["unterstrich"]} | {ges["privat"]} | {ges["nanoda"]} |')
    t += ['', '## Frühere Läufe (historische Vergleichszahlen aus dem Änderungsprotokoll)', '',
          '| Lauf | Gruppen | gezählte Module | Theoreme | Quelltext-Sätze | Nanoda |', '|---|---:|---:|---:|---:|---:|',
          '| 1 (10.12., vormittags; nur `forschung/` und Mathverify-Schnappschuss) | 14 | 108 | 1903 | 950 | 1880 |',
          '| 2 (10.12.; eigene Quellsätze und vier verwandte Beweise) | 17 | 175 | 2586 | 1258 | 2444 |',
          '| 3 (10.12.; Sammeldateien der Fassungen v1 bis v11) | 18 | 185 | 2586 | 1258 | 2444 |',
          '| 4 bis 11 (10.12.; neuntes Ziel im Tor, Torkontrollen, kommentarbewusstes Replay-Werkzeug) | 18 | 185 | 2586 | 1258 | 2444 |',
          f'| Aktueller Lauf ({q["beendet_utc"][:10]}) | {z["gruppen"]} | {z["module"]} | {z["theoreme"]} | {z["quelldatei_saetze"]} | {z["nanoda"]} |', '',
          'Die Differenzen sind Zuwächse an Quelltext bei unveränderter Zählweise. 1903 − 1880 = 23 war die Zahl privater Sätze des '
          'ersten Laufs; 113 war die Zahl geführter Dateien und 108 die Zahl gezählter Module (der Unterschied: Basismodule, Tor, Ausnahme).', '',
          '## Was keine dieser Zahlen sagt', '',
          'Keine Zahl misst, wie viel von den mathematischen Aussagen der Manuskripte formal bewiesen ist. Ein Ziffernsatz wie '
          '`1 + 3 * (-1 / 3) = 0` zählt als Theorem genau so wie ein struktureller Satz. Der semantische Abdeckungsaudit '
          '([MANUSCRIPT_PROOF_COVERAGE.md](MANUSCRIPT_PROOF_COVERAGE.md)) ordnet jede Manuskriptaussage einem Lean-Satz zu.', '']
    return '\n'.join(t)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen sind Fehler')
    args = p.parse_args()
    out = berichte(*sammeln())
    for name, inhalt in out.items():
        f = ABD / name
        if args.check:
            need(f.is_file() and f.read_text(encoding='utf-8') == inhalt, f'stale verification report: {name}')
        else:
            f.write_text(inhalt, encoding='utf-8')
    k = json.loads(out['LEAN_KERNEL_VERIFICATION.json'])['zahlen']
    n = json.loads(out['NANODA_VERIFICATION.json'])['zahlen']
    print(f"VERIFICATION_OK {k['saetze_im_typprotokoll']} declarations; kernel {k.get('LEAN_OK', 0)} OK; "
          f"nanoda {n.get('NANODA_OK', 0)} OK, {n.get('NANODA_MODUL_TEILGEPRUEFT', 0)} in partly checked modules, "
          f"{n.get('NICHT_GEPRUEFT', 0)} not checked")


if __name__ == '__main__':
    sys.exit(main())
