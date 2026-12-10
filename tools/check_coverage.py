#!/usr/bin/env python3
"""Semantischer Abdeckungsaudit: Einheitendateien prüfen, Verifikation aus dem Replay-Beleg beilegen, Berichte erzeugen.

    python3 -IB tools/check_coverage.py [--check] [EINHEIT ...]

Grundlagen
- forschung/abdeckung/EINHEITEN.json: die geprüften Einheiten (Dokumente) mit Textgrundlage und Lean-Gruppen.
- forschung/abdeckung/claims/<EINHEIT>.json: die Aussagen (Claims) einer Einheit, erhoben von einem unabhängigen
  Auditor (Aufbau und Regeln: forschung/abdeckung/AUDIT_LEITFADEN.md).
- forschung/abdeckung/gegenpruefung/<EINHEIT>.json: Urteil eines getrennten Gegenprüfers.
- forschung/belege/quittung.json und die Typdateien des Replay: elaborierte Typen, Axiome und Prüfstatus jeder
  zitierten Lean-Konstante. Die Verifikationsachse wird aus diesen Belegen belegt, nie vom Auditor behauptet.

Ohne --check werden die geprüften Fassungen unter forschung/abdeckung/geprueft/ und die verbindlichen Berichte
(MANUSCRIPT_PROOF_COVERAGE, MISSING_FORMALIZATIONS, OPEN_THEOREMS, REFUTED_THEOREMS, SEMANTIC_EQUIVALENCE_AUDIT,
CLAIM_DEPENDENCY_GRAPH) neu erzeugt. --check schreibt nichts: jede vorhandene Einheit muss gültig sein und die Berichte
müssen dem Stand der vorhandenen Einheiten entsprechen; mit --vollstaendig muss außerdem jede geforderte Einheit eine
Auditdatei haben. Abweichungen sind Fehler.
Die Textgrundlage (Manuskript) liegt nicht im Repo; ist sie auf diesem Rechner vorhanden, wird jedes Zitat Wort für
Wort gegen sie geprüft, sonst wird nur der Aufbau geprüft und die Prüfung als nicht ausgeführt vermerkt.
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
STANDARD_AXIOME = {'propext', 'Classical.choice', 'Quot.sound'}
SAETZE = {'THEOREM', 'LEMMA', 'COROLLARY', 'PROPOSITION', 'CLAIM'}
ARTEN = {'DEFINITION', 'THEOREM', 'LEMMA', 'COROLLARY', 'PROPOSITION', 'CLAIM', 'COUNTERMODEL', 'CONJECTURE', 'QUESTION',
         'PHYSICAL_ASSUMPTION', 'INTERPRETATION', 'NUMERICS', 'NOTATION', 'EXAMPLE', 'OTHER'}
MATHEMATIK = {'PROVEN_ANALYTIC', 'OPEN', 'REFUTED', 'CONDITIONAL', 'NUMERICAL_ONLY', 'PHYSICAL_POSTULATE', 'DEFINITION',
              'UNKLAR'}
ABDECKUNG = {'FULLY_FORMALIZED', 'PARTIALLY_FORMALIZED', 'NOT_FORMALIZED', 'NOT_APPLICABLE'}
BEZIEHUNG = {'EXACT', 'PART', 'WEAKER', 'STRONGER', 'DEFINITION_ONLY', 'PREREQUISITE_ONLY', 'NOTATION_ONLY', 'DIFFERENT'}
PHYSIK = {'REFERENCE_MODEL', 'CONSISTENT', 'TENSION', 'CONTRADICTION', 'UNTESTED', 'NOT_APPLICABLE'}
ENTSCHEIDUNG = {'BESTAETIGT', 'KORRIGIERT', 'WIDERSPRUCHEN'}


def need(ok, grund):
    if not ok:
        raise SystemExit(f'COVERAGE_FAIL {grund}')


def load(pfad):
    return json.loads(Path(pfad).read_text(encoding='utf-8'))


def text(wert):
    return json.dumps(wert, ensure_ascii=False, indent=1) + '\n'


def norm(s):
    return re.sub(r'\s+', ' ', s.replace('\u00ad', '')).strip()


def lean_index():
    """Alle Konstanten des strikten Replays: vollständiger Name → Modul, elaborierter Typ, Axiome, Prüfstatus."""
    quittung = load(ROOT / 'forschung/belege/quittung.json')
    status = {m['id']: m for m in quittung['module']}
    # Dateinamen der Typdateien ersetzen Punkte durch Unterstriche; sicher zugeordnet wird über die in der Quittung
    # festgehaltene Prüfsumme der Typdatei.
    nach_sha = {m['typen_sha256']: m['id'] for m in quittung['module'] if m.get('typen_sha256')}
    index = {}
    # Der Pfad in der Quittung ist relativ zu forschung/.
    for datei in sorted((ROOT / 'forschung' / quittung['belegverzeichnis'] / 'typen').glob('*.json')):
        modul_id = nach_sha.get(hashlib.sha256(datei.read_bytes()).hexdigest(), datei.stem.replace('__', '/', 1))
        m = status.get(modul_id)
        eintraege = load(datei)
        nanoda = int(m.get('nanoda') or 0) if m else 0
        for e in eintraege:
            streng = bool(m) and m['status'].startswith('STRENG')
            fremd = sorted(set(e['axioms']) - STANDARD_AXIOME)
            # Nanoda-Status je Name: vollständig geprüft nur, wenn das ganze Modul geprüft ist. Hat ein Modul private
            # Deklarationen (2 586 − 142 = 2 444 insgesamt), ist je Name nicht unterscheidbar, ob er dazugehört.
            if not streng:
                nanoda_status = 'NICHT_IM_REPLAY'
            elif m['status'] == 'STRENG_NANODA' and nanoda >= len(eintraege):
                nanoda_status = 'NANODA_OK'
            elif m['status'] == 'STRENG_NANODA':
                nanoda_status = 'NANODA_MODUL_TEILGEPRUEFT'
            else:
                nanoda_status = 'NICHT_GEPRUEFT'          # Basismodul ohne Nanoda-Lauf
            index[e['name']] = {
                'modul_id': modul_id, 'gruppe': modul_id.split('/')[0], 'typ': e['type'], 'axiome': e['axioms'],
                'fremde_axiome': fremd, 'modul_status': m['status'] if m else None,
                'quelldatei': m['pfad'] if m else None, 'quelle_sha256': m['source_sha256'] if m else None,
                'kernel': 'LEAN_OK' if streng and not fremd else ('LEAN_MIT_AXIOMEN' if streng else 'NICHT_IM_REPLAY'),
                'nanoda': nanoda_status}
    return index, quittung


def belege_lean(zitat, index, gruppen):
    """Eine Lean-Angabe des Auditors auflösen: (modul, name) oder vollständiger Name."""
    voll = zitat.get('name', '') if '.' in zitat.get('name', '') else f"{zitat.get('modul', '')}.{zitat.get('name', '')}"
    voll = voll.lstrip('.')
    treffer = index.get(voll)
    if treffer is None:
        kandidaten = [k for k in index if k.endswith('.' + zitat.get('name', ''))]
        need(len(kandidaten) == 1, f'Lean constant not unique or unknown: {zitat} ({len(kandidaten)} candidates)')
        voll = kandidaten[0]
        treffer = index[voll]
    return voll, treffer


def pruefe_einheit(einheit, einheiten, index, roh=False):
    """Eine Einheitendatei prüfen und mit Belegen anreichern. Liefert die geprüfte Fassung."""
    d = load(ABD / 'claims' / f'{einheit}.json')
    fehler = []

    def pf(ok, grund):
        if not ok:
            fehler.append(grund)
    pf(d.get('schema_version') == 1, 'unknown schema version')
    pf(d.get('einheit') == einheit, f'unit mismatch: {d.get("einheit")}')
    pf(isinstance(d.get('claims'), list) and d['claims'], 'no claims')
    einheit_def = einheiten.get(einheit, {})
    pf(d.get('titel') == einheit_def.get('titel'), 'titel weicht von EINHEITEN.json ab')
    quelle_def = einheit_def.get('text', {})
    pf(d.get('quelle', {}).get('text') == quelle_def.get('pfad') and d.get('quelle', {}).get('sha256') == quelle_def.get('sha256'),
       'quelle weicht von EINHEITEN.json ab')
    quelldatei = Path(quelle_def.get('pfad', ''))
    quelle = None
    if quelldatei.is_file():
        with quelldatei.open('rb') as f:
            pf(hashlib.file_digest(f, 'sha256').hexdigest() == quelle_def.get('sha256'), 'text basis differs from EINHEITEN.json')
        quelle = norm(quelldatei.read_text(encoding='utf-8', errors='replace'))
    zeilen = quelldatei.read_text(encoding='utf-8', errors='replace').splitlines() if quelle is not None else []
    ids, zitate, gesehen = [], [], set()
    for c in d['claims']:
        pf(re.fullmatch(rf'{re.escape(einheit)}-C\d{{3}}', c.get('id', '')) is not None, f'bad claim id: {c.get("id")}')
        pf(c.get('id') not in gesehen, f'duplicate claim id: {c.get("id")}')
        gesehen.add(c.get('id'))
        pf(c.get('art') in ARTEN, f'{c.get("id")}: art')
        pf(c.get('status_mathematik') in MATHEMATIK, f'{c.get("id")}: status_mathematik')
        pf(c.get('abdeckung') in ABDECKUNG, f'{c.get("id")}: abdeckung')
        pf(c.get('status_physik') in PHYSIK, f'{c.get("id")}: status_physik')
        pf(bool(c.get('aussage', '').strip()), f'{c.get("id")}: aussage fehlt')
        pf(bool(c.get('zitat', '').strip()), f'{c.get("id")}: zitat fehlt')
        if c.get('status_mathematik') in {'PROVEN_ANALYTIC', 'REFUTED', 'CONDITIONAL'}:
            pf(bool(c.get('beleg_mathematik', '').strip()), f'{c.get("id")}: beleg_mathematik fehlt')
        if c['abdeckung'] in {'PARTIALLY_FORMALIZED', 'NOT_FORMALIZED'}:
            pf(bool(c.get('luecke', '').strip()), f'{c.get("id")}: luecke fehlt')
        if c.get('status_physik') not in {'NOT_APPLICABLE', 'UNTESTED'}:
            pf(bool(c.get('beleg_physik', '').strip()), f'{c.get("id")}: beleg_physik fehlt')
        stelle = c.get('fundstelle', {})
        pf(isinstance(stelle.get('zeile_von'), int) and isinstance(stelle.get('zeile_bis'), int)
           and 1 <= stelle['zeile_von'] <= stelle['zeile_bis'], f'{c.get("id")}: fundstelle')
        # Zitat Wort für Wort gegen die Textgrundlage
        c['zitat_geprueft'] = None
        if quelle is not None:
            n = norm(c.get('zitat', ''))
            pf(len(n) >= 20, f'{c.get("id")}: zitat zu kurz')
            pf(n in quelle, f'{c.get("id")}: zitat steht nicht Wort für Wort in der Textgrundlage')
            ausschnitt = norm(' '.join(zeilen[stelle['zeile_von'] - 1:stelle['zeile_bis']])) if zeilen else ''
            pf(n in ausschnitt or ausschnitt and n.replace(' ', '') in ausschnitt.replace(' ', ''),
               f'{c.get("id")}: zitat steht nicht in den genannten Zeilen')
            c['zitat_geprueft'] = True
            pf(stelle['zeile_bis'] <= len(zeilen), f'{c.get("id")}: zeile_bis außerhalb der Datei')
        # Lean-Angaben auflösen und Verifikation aus dem Beleg beilegen
        angebote = []
        for z in c.get('lean', []):
            pf(z.get('beziehung') in BEZIEHUNG, f'{c.get("id")}: beziehung')
            pf(bool(z.get('erklaerung', '').strip()), f'{c.get("id")}: erklaerung fehlt')
            try:
                voll, t = belege_lean(z, index, None)
            except SystemExit as e:
                fehler.append(f'{c.get("id")}: {e}')
                continue
            angebote.append({'name': voll, 'beziehung': z['beziehung'], 'erklaerung': z['erklaerung'], **t})
        c['lean_beleg'] = angebote
        exakt = [a for a in angebote if a['beziehung'] == 'EXACT' and a['kernel'] == 'LEAN_OK']
        if c['abdeckung'] == 'FULLY_FORMALIZED':
            pf(exakt, f'{c.get("id")}: FULLY_FORMALIZED ohne äquivalenten, kernelgeprüften Lean-Satz')
            pf(c.get('status_mathematik') in {'PROVEN_ANALYTIC', 'DEFINITION'}, f'{c.get("id")}: FULLY_FORMALIZED bei {c.get("status_mathematik")}')
        elif c['abdeckung'] == 'PARTIALLY_FORMALIZED':
            pf(angebote and not exakt, f'{c.get("id")}: PARTIALLY_FORMALIZED verlangt Lean-Teilbezug ohne äquivalenten Satz')
        elif c['abdeckung'] == 'NOT_FORMALIZED':
            pf(not angebote, f'{c.get("id")}: NOT_FORMALIZED trotz Lean-Angaben')
        else:
            pf(not angebote or c.get('art') in {'DEFINITION', 'NOTATION', 'PHYSICAL_ASSUMPTION'},
               f'{c.get("id")}: NOT_APPLICABLE mit Lean-Angaben')
        c['verifikation'] = ('LEAN_OK' if exakt else 'TEIL_LEAN_OK' if any(a['kernel'] == 'LEAN_OK' for a in angebote)
                             else 'LEAN_MIT_AXIOMEN' if angebote else 'NONE')
        c['nanoda'] = ('NANODA_OK' if any(a['nanoda'] == 'NANODA_OK' for a in exakt) else
                       'TEIL_NANODA_OK' if any(a['nanoda'] == 'NANODA_OK' for a in angebote) else
                       'NICHT_GEPRUEFT' if angebote else 'NONE')
        ids.append(c['id'])
    pf(ids == sorted(ids), 'claim ids not in order')
    # Vollständigkeitsangabe des Auditors gegen die Datei
    v = d.get('vollstaendigkeit', {})
    satzart = [c for c in d['claims'] if c['art'] in SAETZE]
    pf(isinstance(v.get('saetze_gezaehlt'), int) and v['saetze_gezaehlt'] == len(satzart),
       f'vollstaendigkeit.saetze_gezaehlt ({v.get("saetze_gezaehlt")}) != Zahl der Satzaufzeichnungen ({len(satzart)})')
    pf(bool(v.get('begruendung', '').strip()), 'vollstaendigkeit.begruendung fehlt')
    # Lean-Sätze der Gruppen ohne zugehörige Aussage: vom Werkzeug gezählt, nicht vom Auditor behauptet
    zitiert = {a['name'] for c in d['claims'] for a in c['lean_beleg']}
    gruppen = einheiten.get(einheit, {}).get('lean_gruppen', [])
    ohne = sorted(k for k, t in index.items() if t['gruppe'] in gruppen and k not in zitiert)
    d['lean_ohne_claim'] = ohne
    d['text_geprueft'] = quelle is not None
    gp = ABD / 'gegenpruefung' / f'{einheit}.json'
    d['gegenpruefung'] = None
    if gp.is_file():
        g = load(gp)
        urteil = g.get('urteil', {})
        pf(set(urteil) == set(ids), f'gegenpruefung: Urteile ({len(urteil)}) decken nicht alle Aussagen ({len(ids)})')
        pf(g.get('gesamteurteil') in {'VOLLSTAENDIG', 'LUECKENHAFT', 'FEHLERHAFT'}, 'gegenpruefung: gesamteurteil')
        for c in d['claims']:
            u = urteil.get(c['id'], {})
            pf(u.get('entscheidung') in ENTSCHEIDUNG, f'gegenpruefung {c["id"]}: entscheidung')
            pf(bool(u.get('kommentar', '').strip()), f'gegenpruefung {c["id"]}: kommentar')
        d['gegenpruefung'] = {'gesamteurteil': g.get('gesamteurteil'), 'saetze_uebersehen': g.get('saetze_uebersehen', []),
                              'offene_punkte': g.get('offene_punkte', []),
                              'urteile': {k: v.get('entscheidung') for k, v in urteil.items()}}
    need(not fehler, f'{einheit}: ' + '; '.join(fehler[:25]))
    for c in d['claims']:
        c['stand'] = ('GEPRUEFT' if d['gegenpruefung'] and d['gegenpruefung']['urteile'].get(c['id']) == 'BESTAETIGT'
                      else 'KORRIGIERT' if d['gegenpruefung'] else 'AUDITIERT')
    return d


def zeile(s):
    return norm(str(s))


def berichte(geprueft, quittung):
    """Die verbindlichen Berichte aus den geprüften Fassungen (deterministisch): {Pfad unter forschung/abdeckung: Inhalt}."""
    out = {f'geprueft/{e}.json': text(d) for e, d in sorted(geprueft.items())}
    alle = [(e, c) for e, d in sorted(geprueft.items()) for c in d['claims']]
    zahlen = Counter((c['status_mathematik'], c['abdeckung']) for _, c in alle)
    gesamt = Counter(c['abdeckung'] for _, c in alle)
    bewiesen = [c for _, c in alle if c['status_mathematik'] == 'PROVEN_ANALYTIC' and c['art'] in SAETZE]
    b = Counter(c['abdeckung'] for c in bewiesen)
    ohne = {e: d['lean_ohne_claim'] for e, d in sorted(geprueft.items())}

    def titel(e):
        return geprueft[e].get('titel') or ''

    t = ['# Abdeckung der Manuskriptaussagen durch formale Beweise', '',
         f'Erzeugt von `tools/check_coverage.py`; Replay-Beleg `{quittung["belegverzeichnis"]}` '
         f'({quittung["zahlen"]["theoreme"]} Theoreme in {quittung["zahlen"]["module"]} Modulen).', '',
         'Jede Aussage (Claim) eines Manuskripts hat eine feste Nummer, ein wörtliches Zitat mit Fundstelle, einen '
         'mathematischen Status, einen Abdeckungsgrad und – soweit Lean-Sätze genannt sind – den aus dem Replay-Beleg '
         'belegten Verifikationsstatus. Die Verifikation ist nie die Behauptung eines Auditors: Jede genannte '
         'Lean-Konstante muss im elaborierten Typprotokoll des strikten Replays stehen.', '',
         'Abdeckungsgrade: FULLY_FORMALIZED (ein kernelgeprüfter Lean-Satz von gleicher Stärke und gleichem Inhalt), '
         'PARTIALLY_FORMALIZED (nur Teil, Spezialfall, schwächere Folgerung, Voraussetzung, Definition oder Notation), '
         'NOT_FORMALIZED (kein Bezug), NOT_APPLICABLE (keine mathematische Aussage, die eines Beweises fähig ist).', '',
         '## Gesamtzahl', '', f'{len(alle)} Aussagen in {len(geprueft)} geprüften Einheiten.', '',
         f'**Davon analytisch bewiesene Sätze (Satzart mit Beweis im Manuskript): {len(bewiesen)}. Hiervon vollständig '
         f'formalisiert: {b["FULLY_FORMALIZED"]}; teilweise: {b["PARTIALLY_FORMALIZED"]}; nicht: {b["NOT_FORMALIZED"]}.**',
         f'Alle Aussagen: vollständig {gesamt["FULLY_FORMALIZED"]}, teilweise {gesamt["PARTIALLY_FORMALIZED"]}, '
         f'nicht {gesamt["NOT_FORMALIZED"]}, nicht anwendbar {gesamt["NOT_APPLICABLE"]}.', '',
         '| Mathematischer Status | Abdeckung | Anzahl |', '|---|---|---:|']
    t += [f'| {m} | {ab} | {n} |' for (m, ab), n in sorted(zahlen.items())]
    t += ['', '## Einheiten', '',
          '| Einheit | Titel | Aussagen | Satzart | FULLY | PARTIELL | NICHT | N/A | Gegenprüfung |', '|---|---|---:|---:|---:|---:|---:|---:|---|']
    for e in sorted(geprueft):
        cs = geprueft[e]['claims']
        a = Counter(c['abdeckung'] for c in cs)
        g = geprueft[e]['gegenpruefung']
        t.append(f'| {e} | {titel(e)} | {len(cs)} | {sum(c["art"] in SAETZE for c in cs)} | {a["FULLY_FORMALIZED"]} | '
                 f'{a["PARTIALLY_FORMALIZED"]} | {a["NOT_FORMALIZED"]} | {a["NOT_APPLICABLE"]} | '
                 f'{g["gesamteurteil"] if g else "steht aus"} |')
    if any(ohne.values()):
        t += ['', '## Lean-Sätze ohne zugehörige Manuskriptaussage', '',
              'Vom Werkzeug gezählt: Sätze der Lean-Gruppen einer Einheit, die von keiner Aussage dieser Einheit genannt '
              'werden. Sie sind geprüft, aber es ist nicht belegt, welche Aussage des Manuskripts sie tragen.', '']
        t += [f'- {e}: {len(names)}' + (' – ' + ', '.join(f'`{n.rsplit(".", 1)[-1]}`' for n in names[:12])
                                        + (' …' if len(names) > 12 else '') if names else '') for e, names in ohne.items() if names]
    out['MANUSCRIPT_PROOF_COVERAGE.md'] = '\n'.join(t) + '\n'
    out['MANUSCRIPT_PROOF_COVERAGE.json'] = text({
        'stand_vom': quittung['beendet_utc'], 'replay': quittung['belegverzeichnis'],
        'zahlen': {'aussagen': len(alle), 'einheiten': len(geprueft), 'bewiesene_saetze': len(bewiesen),
                   'bewiesen_fully': b['FULLY_FORMALIZED'], 'bewiesen_partiell': b['PARTIALLY_FORMALIZED'],
                   'bewiesen_nicht': b['NOT_FORMALIZED'], 'abdeckung': dict(gesamt),
                   'mathematik': dict(Counter(c['status_mathematik'] for _, c in alle))},
        'einheiten': [{'einheit': e, 'titel': titel(e), 'aussagen': len(d['claims']),
                       'abdeckung': dict(Counter(c['abdeckung'] for c in d['claims'])),
                       'mathematik': dict(Counter(c['status_mathematik'] for c in d['claims'])),
                       'gegenpruefung': (d['gegenpruefung'] or {}).get('gesamteurteil'),
                       'text_geprueft': d['text_geprueft'], 'lean_ohne_claim': len(d['lean_ohne_claim'])}
                      for e, d in sorted(geprueft.items())],
        'aussagen': [{'einheit': e, **{k: c.get(k) for k in (
                        'id', 'art', 'status_mathematik', 'abdeckung', 'verifikation', 'nanoda', 'status_physik', 'stand',
                        'fundstelle', 'aussage', 'beleg_mathematik', 'luecke', 'haengt_ab')},
                      'lean': [{'name': x['name'], 'beziehung': x['beziehung'], 'typ': x['typ'], 'kernel': x['kernel'],
                                'nanoda': x['nanoda'], 'fremde_axiome': x['fremde_axiome']} for x in c['lean_beleg']]}
                     for e, c in alle]})
    m = ['# Fehlende Formalisierungen', '',
         'Alle Aussagen mit Beweis oder offenem Status, die nicht vollständig formalisiert sind – mit der Lücke, die ein '
         'formaler Beweis schließen müsste. Die Nummern sind über alle Berichte hinweg dieselben.', '']
    for e in sorted(geprueft):
        cs = [c for c in geprueft[e]['claims'] if c['abdeckung'] in {'PARTIALLY_FORMALIZED', 'NOT_FORMALIZED'}
              and c['status_mathematik'] in {'PROVEN_ANALYTIC', 'OPEN', 'CONDITIONAL'}]
        if cs:
            m += [f'## {e} – {titel(e)} ({len(cs)})', '']
            for c in cs:
                m.append(f'- **{c["id"]}** ({c["art"]}, {c["status_mathematik"]}, {c["abdeckung"]}): {zeile(c["aussage"])}')
                m.append(f'  - Lücke: {zeile(c["luecke"])}')
                if c['lean_beleg']:
                    m.append('  - Lean-Bezug: ' + '; '.join(f'`{x["name"]}` ({x["beziehung"]})' for x in c['lean_beleg']))
            m.append('')
    out['MISSING_FORMALIZATIONS.md'] = '\n'.join(m) + '\n'
    for name, status_, uberschrift in (('OPEN_THEOREMS.md', 'OPEN', 'Offene Sätze und Vermutungen'),
                                       ('REFUTED_THEOREMS.md', 'REFUTED', 'Widerlegte Sätze')):
        xs = [(e, c) for e, c in alle if c['status_mathematik'] == status_]
        s = [f'# {uberschrift}', '', f'{len(xs)} Aussagen mit mathematischem Status {status_}. Sie bleiben als solche '
              'registriert; keine Umbenennung in bewiesene Resultate.', '']
        s += [f'- **{c["id"]}** ({e}, {c["art"]}): {zeile(c["aussage"])} – Beleg: {zeile(c.get("beleg_mathematik", ""))}'
              for e, c in xs]
        out[name] = '\n'.join(s) + '\n'
    s = ['# Semantische Äquivalenz: Manuskriptaussage und Lean-Typ', '',
         'Je Aussage mit Lean-Bezug: die Aussage, der elaborierte Typ aus dem Replay-Beleg, die vom Auditor bestimmte '
         'Beziehung und seine Begründung. EXACT heißt gleich starker, inhaltlich gleicher Satz; WEAKER heißt, der Lean-Satz '
         'ist schwächer als die Manuskriptaussage (Spezialfall, schwächere Folgerung); PART heißt, er deckt nur einen Schritt. '
         'Nur EXACT mit kernelgeprüftem Satz zählt als vollständig formalisiert.', '']
    for e, c in alle:
        if not c['lean_beleg']:
            continue
        s += [f'## {c["id"]} ({e})', '', f'Aussage: {zeile(c["aussage"])}', '',
              f'Status {c["status_mathematik"]}, Abdeckung {c["abdeckung"]}, Verifikation {c["verifikation"]}, '
              f'Nanoda {c["nanoda"]}.', '']
        for x in c['lean_beleg']:
            s += [f'- `{x["name"]}` – **{x["beziehung"]}** ({x["kernel"]}, {x["nanoda"]}; Modul `{x["modul_id"]}`)',
                  f'  - Typ: `{x["typ"]}`', f'  - Begründung: {zeile(x["erklaerung"])}']
        s.append('')
    out['SEMANTIC_EQUIVALENCE_AUDIT.md'] = '\n'.join(s) + '\n'
    knoten, kanten, namen = [], [], set()
    for e, c in alle:
        gp = (geprueft[e]['gegenpruefung'] or {}).get('urteile', {})
        knoten.append({'id': c['id'], 'einheit': e, 'art': c['art'], 'status_mathematik': c['status_mathematik'],
                       'abdeckung': c['abdeckung'], 'verifikation': c['verifikation'], 'gegenpruefung': gp.get(c['id'])})
        namen.add(c['id'])
        kanten += [{'von': c['id'], 'nach': x['name'], 'art': 'lean', 'beziehung': x['beziehung'], 'kernel': x['kernel']}
                   for x in c['lean_beleg']]
    namen |= {k['nach'] for k in kanten}
    kanten += [{'von': a, 'nach': c['id'], 'art': 'manuskript'} for _, c in alle for a in c.get('haengt_ab', []) if a in namen]
    out['CLAIM_DEPENDENCY_GRAPH.json'] = text({'knoten': knoten, 'kanten': kanten})
    return out


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen sind Fehler')
    p.add_argument('--vollstaendig', action='store_true', help='mit --check: außerdem muss jede als gefordert verzeichnete '
                    'Einheit eine Auditdatei haben')
    p.add_argument('einheiten', nargs='*', help='nur diese Einheiten (Voreinstellung: alle mit Einheitendatei)')
    args = p.parse_args()
    einheiten = load(ABD / 'EINHEITEN.json')
    index, quittung = lean_index()
    vorh = sorted(f.stem for f in (ABD / 'claims').glob('*.json'))
    gewaehlt = args.einheiten or vorh
    need(set(gewaehlt) <= set(vorh), f'no claims file for: {sorted(set(gewaehlt) - set(vorh))}')
    gefordert = {e for e, v in einheiten.items() if v.get('audit') == 'gefordert'}
    need(set(vorh) <= set(einheiten), f'claims file without unit: {sorted(set(vorh) - set(einheiten))}')
    if args.check and args.vollstaendig:
        need(set(vorh) == gefordert, f'audited units {sorted(set(vorh) ^ gefordert)} differ from required units')
    geprueft = {e: pruefe_einheit(e, einheiten, index) for e in gewaehlt}
    ber = berichte(geprueft, quittung)
    if not args.check:
        (ABD / 'geprueft').mkdir(exist_ok=True)
        for name, inhalt in ber.items():
            (ABD / name).write_text(inhalt, encoding='utf-8')
    elif not args.einheiten:      # Prüfung des Ganzen: alle Berichte müssen dem Stand der vorhandenen Einheiten entsprechen
        for name, inhalt in ber.items():
            f = ABD / name
            need(f.is_file(), f'missing report: {name}')
            need(f.read_text(encoding='utf-8') == inhalt, f'stale report: {name}')
    n = sum(len(d['claims']) for d in geprueft.values())
    a = Counter(c['abdeckung'] for d in geprueft.values() for c in d['claims'])
    print(f"COVERAGE_OK {len(geprueft)} units, {n} claims; FULLY {a['FULLY_FORMALIZED']}, PARTIAL {a['PARTIALLY_FORMALIZED']}, "
          f"NONE {a['NOT_FORMALIZED']}, N/A {a['NOT_APPLICABLE']}; counter-checked {sum(bool(d['gegenpruefung']) for d in geprueft.values())}")


if __name__ == '__main__':
    sys.exit(main())
