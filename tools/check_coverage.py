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
              'UNKLAR', 'NOT_APPLICABLE'}
# Keine mathematische Aussage, die eines Beweises fähig ist: für diese Satzarten ist status_mathematik NOT_APPLICABLE zulässig.
NICHT_MATHEMATISCH = {'INTERPRETATION', 'NOTATION', 'QUESTION', 'PHYSICAL_ASSUMPTION'}
# Ein exakt formalisierter Satz kann im Manuskript bewiesen oder nur behauptet sein; widerlegt oder unklar kann er nicht sein.
EXAKT_ZULASSBAR = {'PROVEN_ANALYTIC', 'DEFINITION', 'OPEN', 'CONDITIONAL', 'NUMERICAL_ONLY'}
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


DEKLARATION = re.compile(r'^(?:(?:private|protected|noncomputable|unsafe|partial|scoped)\s+|@\[[^\]]*\]\s+)*'
                        r'(def|structure|abbrev|class|inductive|theorem|lemma|instance)\s+([^\s:({\[]+)')


def definitions_index(quittung):
    """Definitionen (def, structure, abbrev, class, inductive, instance) aus den strikt kompilierten Quellen mit Namensraum,
    Zeile und Hash. Sie stehen nicht im Typprotokoll, das nur Theoreme führt; ihre Elaboration belegt der strikte Lauf."""
    index = {}
    for m in quittung['module']:
        if not m['status'].startswith('STRENG') or not m.get('pfad') or not (ROOT / m['pfad']).is_file():
            continue
        roh = (ROOT / m['pfad']).read_bytes()
        if hashlib.sha256(roh).hexdigest() != m['source_sha256']:
            continue                      # Quelle weicht vom Stand des Replays ab: kein Beleg
        stapel, tiefe = [], 0
        for nr, zeile in enumerate(roh.decode('utf-8', 'replace').split('\n'), 1):
            # Kopf der Zeile ohne Kommentare: Blockkommentare (/- … -/, auch --/ und /-! und mehrere je Zeile) werden
            # über die Schachtelungstiefe entfernt, Zeilenkommentare (--) abgeschnitten. Ein in derselben Zeile
            # geschlossener Kommentar darf die Folgenden nicht verdecken (früher blieb das Kommentarflag gesetzt).
            s, code, i = zeile.strip(), [], 0
            while i < len(s):
                if tiefe:
                    if s.startswith('-/', i):
                        tiefe -= 1
                        i += 2
                    else:
                        i += 1
                elif s.startswith('/-', i):
                    tiefe += 1
                    i += 2
                elif s.startswith('--', i):
                    break
                else:
                    code.append(s[i])
                    i += 1
            kopf = ''.join(code).strip()
            if not kopf:
                continue
            ns = re.match(r'(?:public\s+)?namespace\s+([\w.｡]+)', kopf)
            if ns:
                stapel.append(('ns', ns.group(1)))
                continue
            sektion = re.match(r'(?:private\s+)?section\s+([\w.｡]+)', kopf)
            if sektion:
                stapel.append(('sektion', sektion.group(1)))
                continue
            ende = re.match(r'end(?:\s+([\w.｡]+))?$', kopf)
            if ende:
                if ende.group(1):
                    namen = [x[1] for x in stapel]
                    if ende.group(1) in namen:
                        while stapel and stapel.pop()[1] != ende.group(1):
                            pass
                elif stapel:
                    stapel.pop()
                continue
            d = DEKLARATION.match(kopf)
            if d and d.group(1) not in ('theorem', 'lemma'):
                voll = '.'.join([x[1] for x in stapel if x[0] == 'ns'] + [d.group(2)])
                index.setdefault(voll, {'modul_id': m['id'], 'gruppe': m['gruppe'], 'zeile': nr, 'art': d.group(1),
                                        'quelldatei': m['pfad'], 'quelle_sha256': m['source_sha256']})
    return index


def hilfssatz(name):
    """Automatisch erzeugter Hilfssatz: der letzte Namensbestandteil beginnt mit Unterstrich."""
    return name.rsplit('.', 1)[-1].startswith('_')


def belege_lean(zitat, index, gruppen, definitionen=None):
    """Eine Lean-Angabe des Auditors auflösen: (modul, name) oder vollständiger Name."""
    voll = zitat.get('name', '') if '.' in zitat.get('name', '') else f"{zitat.get('modul', '')}.{zitat.get('name', '')}"
    voll = voll.lstrip('.')
    treffer = index.get(voll)
    if treffer is None and definitionen and voll in definitionen:
        d = definitionen[voll]
        return voll, {**d, 'typ': f'{d["art"]} (Deklaration, kein Theorem; siehe Quelldatei Zeile {d["zeile"]})', 'axiome': [],
                      'fremde_axiome': [], 'modul_status': 'STRENG', 'kernel': 'LEAN_OK', 'nanoda': 'NICHT_ANWENDBAR'}
    if treffer is None:
        kandidaten = [k for k in index if k.endswith('.' + zitat.get('name', ''))]
        if definitionen:
            kandidaten += [k for k in definitionen if k.endswith('.' + zitat.get('name', ''))]
        need(len(kandidaten) == 1, f'Lean constant not unique or unknown: {zitat} ({len(kandidaten)} candidates)')
        return belege_lean({'name': kandidaten[0]}, index, gruppen, definitionen)
    return voll, treffer


def pruefe_einheit(einheit, einheiten, index, definitionen=None, pfad=None):
    """Eine Einheitendatei prüfen und mit Belegen anreichern. Liefert die geprüfte Fassung."""
    d = load(pfad or ABD / 'claims' / f'{einheit}.json')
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
    # Zeilen zählen Zeilenumbrüche (LF): dieselbe Nummer wie in Editoren, grep -n und wc -l und wie `zeilen` in EINHEITEN.json.
    # Seitentrenner von pdftotext (FF, Zeichen 12, am Kopf der ersten Zeile einer neuen Seite) zählen nicht als Zeilenumbruch; bis zum
    # 10.12.2026 las das Werkzeug mit str.splitlines() und zählte sie mit, sodass Fundstellen in PDF-Einheiten von der
    # Zählung in Editoren abwichen (D028: 284 gegen 279 Zeilen).
    zeilen = quelldatei.read_text(encoding='utf-8', errors='replace').split('\n') if quelle is not None else []
    if zeilen and zeilen[-1] == '':
        zeilen.pop()
    ids, zitate, gesehen = [], [], set()
    for c in d['claims']:
        pf(re.fullmatch(rf'{re.escape(einheit)}-C\d{{3}}', c.get('id', '')) is not None, f'bad claim id: {c.get("id")}')
        pf(c.get('id') not in gesehen, f'duplicate claim id: {c.get("id")}')
        gesehen.add(c.get('id'))
        pf(c.get('art') in ARTEN, f'{c.get("id")}: art')
        pf(c.get('status_mathematik') in MATHEMATIK, f'{c.get("id")}: status_mathematik')
        pf(c.get('abdeckung') in ABDECKUNG, f'{c.get("id")}: abdeckung')
        pf(c.get('status_physik') in PHYSIK, f'{c.get("id")}: status_physik')
        pf(isinstance(c.get('lean'), list), f'{c.get("id")}: lean muss eine Liste sein (leer ohne Bezug)')
        pf(bool(c.get('aussage', '').strip()), f'{c.get("id")}: aussage fehlt')
        pf(bool(c.get('zitat', '').strip()), f'{c.get("id")}: zitat fehlt')
        if c.get('status_mathematik') in {'PROVEN_ANALYTIC', 'REFUTED', 'CONDITIONAL', 'OPEN'}:
            pf(bool(c.get('beleg_mathematik', '').strip()), f'{c.get("id")}: beleg_mathematik fehlt')
        # Eine von PROVEN_ANALYTIC herabgestufte Aussage darf im Beleg nicht weiter als im Manuskript geführt stehen
        # (Leitfaden: bei CONDITIONAL die Bedingung, bei OPEN der Grund). Ohne berichtigten Beleg widerspricht der Eintrag sich selbst.
        aenderungen = [a for a in c.get('aenderungen') or [] if isinstance(a, dict)]
        if any(a.get('feld') == 'status_mathematik' and a.get('bisher') == 'PROVEN_ANALYTIC' and a.get('jetzt') != 'PROVEN_ANALYTIC'
               for a in aenderungen):
            pf(any(a.get('feld') == 'beleg_mathematik' for a in aenderungen),
               f'{c.get("id")}: beleg_mathematik nach der Herabstufung nicht berichtigt')
        if c['abdeckung'] in {'PARTIALLY_FORMALIZED', 'NOT_FORMALIZED'}:
            pf(bool(c.get('luecke', '').strip()), f'{c.get("id")}: luecke fehlt')
        if c.get('status_physik') not in {'NOT_APPLICABLE', 'UNTESTED'}:
            pf(bool(c.get('beleg_physik', '').strip()), f'{c.get("id")}: beleg_physik fehlt')
        stelle = c.get('fundstelle', {})
        pf(isinstance(stelle, dict) and isinstance(stelle.get('zeile_von'), int) and isinstance(stelle.get('zeile_bis'), int)
           and 1 <= stelle['zeile_von'] <= stelle['zeile_bis'], f'{c.get("id")}: fundstelle')
        # Freiwillige Felder der Coverage-Zeile: Seite im Dokument, Gleichung, Voraussetzungen
        pf(c.get('seite') is None or isinstance(c.get('seite'), int) and not isinstance(c.get('seite'), bool)
           and c['seite'] >= 1, f'{c.get("id")}: seite')
        pf(c.get('gleichung') is None or isinstance(c.get('gleichung'), str) and c['gleichung'].strip(),
           f'{c.get("id")}: gleichung')
        pf(c.get('voraussetzungen') is None or isinstance(c.get('voraussetzungen'), list)
           and all(isinstance(x, str) and x.strip() for x in c['voraussetzungen']), f'{c.get("id")}: voraussetzungen')
        # Zitat Wort für Wort gegen die Textgrundlage
        c['zitat_geprueft'] = None
        if quelle is not None:
            n = norm(c.get('zitat', ''))
            pf(len(n) >= 20, f'{c.get("id")}: zitat zu kurz')
            pf(len(c['zitat']) <= 600, f'{c.get("id")}: zitat länger als 600 Zeichen (CLAIM_SCHEMA.json)')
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
                voll, t = belege_lean(z, index, None, definitionen)
            except SystemExit as e:
                fehler.append(f'{c.get("id")}: {e}')
                continue
            angebote.append({'name': voll, 'beziehung': z['beziehung'], 'erklaerung': z['erklaerung'], **t})
        c['lean_beleg'] = angebote
        exakt = [a for a in angebote if a['beziehung'] == 'EXACT' and a['kernel'] == 'LEAN_OK']
        if c.get('art') == 'DEFINITION':
            pf(c['abdeckung'] != 'NOT_APPLICABLE', f'{c.get("id")}: eine Definition ist formalisierbar; NOT_APPLICABLE ist nicht zulässig')
            pf(c.get('status_mathematik') == 'DEFINITION', f'{c.get("id")}: art DEFINITION verlangt status_mathematik DEFINITION')
        # Die Achsen sind getrennt: Der mathematische Status sagt, ob das Manuskript beweist; die Abdeckung, ob Lean beweist.
        # Ein im Manuskript nur behaupteter Satz (OPEN), der in Lean exakt bewiesen ist, ist FULLY_FORMALIZED: Lean schließt
        # dann eine Lücke des Manuskripts. Widerlegt oder unklar kann ein exakt bewiesener Satz nicht sein.
        pf(c.get('status_mathematik') != 'NOT_APPLICABLE' or c.get('art') in NICHT_MATHEMATISCH,
           f'{c.get("id")}: status_mathematik NOT_APPLICABLE nur bei {sorted(NICHT_MATHEMATISCH)}')
        if exakt:
            pf(c['abdeckung'] == 'FULLY_FORMALIZED', f'{c.get("id")}: ein exakter, kernelgeprüfter Lean-Satz verlangt FULLY_FORMALIZED')
        if c['abdeckung'] == 'FULLY_FORMALIZED':
            pf(exakt, f'{c.get("id")}: FULLY_FORMALIZED ohne äquivalenten, kernelgeprüften Lean-Satz')
            pf(c.get('status_mathematik') in EXAKT_ZULASSBAR, f'{c.get("id")}: FULLY_FORMALIZED bei {c.get("status_mathematik")}')
            pf(c.get('status_mathematik') != 'DEFINITION' or c.get('art') == 'DEFINITION', f'{c.get("id")}: status_mathematik DEFINITION nur bei art DEFINITION')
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
    # Automatisch erzeugte Hilfssätze (`. _simp_1_1`, `._proof_2`, `.eq_1` …) sind Beweisbestandteile ohne Manuskriptgegenstand;
    # sie werden gesondert gezählt und nicht als „ohne Aussage“ geführt.
    ohne = sorted(k for k, t in index.items() if t['gruppe'] in gruppen and k not in zitiert and not hilfssatz(k))
    d['lean_ohne_claim'] = ohne
    d['lean_hilfslemmata'] = sum(hilfssatz(k) for k, t in index.items() if t['gruppe'] in gruppen)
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
            pf(bool(u.get('kommentar', '').strip()) or u.get('entscheidung') == 'BESTAETIGT', f'gegenpruefung {c["id"]}: kommentar')
            if u.get('entscheidung') == 'KORRIGIERT':
                pf(bool(u.get('korrektur')) and all(k.get('feld') and k.get('berichtigt') and k.get('quelle') for k in u['korrektur']),
                   f'gegenpruefung {c["id"]}: korrektur braucht feld, berichtigt und quelle')
        d['gegenpruefung'] = {'gesamteurteil': g.get('gesamteurteil'), 'saetze_uebersehen': g.get('saetze_uebersehen', []),
                              'korrekturen': {k: v['korrektur'] for k, v in urteil.items() if v.get('entscheidung') == 'KORRIGIERT'},
                              'offene_punkte': g.get('offene_punkte', []),
                              'urteile': {k: v.get('entscheidung') for k, v in urteil.items()}}
    need(not fehler, f'{einheit}: ' + '; '.join(fehler[:25]))
    for c in d['claims']:
        c['stand'] = ('GEPRUEFT' if d['gegenpruefung'] and d['gegenpruefung']['urteile'].get(c['id']) == 'BESTAETIGT'
                      else 'KORRIGIERT' if d['gegenpruefung'] else 'AUDITIERT')
    return d


def zeile(s):
    # Datentexte sind kein Markdown: „[…](…)“ in einer Formel (Auswertung „](b)“) würde als Link gelesen und vom Linkprüfer beanstandet.
    return norm(str(s)).replace('](', '] (')


def berichte(geprueft, quittung, einheiten):
    """Die verbindlichen Berichte aus den geprüften Fassungen (deterministisch): {Pfad unter forschung/abdeckung: Inhalt}."""
    out = {f'geprueft/{e}.json': text(d) for e, d in sorted(geprueft.items())}
    alle = [(e, c) for e, d in sorted(geprueft.items()) for c in d['claims']]
    zahlen = Counter((c['status_mathematik'], c['abdeckung']) for _, c in alle)
    gesamt = Counter(c['abdeckung'] for _, c in alle)
    definitionen = Counter(c['abdeckung'] for _, c in alle if c['art'] == 'DEFINITION')
    bewiesen = [c for _, c in alle if c['status_mathematik'] == 'PROVEN_ANALYTIC' and c['art'] in SAETZE]
    b = Counter(c['abdeckung'] for c in bewiesen)
    ohne = {e: d['lean_ohne_claim'] for e, d in sorted(geprueft.items())}
    hilfs = sum(d['lean_hilfslemmata'] for d in geprueft.values())
    # Vollständig formalisiert, aber im Manuskript nicht bewiesen: Lean schließt hier eine Lücke des Manuskripts.
    nur_lean = [c for _, c in alle if c['abdeckung'] == 'FULLY_FORMALIZED'
                and c['status_mathematik'] not in {'PROVEN_ANALYTIC', 'DEFINITION'}]

    def titel(e):
        return geprueft[e].get('titel') or ''

    def gegenpruefungsstand(e):
        """Zusammenfassung der Gegenprüfung einer Einheit: Urteil, Zahl der Berichtigungen (und ob sie eingetragen sind),
        Widersprüche und übersehene Aussagen. Das Gesamturteil der Gegenprüfung bleibt erhalten; „eingetragen“ heißt, die
        Koordination hat jede Berichtigung mit Herkunft in die Auditdatei übernommen."""
        gp = geprueft[e]['gegenpruefung']
        if not gp:
            return 'steht aus', {'korrekturen': 0, 'widersprueche': 0, 'uebersehen': 0, 'eingetragen': False}
        ur = gp['urteile']
        korr = [c for c in geprueft[e]['claims'] if ur.get(c['id']) == 'KORRIGIERT']
        wid = sum(v == 'WIDERSPRUCHEN' for v in ur.values())
        ueber = len(gp['saetze_uebersehen'])
        eingetragen = all(any(str(a.get('herkunft', '')).removeprefix('forschung/abdeckung/').startswith('gegenpruefung/') for a in c.get('aenderungen', [])) for c in korr)
        text = gp['gesamteurteil'] if not (korr or wid or ueber) else (
            f"{gp['gesamteurteil']}: {len(korr)} berichtigt" + (' (eingetragen)' if eingetragen else ' (noch nicht eingetragen)')
            + (f', {wid} widersprochen' if wid else '') + (f', {ueber} übersehen' if ueber else ''))
        return text, {'korrekturen': len(korr), 'widersprueche': wid, 'uebersehen': ueber, 'eingetragen': eingetragen}

    def deckung(e, c, d):
        """Die Coverage-Zeile nach der Feldliste des Auftrags (Abschnitt 10 des Masterprompts), abgeleitet aus der geprüften
        Aussage und der Einheitentabelle. lean_module, lean_name und elaborated_type nennen den stärksten zugeordneten Satz
        (EXACT vor STRONGER); die übrigen Zuordnungen stehen in `lean`."""
        ei = einheiten.get(e, {})
        stark = [x for x in c['lean_beleg'] if x['beziehung'] in {'EXACT', 'STRONGER'}]
        erst = stark[0] if stark else None
        gp = d['gegenpruefung'] or {}
        typen = f'forschung/{quittung["belegverzeichnis"]}/typen/'
        return {
            'claim_id': c['id'], 'source_id': e, 'source_sha256': d['quelle']['sha256'],
            'archive_chain': [p for p in dict.fromkeys([ei.get('dokument', {}).get('pfad'), d['quelle']['text']]) if p]
            + ([ei['text']['herkunft']] if ei.get('text', {}).get('herkunft') else []),
            'version': d.get('titel'), 'page': c.get('seite'), 'section': c['fundstelle'].get('marke'),
            'equation': c.get('gleichung'), 'original_statement': c['zitat'], 'assumptions': c.get('voraussetzungen'),
            'domains': [x for x in [ei.get('track')] + list(ei.get('lean_gruppen', [])) if x],
            'claim_kind': c['art'], 'dependencies': c.get('haengt_ab', []),
            'lean_module': erst['modul_id'] if erst else None, 'lean_name': erst['name'] if erst else None,
            'elaborated_type': erst['typ'] if erst else None,
            'semantic_equivalence_evidence': [x['erklaerung'] for x in stark],
            'differences': [x['erklaerung'] for x in c['lean_beleg'] if x not in stark]
            + ([c['luecke']] if c.get('luecke') else []),
            'proof_status': c['status_mathematik'], 'lean_status': c['verifikation'], 'nanoda_status': c['nanoda'],
            'physical_status': c['status_physik'],
            'reviewer': {'auditor': d['auditor'].get('arbeitszeit'), 'gegenpruefung': gp.get('gesamteurteil')},
            'evidence_paths': [f'forschung/abdeckung/claims/{e}.json', f'forschung/abdeckung/geprueft/{e}.json']
            + ([f'forschung/abdeckung/gegenpruefung/{e}.json'] if gp else [])
            + [typen + x['modul_id'].replace('/', '__').replace('.', '_') + '.json' for x in c['lean_beleg']
               if (x.get('modul_status') or '').startswith('STRENG')]
            + [x['quelldatei'] for x in c['lean_beleg'] if x.get('quelldatei')],
            'blockers': c.get('luecke') or None if c['abdeckung'] in {'PARTIALLY_FORMALIZED', 'NOT_FORMALIZED'} else None,
        }

    t = ['# Abdeckung der Manuskriptaussagen durch formale Beweise', '',
         f'Erzeugt von `tools/check_coverage.py`; Replay-Beleg `{quittung["belegverzeichnis"]}` '
         f'({quittung["zahlen"]["theoreme"]} Theoreme in {quittung["zahlen"]["module"]} Modulen).', '',
         'Jede Aussage (Claim) eines Manuskripts hat eine feste Nummer, ein wörtliches Zitat mit Fundstelle, einen '
         'mathematischen Status, einen Abdeckungsgrad und – soweit Lean-Sätze genannt sind – den aus dem Replay-Beleg '
         'belegten Verifikationsstatus. Die Verifikation ist nie die Behauptung eines Auditors: Jede genannte '
         'Lean-Konstante muss im elaborierten Typprotokoll des strikten Replays stehen. Automatisch erzeugte Hilfssätze '
         f'({hilfs} in den geprüften Einheiten) sind Beweisbestandteile ohne Manuskriptgegenstand und werden nicht gezählt.', '',
         'Abdeckungsgrade: FULLY_FORMALIZED (ein kernelgeprüfter Lean-Satz von gleicher Stärke und gleichem Inhalt), '
         'PARTIALLY_FORMALIZED (nur Teil, Spezialfall, schwächere Folgerung, Voraussetzung, Definition oder Notation), '
         'NOT_FORMALIZED (kein Bezug), NOT_APPLICABLE (keine mathematische Aussage, die eines Beweises fähig ist).', '',
         '## Gesamtzahl', '', f'{len(alle)} Aussagen in {len(geprueft)} geprüften Einheiten.', '',
         f'**Davon analytisch bewiesene Sätze (Satzart mit Beweis im Manuskript): {len(bewiesen)}. Hiervon vollständig '
         f'formalisiert: {b["FULLY_FORMALIZED"]}; teilweise: {b["PARTIALLY_FORMALIZED"]}; nicht: {b["NOT_FORMALIZED"]}.**',
         f'Alle Aussagen: vollständig {gesamt["FULLY_FORMALIZED"]}, teilweise {gesamt["PARTIALLY_FORMALIZED"]}, '
         f'nicht {gesamt["NOT_FORMALIZED"]}, nicht anwendbar {gesamt["NOT_APPLICABLE"]}. Darunter {sum(definitionen.values())} '
         f'Definitionen: vollständig {definitionen["FULLY_FORMALIZED"]}, teilweise {definitionen["PARTIALLY_FORMALIZED"]}, '
         f'nicht {definitionen["NOT_FORMALIZED"]}.', '',
         f'**Nur in Lean bewiesen, im Manuskript ohne Beweis (behauptet oder bedingt): {len(nur_lean)} Aussagen.** Hier '
         'schließt die formale Beweisführung eine Lücke des Manuskripts; das Manuskript selbst erbringt den Beweis nicht.', '',
         '| Mathematischer Status | Abdeckung | Anzahl |', '|---|---|---:|']
    t += [f'| {m} | {ab} | {n} |' for (m, ab), n in sorted(zahlen.items())]
    t += ['', '## Einheiten', '',
          '| Einheit | Titel | Aussagen | Satzart | FULLY | PARTIELL | NICHT | N/A | Gegenprüfung |', '|---|---|---:|---:|---:|---:|---:|---:|---|']
    for e in sorted(geprueft):
        cs = geprueft[e]['claims']
        a = Counter(c['abdeckung'] for c in cs)
        g = gegenpruefungsstand(e)
        t.append(f'| {e} | {titel(e)} | {len(cs)} | {sum(c["art"] in SAETZE for c in cs)} | {a["FULLY_FORMALIZED"]} | '
                 f'{a["PARTIALLY_FORMALIZED"]} | {a["NOT_FORMALIZED"]} | {a["NOT_APPLICABLE"]} | '
                 f'{g[0]} |')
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
                   'definitionen': dict(definitionen), 'formal_ohne_manuskriptbeweis': len(nur_lean),
                   'mathematik': dict(Counter(c['status_mathematik'] for _, c in alle))},
        'einheiten': [{'einheit': e, 'titel': titel(e), 'aussagen': len(d['claims']),
                       'abdeckung': dict(Counter(c['abdeckung'] for c in d['claims'])),
                       'mathematik': dict(Counter(c['status_mathematik'] for c in d['claims'])),
                       'gegenpruefung': gegenpruefungsstand(e)[0], 'gegenpruefung_details': gegenpruefungsstand(e)[1],
                       'text_geprueft': d['text_geprueft'], 'lean_ohne_claim': len(d['lean_ohne_claim'])}
                      for e, d in sorted(geprueft.items())],
        'aussagen': [{**deckung(e, c, geprueft[e]), 'einheit': e,
                      **{k: c.get(k) for k in ('art', 'status_mathematik', 'abdeckung', 'verifikation', 'nanoda', 'status_physik',
                                               'stand', 'fundstelle', 'aussage', 'beleg_mathematik', 'luecke')},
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
    p.add_argument('einheiten', nargs='*', help='nur diese Einheiten (Voreinstellung: alle mit Einheitendatei); '
                    'claims/<EINHEIT>.json.wip: eine Datei in Arbeit wird nur geprüft')
    args = p.parse_args()
    einheiten = load(ABD / 'EINHEITEN.json')
    index, quittung = lean_index()
    # Eine Datei in Arbeit ist noch keine Auditdatei: Sie zählt nicht für die Berichte, sondern wird nur geprüft.
    if len(args.einheiten) == 1 and args.einheiten[0].endswith('.json.wip'):
        name = args.einheiten[0][:-len('.json.wip')]
        arbeit = ABD / 'claims' / args.einheiten[0]
        need(arbeit.is_file(), f'no work file: {args.einheiten[0]}')
        d = pruefe_einheit(name, einheiten, index, definitions_index(quittung), arbeit)
        a = Counter(c['abdeckung'] for c in d['claims'])
        print(f"COVERAGE_OK {name} (Datei in Arbeit, nichts geschrieben), {len(d['claims'])} claims; FULLY {a['FULLY_FORMALIZED']}, "
              f"PARTIAL {a['PARTIALLY_FORMALIZED']}, NONE {a['NOT_FORMALIZED']}, N/A {a['NOT_APPLICABLE']}")
        return 0
    vorh = sorted(f.stem for f in (ABD / 'claims').glob('*.json'))
    gewaehlt = args.einheiten or vorh
    need(set(gewaehlt) <= set(vorh), f'no claims file for: {sorted(set(gewaehlt) - set(vorh))}')
    gefordert = {e for e, v in einheiten.items() if v.get('audit') == 'gefordert'}
    need(set(vorh) <= set(einheiten), f'claims file without unit: {sorted(set(vorh) - set(einheiten))}')
    if args.check and args.vollstaendig:
        need(set(vorh) == gefordert, f'audited units {sorted(set(vorh) ^ gefordert)} differ from required units')
    definitionen = definitions_index(quittung)
    geprueft = {e: pruefe_einheit(e, einheiten, index, definitionen) for e in gewaehlt}
    # Fehlt die Textgrundlage auf diesem Rechner (frischer Klon, CI), kann dieser Lauf die Zitate nicht nachprüfen. Ob sie
    # bei der Entstehung geprüft wurden, steht in der gespeicherten Fassung; sie wird übernommen und im Schluss genannt, nicht
    # als eigene Prüfung ausgegeben. Eine gespeicherte Fassung, die den Text nie hatte, wird abgelehnt.
    ohne_text = sorted(e for e, d in geprueft.items() if not d['text_geprueft'])
    if args.check and ohne_text:
        for e in ohne_text:
            f = ABD / 'geprueft' / f'{e}.json'
            need(f.is_file(), f'missing report: geprueft/{e}.json')
            gespeichert = load(f)
            need(gespeichert.get('text_geprueft') is True, f'text basis missing for {e} and stored copy was not checked against it')
            zitate = {c['id']: c.get('zitat_geprueft') for c in gespeichert['claims']}
            need(all(zitate.get(c['id']) is True for c in geprueft[e]['claims']), f'text basis missing for {e} and stored copy has unchecked quotes')
            geprueft[e]['text_geprueft'] = True
            for c in geprueft[e]['claims']:
                c['zitat_geprueft'] = True
    ber = berichte(geprueft, quittung, einheiten)
    if not args.check and not args.einheiten:      # das Ganze: geprüfte Fassungen und Berichte
        (ABD / 'geprueft').mkdir(exist_ok=True)
        for name, inhalt in ber.items():
            (ABD / name).write_text(inhalt, encoding='utf-8')
    elif not args.check:                            # Teillauf: nur die geprüften Fassungen; Berichte bleiben dem Ganzen vorbehalten
        (ABD / 'geprueft').mkdir(exist_ok=True)
        for name, inhalt in ber.items():
            if name.startswith('geprueft/'):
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
    if ohne_text:
        print(f"TEXT BASIS MISSING FOR {len(ohne_text)} UNITS ({sum(len(geprueft[e]['claims']) for e in ohne_text)} claims): "
              "quotes not re-checked on this machine")


if __name__ == '__main__':
    sys.exit(main())
