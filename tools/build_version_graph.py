#!/usr/bin/env python3
"""Versionsgraph und Herkunft der eigenen Forschungsquellen (INV-04).

    python3 -IB tools/build_version_graph.py [--check]

Die gepflegte Eingabe forschung/abdeckung/VERSIONSGRAPH_EINGABE.json wird geprüft und daraus
deterministisch der Graph forschung/abdeckung/SOURCE_VERSION_GRAPH.json und die Darstellung
forschung/abdeckung/VERSION_HISTORY_AND_PROVENANCE.md erzeugt. Geprüft wird:
  - jeder Knoten hat eine eindeutige Kennung; jeder Knoten mit D-Nummer stimmt mit
    forschung/abdeckung/EINHEITEN.json überein (Pfad und SHA-256 des Dokuments);
  - jeder Lean-Knoten (Präfix LEAN:) stimmt mit einer Gruppe in forschung/module.json überein
    (Titel, Modulzahl, Korrekturzahl);
  - jede Kante verbindet bekannte Knoten, hat eine feste Kantenart und einen nichtleeren Beleg;
    Selbstschleifen und Doppelkanten sind Fehler;
  - Kantenart und Knotenart passen zusammen (Originalarbeit, Bericht, Lean-Gruppe, Manuskript);
  - der Graph aus vorgaenger_fassung-, vorlage_von- und kopie_von-Kanten ist azyklisch; Zyklen
    werden als Fehler gemeldet, nicht versteckt;
  - der Hash jeder Einheit kommt in der Inventur vor (COMPLETE_SOURCE_INVENTORY.json), und wo die
    Textgrundlage vorhanden ist, hat sie den in EINHEITEN.json festgehaltenen SHA-256.
--check schreibt nichts: Graph und Geschichte müssen dann bereits so vorliegen, wie sie aus der
gültigen Eingabe entstehen.
"""
import argparse
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
EINGABE = ROOT / 'forschung/abdeckung/VERSIONSGRAPH_EINGABE.json'
GRAPH = ROOT / 'forschung/abdeckung/SOURCE_VERSION_GRAPH.json'
GESCHICHTE = ROOT / 'forschung/abdeckung/VERSION_HISTORY_AND_PROVENANCE.md'
EINHEITEN = ROOT / 'forschung/abdeckung/EINHEITEN.json'
MODULE = ROOT / 'forschung/module.json'
INVENTAR = ROOT / 'forschung/abdeckung/COMPLETE_SOURCE_INVENTORY.json'
STAND = '2026-12-10'
ARTEN = ('vorgaenger_fassung', 'fassung_in_gesamtmanuskript', 'formalisiert_durch',
         'vorlage_von', 'kopie_von', 'originalarbeit_zu', 'bericht_ueber')
ZYKLUS_ARTEN = ('vorgaenger_fassung', 'vorlage_von', 'kopie_von')
KNOTEN_ARTEN = ('manuskript_pdf', 'manuskript_tex', 'forschungsbericht_pdf', 'originalarbeit_pdf',
                'abbildung_pdf', 'sonstiges_pdf', 'lean_gruppe')
LEAN_PRÄFIX = 'LEAN:'


def need(ok, grund):
    if not ok:
        raise SystemExit('VERSIONGRAPH_FAIL ' + grund)


def sha(pfad):
    return hashlib.sha256(Path(pfad).read_bytes()).hexdigest()


def text(d):
    return json.dumps(d, ensure_ascii=False, indent=1) + '\n'


def laden():
    d = json.loads(EINGABE.read_text(encoding='utf-8'))
    e = json.loads(EINHEITEN.read_text(encoding='utf-8'))
    m = json.loads(MODULE.read_text(encoding='utf-8'))
    return d, e, m


def knoten_index(knoten):
    need(len({k['id'] for k in knoten}) == len(knoten), 'duplicate node id')
    fehlen = [k['id'] for k in knoten if k.get('art') not in KNOTEN_ARTEN]
    need(not fehlen, 'node with unknown art: ' + str(fehlen[:3]))
    return {k['id']: k for k in knoten}


def prüfe_d_knoten(knoten, einheiten, inventar_hashs):
    for k in knoten:
        if not k['id'].startswith(LEAN_PRÄFIX):
            need(k['id'] in einheiten, 'node not in EINHEITEN.json: ' + k['id'])
            e = einheiten[k['id']]
            need(k.get('datei', {}).get('pfad') == e['dokument']['pfad']
                 and k.get('datei', {}).get('sha256') == e['dokument']['sha256'],
                 'node differs from EINHEITEN.json (path/hash): ' + k['id'])
            need(e['dokument']['sha256'] in inventar_hashs,
                 'unit hash not in the source inventory: ' + k['id'])
            t = e.get('text', {})
            if t.get('pfad') and Path(t['pfad']).is_file():
                need(sha(t['pfad']) == t.get('sha256'), 'text foundation hash differs: ' + k['id'])


def prüfe_lean_knoten(knoten, module):
    gruppen = {g['id']: g for g in module['gruppen']}
    for k in knoten:
        if k['id'].startswith(LEAN_PRÄFIX):
            gid = k['id'][len(LEAN_PRÄFIX):]
            need(gid in gruppen, 'lean node has no such group in module.json: ' + gid)
            g = gruppen[gid]
            need(k.get('titel') == g['titel'], 'lean node title differs from module.json: ' + gid)
            need(k.get('module_anzahl') == len(g.get('module', [])), 'module count differs: ' + gid)
            need(k.get('korrekturen_anzahl') == len(g.get('korrekturen', [])),
                 'correction count differs: ' + gid)


def prüfe_kanten(kanten, index):
    gesehen = set()
    for a in kanten:
        for ende in ('von', 'nach'):
            need(a.get(ende) in index, f'edge {a.get("von")}->{a.get("nach")}: unknown node ' + str(a.get(ende)))
        art = a.get('art')
        need(art in ARTEN, 'edge with unknown art: ' + str(art))
        beleg = a.get('beleg')
        need(isinstance(beleg, str) and beleg.strip(), 'edge without Beleg: '
             + f'{a.get("von")}->{a.get("nach")} ({art})')
        need(a['von'] != a['nach'], 'self loop: ' + a['von'])
        schlüssel = (a['von'], a['nach'], art)
        need(schlüssel not in gesehen, 'duplicate edge: ' + str(schlüssel))
        gesehen.add(schlüssel)
        va, na = index[a['von']]['art'], index[a['nach']]['art']
        if art == 'originalarbeit_zu':
            need(va == 'originalarbeit_pdf', 'originalarbeit_zu must start at an original paper: ' + a['von'])
        elif art == 'bericht_ueber':
            need(va == 'forschungsbericht_pdf', 'bericht_ueber must start at a report: ' + a['von'])
        elif art == 'formalisiert_durch':
            need(va == 'lean_gruppe' or na == 'lean_gruppe',
                 'formalisiert_durch must touch a lean group: ' + a['von'] + '->' + a['nach'])
        elif art == 'fassung_in_gesamtmanuskript':
            need(na.startswith('manuskript_'), 'fassung_in_gesamtmanuskript must end at a manuscript: ' + a['nach'])
        else:                                   # vorgaenger_fassung, vorlage_von, kopie_von
            need(not va.startswith('lean_gruppe') and not na.startswith('lean_gruppe'),
                 f'{art} connects documents, not lean groups: ' + a['von'] + '->' + a['nach'])


def zyklen_suchen(kanten):
    """Zyklen im gerichteten Teilgraphen der ZYKLUS_ARTEN; jeder gefundene Zyklus ist ein Fehler."""
    nachfolger = {}
    for a in kanten:
        if a['art'] in ZYKLUS_ARTEN:
            nachfolger.setdefault(a['von'], []).append(a['nach'])
    zustand, pfad, fund = {}, [], []

    def besuchen(k):
        if zustand.get(k) == 2:
            return
        if zustand.get(k) == 1:
            i = pfad.index(k)
            fund.append(pfad[i:] + [k])
            return
        zustand[k] = 1
        pfad.append(k)
        for n in sorted(nachfolger.get(k, [])):
            besuchen(n)
        pfad.pop()
        zustand[k] = 2

    for k in sorted(nachfolger):
        besuchen(k)
    return fund


def bauen(d, einheiten, module):
    index = knoten_index(d['knoten'])
    prüfe_d_knoten([k for k in d['knoten'] if not k['id'].startswith(LEAN_PRÄFIX)],
                   einheiten, inventar_hashs())
    prüfe_lean_knoten(d['knoten'], module)
    prüfe_kanten(d['kanten'], index)
    fund = zyklen_suchen(d['kanten'])
    if fund:
        # Eigene Meldung statt need(): need() wertet beide Argumente vor dem Aufruf aus,
        # so dass fund[0] auch bei leerer Fundliste (kein Zyklus) indiziert würde.
        raise SystemExit('VERSIONGRAPH_FAIL cycle among vorgaenger/vorlage/kopie edges: '
                         + ' -> '.join(fund[0]))
    knoten = sorted(({**k, 'id': k['id']} for k in d['knoten']), key=lambda k: k['id'])
    kanten = sorted(d['kanten'], key=lambda a: (a['von'], a['nach'], a['art']))
    graph = {
        'schema_version': 1,
        'stand': STAND,
        'zweck': 'Versionsgraph der eigenen Forschungsquellen (INV-04): 80 Einheiten des D-Korpus '
                 'und die Lean-Gruppen des Replays mit belegten Kanten; jede Kante trägt ihren Beleg.',
        'eingabe': {'pfad': EINGABE.relative_to(ROOT).as_posix(), 'stand': d.get('stand')},
        'kantenarten': ARTEN,
        'zyklusfreie_arten': ZYKLUS_ARTEN,
        'zahlen': {
            'knoten': len(knoten),
            'knoten_je_art': {a: sum(1 for k in knoten if k['art'] == a) for a in KNOTEN_ARTEN},
            'kanten': len(kanten),
            'kanten_je_art': {a: sum(1 for x in kanten if x['art'] == a) for a in ARTEN},
            'ungeklaert': len(d.get('ungeklaert', [])),
        },
        'knoten': knoten,
        'kanten': kanten,
        'ungeklaert': sorted(d.get('ungeklaert', []), key=lambda u: u.get('was', '')),
    }
    return graph, render(graph)


def inventar_hashs():
    sys.path.insert(0, str(ROOT / 'tools'))
    from build_source_inventory import load
    d = load(INVENTAR)
    return {z[1] for z in d['dateien'] if z[1]}


def tabelle(kopf, zeilen):
    aus = ['| ' + ' | '.join(kopf) + ' |', '|' + '|'.join('---' for _ in kopf) + '|']
    aus += ['| ' + ' | '.join(z) + ' |' for z in zeilen]
    return aus


def render(g):
    z = g['zahlen']
    t = ['# Versionsgraph und Herkunft der Forschungsquellen', '',
         f'Stand {g["stand"]}. Erzeugt von `tools/build_version_graph.py` aus der gepflegten Eingabe '
         f'[{Path(g["eingabe"]["pfad"]).name}]({Path(g["eingabe"]["pfad"]).name}); die Maschinenfassung ist '
         '[SOURCE_VERSION_GRAPH.json](SOURCE_VERSION_GRAPH.json). Der Graph umfasst alle 80 Einheiten '
         '(D001–D080) aus EINHEITEN.json und die Lean-Gruppen aus forschung/module.json. Jede Kante trägt '
         'einen Beleg (Datei und Zeile, wörtliches Zitat oder Inventarfundort); was sich nicht belegen '
         'lässt, steht unten unter „Ungeklärte Punkte" – nicht als Kante.', '',
         'Autoren- und Urheberangaben sind unverändert übernommen; die Weisung vom 10.12.2026 steht in '
         '[AUTHORS.md](../../AUTHORS.md). Datumsangaben sind getrennt geführt: `datum` nennt die Angabe im '
         'Dokument selbst (mit Quelle), die Dateidaten stehen in der Inventur.', '',
         f'**{z["knoten"]} Knoten, {z["kanten"]} Kanten, {z["ungeklaert"]} ungeklärte Punkte.**', '',
         '## Kantenarten', '', '| Art | Kanten | Bedeutung |', '|---|---:|---|']
    bedeutung = {
        'vorgaenger_fassung': 'ältere Fassung desselben Textes',
        'fassung_in_gesamtmanuskript': 'eine Fassung ist Teil eines Gesamtmanuskripts',
        'formalisiert_durch': 'Manuskript ↔ Lean-Modul oder -Gruppe',
        'vorlage_von': 'Datei ist bytegleiche oder korrigierte Vorlage einer anderen',
        'kopie_von': 'bytegleiches Exemplar',
        'originalarbeit_zu': 'Originalarbeit, zu der eine Fassung oder ein Lean-Modul gehört',
        'bericht_ueber': 'Forschungsbericht zu einer Fassung',
    }
    for a in g['kantenarten']:
        t.append(f'| `{a}` | {z["kanten_je_art"][a]} | {bedeutung[a]} |')
    t += ['', '## Knoten', '', '| Art | Knoten |', '|---|---:|']
    t += [f'| {a} | {z["knoten_je_art"][a]} |' for a in KNOTEN_ARTEN]

    ketten = [
        ('Core- und Nachtragskette (9. Dezember 2026)',
         'Core 0.1 (Module, kein Manuskript im Korpus) → **Core 0.2** (D019, D075) → **V14 / Core 0.3** '
         '(D022, Kapitel-TeX D078) → **V15 / Core 0.4** (D027, D076 mit V14-/V15-Kapitel D077/D078) → '
         '**V16 / Core 0.5** (D025, D026, Vorgängerkopie D018) → **V17 / Core 0.6** (D016, D017) → '
         '**V18 / Core 0.7** (D069, D070, D001) → **V19 / Core 0.8** (D059, D015, Kopie D039) → '
         '**V20 / Core 0.9** (D074, D030, Kopie D010) → **V21 / Core 0.10** (D008, D009, D029) → '
         '**V22 / Core 0.11** (D058, D060, Kopie D050) → **V23 / Core 0.12** (D079, D023, D080) → '
         '**V24 / Core 0.13** (D061, D063, D062, D051). Jede Stufe erklärt im Text, welche Vorgänger '
         '„unverändert" bleiben oder archiviert sind; der Beleg steht an der Kante.'),
        ('Gesamtmanuskripte (V1–V10, V1–V11, V1–V12, V1–V24)',
         'Das **Gesamtmanuskript V1–V10** (TeX D006, PDF D020) vereinigt das Forschungsmanuskript vom '
         '8.12.2026 (D007, D011). Die Datei **V1–V11** (D003) enthält die V1–V10-Fassung wörtlich und hängt '
         'den V11-Forschungsnachtrag (D014, D032) an. Die **Gesamtfassung V12** (D005, D012) ergänzt den '
         'Teil „Vier-Nachbarn-Traversal und gekoppelte Dynamik V11–V12". Die **TOA-Gesamtfassung V1–V24** '
         '(D071) führt die Synthese (D034, D024, D057) und die vorhandenen Forschungs-PDFs zusammen; '
         'V11-Nachtrag und frühere Gesamtmanuskripte bleiben als Provenienz erhalten. **V13** ist nicht '
         'als eigenständige Quelle vorhanden (D034: „V13 ist nicht als eigenständige Quelle vorhanden").'),
        ('Metrik-Berichte (22. November 2026)',
         '**Metrik V3** (D004) → **Metrik V4** (D002) → **Metrik V5** (D013). Eine Zuordnung dieser '
         'November-Serie zu den Manuskriptstufen V1–V24 vom 9.12.2026 ist nicht belegt (siehe unten).'),
    ]
    for titel, text_ in ketten:
        t += ['', f'### {titel}', '', text_, '']

    t += ['## Kanten im Einzelnen', '']
    for a in g['kantenarten']:
        kanten = [x for x in g['kanten'] if x['art'] == a]
        t.append(f'### `{a}` ({len(kanten)})')
        t.append('')
        if not kanten:
            t.append('Keine belegbaren Kanten dieser Art zwischen den Einheiten; siehe „Ungeklärte '
                     'Punkte", falls die Beziehung auf Dateiebene oder zu fehlenden Stufen besteht.')
            t.append('')
            continue
        t += tabelle(['von', 'nach', 'Beleg'],
                     [[f'**{x["von"]}**', f'**{x["nach"]}**', x['beleg']] for x in kanten])
        t.append('')

    lean = [k for k in g['knoten'] if k['art'] == 'lean_gruppe']
    t += ['## Lean-Formalisierungen', '',
          f'{len(lean)} Lean-Gruppen aus forschung/module.json; Toolchain und je Gruppe Korrekturen gegen '
          'die Vorlage stehen in der Herkunftsliste `forschung/belege/herkunft-20261210.json` (67 Dateien: '
          '59 unveränderte Vorlagen unter `quellen/ssz-vorlagen/`, 8 unveränderte Schnappschüsse unter '
          '`projekte/mathverify/`).', '',
          '| Gruppe | Module | Korrekturen | Tore | formalisiert |', '|---|---:|---:|---|---|']
    fuer = {}
    for x in g['kanten']:
        if x['art'] == 'formalisiert_durch':
            fuer.setdefault(x['von'], []).append(x['nach'])
    for k in lean:
        gid = k['id'][len(LEAN_PRÄFIX):]
        t.append(f'| `{gid}` | {k["module_anzahl"]} | {k["korrekturen_anzahl"]} | '
                 f'{", ".join(k["tore"]) or "–"} | {", ".join(sorted(fuer.get(k["id"], []))) or "–"} |')
    ohne = [k['id'] for k in lean if k['id'] not in fuer]
    t += ['', 'Lean-Gruppen ohne Kante zu einem Manuskriptknoten: '
          + (', '.join(f'`{o}`' for o in ohne) if ohne else 'keine')
          + ' – sie formalisieren keine der 80 Einheiten (RH, Portal, Verwandtes, Tore und die '
          'v4–v11-Sammeldateien liegen außerhalb des D-Korpus).', '']

    m = json.loads(MODULE.read_text(encoding='utf-8'))
    abgleich = json.loads((ROOT / 'quellen/ssz-vorlagen/fassungen-v1-bis-v11/ABGLEICH.json')
                          .read_text(encoding='utf-8'))
    quittung = json.loads((ROOT / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))
    register = json.loads((ROOT / 'forschung/abdeckung/ORIGINALPAPIER_REGISTER.json').read_text(encoding='utf-8'))
    t += ['## Herkunft, Abgleich und Prüfung des Replays', '',
          f'- **Herkunft:** {m["herkunft"]} nennt je Datei die unveränderte Vorlage mit SHA-256; '
          'die Vorlagen liegen im Repo und sind dort bytegleich geprüft. Korrekturen je Gruppe: '
          + ', '.join(f'{g["id"]} {len(g.get("korrekturen", []))}' for g in m['gruppen'] if g.get('korrekturen'))
          + '.',
          f'- **Fassungsabgleich V1–V11:** quellen/ssz-vorlagen/fassungen-v1-bis-v11/ABGLEICH.json '
          f'(Stand {abgleich["stand"]}): {abgleich["zahlen"]["ordner"]} Ortsordner, '
          f'{abgleich["zahlen"]["vorkommen"]} Vorkommen, {abgleich["zahlen"]["verschieden"]} verschiedene '
          f'Lean-Dateien; {abgleich["zahlen"]["streck"]} davon selbst Quelle des strikten Replays, '
          f'{abgleich["zahlen"]["vorlage"]} Vorlagen, deren korrigierte Fassung Quelle ist.',
          f'- **Striktes Replay:** forschung/belege/quittung.json ({quittung["status"]}, '
          f'{quittung["lean"]}): {quittung["zahlen"]["gruppen"]} Gruppen, {quittung["zahlen"]["module"]} '
          f'Module, {quittung["zahlen"]["theoreme"]} Theoreme, {quittung["zahlen"]["tore"]} erwartete Tore.',
          f'- **Originalarbeiten:** {register["zahlen"]["dateien"]} Dateien laut '
          'ORIGINALPAPIER_REGISTER.json (21 in SSZ_PROOF.txt genannte Titel, 4 weitere). D022 nennt '
          '„26 Originaldateien" – der Unterschied ist ungeklärt.', '']

    t += ['## Ungeklärte Punkte', '']
    for u in g['ungeklaert']:
        t += [f'- **{u["was"]}.** {u["warum"]}']
    t += ['', '## Weiterarbeit', '',
          'Nächste Schritte auf dieser Grundlage: (1) Literaturverweise der Fassungen V19–V24 und des '
          'Gesamtmanuskripts V1–V12 auswerten und `originalarbeit_zu` ergänzen; (2) die Byteunterschiede '
          'der Doppel-PDFs (D010 gegen D030, D018 gegen D026, D039 gegen D015, D050 gegen D060) mit einem '
          'PDF-Inspektor klären (Metadaten gegen Inhalt); (3) die Zuordnung der November-Berichte (P0, '
          'V6, V8, V9, P5, Metrik V3–V5) zur älteren V-Serie über die im Inventar erfassten '
          'SSZ-/P5-Repository-Stände belegen oder als eigene Serie verabschieden; (4) für TeX/PDF-'
          'Formatpaare eine belegbare Generierungsbeziehung suchen (Build-Logs, Protokolle) oder sie '
          'weiterhin ohne Kante führen.', '']
    return '\n'.join(t)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen sind Fehler')
    args = p.parse_args()
    d, einheiten, module = laden()
    graph, geschichte = bauen(d, einheiten, module)
    if args.check:
        need(GRAPH.is_file() and GESCHICHTE.is_file(), 'stored graph or history missing')
        need(GRAPH.read_text(encoding='utf-8') == text(graph), 'stored graph is stale')
        need(GESCHICHTE.read_text(encoding='utf-8') == geschichte, 'stored history page is stale')
    else:
        GRAPH.write_text(text(graph), encoding='utf-8')
        GESCHICHTE.write_text(geschichte, encoding='utf-8')
    z = graph['zahlen']
    print(f"VERSIONGRAPH_OK {z['knoten']} nodes, {z['kanten']} edges "
          f"({', '.join(f'{a} {n}' for a, n in z['kanten_je_art'].items() if n)}), "
          f"{z['ungeklaert']} open items, acyclic on "
          f"{', '.join(ZYKLUS_ARTEN)}")
    return 0


if __name__ == '__main__':
    sys.exit(main())
