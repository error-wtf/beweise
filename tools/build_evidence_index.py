#!/usr/bin/env python3
"""Join stored module receipts to matching source versions and render archive navigation."""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
from pathlib import Path
from runpy import run_path
from urllib.parse import quote

ROOT=Path(__file__).resolve().parents[1]
REG=ROOT/'register'
RH=ROOT/'eigen/riemann/replay/src'
MV=ROOT/'projekte/mathverify'
MV_EVIDENCE=ROOT/'evidence/mathverify-20261203'
OUT=REG/'datei-pruefstatus.json'
RH_RUNS=(('replay-rh','stages','RH-Replay 03.12.'),
         ('replay-prime','stages','RH-Einzellauf 03.12.'),
         ('rh-20261202','build_receipts','RH-Replay 02.12.'))
LABELS={
    'STRICT_FULL':'Strikt: Compile mit Warnung=Fehler, jedes Theorem mit Axiombasis, öffentliche Theoreme mit Nanoda',
    'OFFEN_ERWARTET_ROT':'Tor: muss scheitern und scheitert (offene Verpflichtung, kein Beweis)',
    'AUSGENOMMEN':'ausgenommen: wird nicht kompiliert (Grund in der Modulliste, kein Beweis)',
    'IDENTISCH_STRENG':'Doppelgabe: bytegleich (SHA-256) mit einem im selben Lauf streng geprüften Modul',
    'VORLAGE_GEPRUEFT':'Vorlage: Original einer korrigierten Fassung, die im selben Lauf streng geprüft ist (Herkunftsliste)',
    'KONTROLLE_BESTANDEN':'Prüfaufbau mit eigener Axiomdeklaration: Compile und Volldiagnose zeigen genau die erwartete Axiombasis (kein Beweis)',
    'RH_BUILD_WITH_QUERIES':'RH-Build + benannte Axiomabfragen',
    'RH_BUILD_ONLY':'RH-Build ohne protokollierte Axiomabfrage',
    'BUILT_AND_AUDITED':'Mathverify: Modul-Audit',
    'ELABORATION_FAILED':'Mathverify: Fehler im Lean-Lauf',
    'DEPENDENCY_FAILED':'Mathverify: durch lokalen Import blockiert',
    'NEGATIVE_CONTROL_OK':'Mathverify: erwartete Negativkontrolle',
    'SSZ_BUILD_WITH_QUERIES':'SSZ-Build + benannte Axiomabfragen',
    'SSZ_BUILD_ONLY':'SSZ-Build ohne protokollierte Axiomabfrage',
}
STRICT={'STRENG_NANODA','STRENG_DIAGNOSE','STRENG_FASSUNG'}   # Zustaende des strikten Replays (forschung/replay.py)
GEBUNDEN={'IDENTISCH_STRENG','VORLAGE_GEPRUEFT'}   # ohne eigenen Lauf: durch Hash beziehungsweise Herkunftsliste gebunden
NACHGEWIESEN=GEBUNDEN|{'KONTROLLE_BESTANDEN'}


def need(ok,reason):
    if not ok:
        raise ValueError(reason)


def rel(path):
    return path.relative_to(ROOT).as_posix()


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def load(path):
    return json.loads(path.read_text(encoding='utf-8'))


def strict_rows():
    """Der strikte Replay (forschung/belege/quittung.json) ist der massgebliche Beleg jeder dort gefuehrten Datei:
    Compile mit -DwarningAsError=true, jedes Theorem mit elaboriertem Typ und Axiombasis, oeffentliche mit Nanoda."""
    receipt=ROOT/'forschung/belege/quittung.json'
    strict=load(receipt)
    need(strict['status']=='ABGESCHLOSSEN' and strict['fehlgeschlagen']==[], 'strict replay receipt is not complete')
    base=rel(ROOT/'forschung'/strict['belegverzeichnis'])+'/'
    for row in sorted(strict['module'],key=lambda r:r['id']):
        if row['status'] not in STRICT|{'OFFEN_ERWARTET_ROT','AUSGENOMMEN'}|NACHGEWIESEN:
            continue
        k=row['id'].replace('/','__').replace('.','_')
        log,typen=f'{base}logs/{k}.compile.log',f'{base}typen/{k}.json'
        if row['status'] in STRICT:
            need((ROOT/log).is_file() and (ROOT/typen).is_file(), f'strict replay evidence missing: {k}')
        elif row['status']=='OFFEN_ERWARTET_ROT':
            need((ROOT/log).is_file(), f'strict replay evidence missing: {k}'); typen=None   # ein Tor hat nur sein Scheitern als Beleg
        elif row['status']=='KONTROLLE_BESTANDEN':
            need((ROOT/log).is_file(), f'strict replay evidence missing: {k}'); typen=None   # der Prüfaufbau hat sein Compile-Protokoll
        elif row['status'] in GEBUNDEN:
            log=typen=None   # nicht gebaut: der Nachweis ist der Hashvergleich im Lauf (Quittung)
        else:
            log=typen=None   # ausgenommene Module werden nicht kompiliert; der Grund steht in der Modulliste
        yield dict(run='forschung-replay',title='Strichter Replay 10.12.',module=row['modul'],checked_source=row['pfad'],
                   sha256=row['source_sha256'],status='STRICT_FULL' if row['status'] in STRICT else row['status'],
                   named_axiom_queries=None,theorem_inventory=row.get('theoreme'),receipt=rel(receipt),log=log,auditor=typen)


def vorlagen_reparatur():
    """Originale der seit dem 11.12.2026 reparierten Fassungen. Sie sind keine Zeile der Modulliste, sondern über die
    Herkunftsliste (original, sha256_original) an die im selben Lauf streng geprüfte Fassung gebunden; die Prüfung der Liste
    (build_research_register.verify_provenanz) verlangt, dass jede Replay-Quelle mit Korrektur einen Eintrag hat und das
    Original noch den festgehaltenen Hash. Wie die Vorlagen der Modulliste haben sie keinen eigenen Lauf. Die Originale der
    Vorlagenzeilen selbst liefern schon strict_rows(); hier stehen nur diejenigen, deren korrigierte Fassung als Fassung
    (STRENG_FASSUNG) geführt ist."""
    herkunft=load(ROOT/load(ROOT/'forschung/module.json')['herkunft'])['dateien']
    fassungen={r['pfad']:r for r in load(ROOT/'forschung/belege/quittung.json')['module'] if r['status']=='STRENG_FASSUNG'}
    for e in herkunft:
        if e['repo'] in fassungen and (ROOT/e['original']).is_file():
            yield dict(run='forschung-replay',title='Strichter Replay 10.12.',module=fassungen[e['repo']]['modul'],
                       checked_source=e['original'],sha256=e['sha256_original'],status='VORLAGE_GEPRUEFT',
                       named_axiom_queries=None,theorem_inventory=None,receipt='forschung/belege/quittung.json',log=None,auditor=None)

def evidence_rows():
    # Validate raw receipts first; a graph or tag is not a substitute for one.
    run_path(str(ROOT/'tools/verify_archive.py'))['verify_evidence']()
    yield from strict_rows()
    yield from vorlagen_reparatur()
    v=run_path(str(ROOT/'tools/verify_mathverify.py'))
    p=load(MV/'PROVENIENZ.json')
    v['verify_replay'](p['files'],p['zip'],MV_EVIDENCE)
    for box,records,title in RH_RUNS:
        folder=ROOT/'evidence'/box
        receipt=folder/'receipt.json'
        data=load(receipt)
        for module,row in sorted(data[records].items()):
            if module in {'ArchiveAxiomControl','AxiomControl'}:
                continue
            yield dict(run=box,title=title,module=module,checked_source=rel(RH/f'{module}.lean'),sha256=row['source_sha256'],
                       status='RH_BUILD_WITH_QUERIES' if row['axioms'] else 'RH_BUILD_ONLY', named_axiom_queries=row['axioms'],
                       theorem_inventory=None, receipt=rel(receipt), log=rel(folder/f'{module}.log'), auditor=None)
    receipt=MV_EVIDENCE/'receipt.json'
    for module,row in sorted(load(receipt)['stages'].items()):
        n=row.get('theorems'); audited='declarations_sha256' in row
        yield dict(run=MV_EVIDENCE.name,title='Mathverify-Replay 03.12.',module=module,checked_source=rel(MV/row['source']),
                   sha256=row['source_sha256'], status=row['verdict'], named_axiom_queries=None,
                   theorem_inventory=n if audited else None, receipt=rel(receipt),
                   log=rel(MV_EVIDENCE/'logs'/f'{module}.build.log') if 'build_log_sha256' in row else None,
                   auditor=rel(MV_EVIDENCE/'declarations'/f'{module}.json') if audited else None)
    ssz=run_path(str(ROOT/'tools/verify_ssz.py'))
    folder=ssz['PORTAL']; project=ssz['PROJECT']
    for module,row in sorted(ssz['verify_portal']().items()):
        yield dict(run=folder.name,title='SSZ-Portal-V2-Replay',module=module,
                   checked_source=rel(project/f'{module}.lean'),sha256=row['source_sha256'],
                   status='SSZ_BUILD_WITH_QUERIES' if row['axioms'] else 'SSZ_BUILD_ONLY',named_axiom_queries=row['axioms'],
                   theorem_inventory=None,receipt=rel(folder/'receipt.json'),log=rel(folder/'logs'/f'{module}.log'),auditor=None)
    related=run_path(str(ROOT/'tools/verify_ssz_related.py'))
    folder=related['EVIDENCE']
    for row in related['verify_replay']():
        module=row['module']
        yield dict(run=folder.name,title='SSZ-verwandter Quellreplay',module=module,
                   checked_source=row['archive_path'],sha256=row['source_sha256'],
                   status='SSZ_BUILD_WITH_QUERIES',named_axiom_queries=row['axioms'],
                   theorem_inventory=None,receipt=rel(folder/'receipt.json'),log=rel(folder/f'{module}.log'),auditor=None)


def doc_link(path, text):
    return f'[{text}](../{quote(path)})'


def render(all_rows, docs_of):
    text=['# Prüfstatus je Lean-Datei','',
          'Dieser Index ordnet vorhandene Laufbelege nach Dateiname und SHA-256 zu. Eine bytegleiche Datei kann in mehreren Verzeichnissen liegen; der Build-Kontext bleibt der in der Quittung genannte. Ein anderer Importgraph ist nicht automatisch mitgeprüft.','',
          'RH- und SSZ-Abfragen betreffen die aufgeführten Deklarationen. Ein Build ohne protokollierte Axiomabfrage ist kein Axiom-Audit. Mathverify hat einen separaten Theorem-Modulaudit; Fehlschläge und die absichtliche Negativkontrolle bleiben sichtbar. Kein Eintrag bedeutet: **kein passender Lauf im erfassten Belegsatz**, nicht „widerlegt“. Historische [D/N-Protokolle](SSZ.md) sind getrennt dokumentiert.','',
          '| Einordnung anhand vorhandener Belege | Dateipfade |','|---|---:|']
    counts=Counter('Mindestens ein passender Lauf' if x['evidence'] else 'Kein passender Lauf im erfassten Satz' for x in all_rows)
    text.extend(f'| {key} | {value} |' for key,value in sorted(counts.items()))
    strict=sum(any(e['status']=='STRICT_FULL' for e in x['evidence']) for x in all_rows)
    text.append(f'| Davon im strikten Replay (Compile mit Warnung=Fehler, jedes Theorem mit Axiombasis, öffentliche Theoreme mit Nanoda) | {strict} |')
    offen=sum(any(e['run']=='forschung-replay' and e['status'] in {'OFFEN_ERWARTET_ROT','AUSGENOMMEN'} for e in x['evidence']) and not any(e['status']=='STRICT_FULL' for e in x['evidence']) for x in all_rows)
    text.append(f'| Davon im strikten Replay bewusst rot (Tor) oder ausgenommen | {offen} |')
    gebunden=sum(any(e['run']=='forschung-replay' and e['status'] in NACHGEWIESEN for e in x['evidence']) and not any(e['status']=='STRICT_FULL' for e in x['evidence']) for x in all_rows)
    text.append(f'| Davon als Doppelgabe, Vorlage oder Prüfaufbau nachgewiesen (ohne eigenen strengen Lauf) | {gebunden} |')
    text.extend(['','Diese Zählung umfasst die thematische Ablage, den vollständigen Mathverify-Spiegel, die separat lesbare ZIP-Variante und die Dateien des strikten Replays ([Prüfstand](../forschung/PRUEFSTAND.md)). Für diese Dateien ist der strikte Replay der maßgebliche Beleg; die älteren Läufe bleiben als Historie sichtbar. Sie zählt **Pfade**, nicht unabhängige Theoreme.','',
                 '| Quelle | Details | Konkrete Belege |','|---|---|---|'])
    for item in all_rows:
        p=item['path']; detail=doc_link(docs_of[p], 'Modulseite') if p in docs_of else '—'
        reports=[]
        for e in item['evidence']:
            if e['run']=='rh-20261202' and any(x['run']=='replay-rh' for x in item['evidence']):
                continue  # Historical duplicates remain in JSON and the detailed module page.
            label=LABELS[e['status']]; dest=e['log'] or e['receipt']; reports.append(f'{doc_link(dest,e["title"])}: {label}')
        text.append(f'| {doc_link(p, p)} | {detail} | {"; ".join(reports) if reports else "Kein passender Prüfbeleg"} |')
    text.extend(['','[Maschinenlesbarer Index](../register/datei-pruefstatus.json) · [Prüf- und Reproduktionsanleitung](REPRODUZIEREN.md) · [Was Build und Axiome nicht beweisen](METHODIK.md)',''])
    return '\n'.join(text)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--check', action='store_true',help='fail on differences, do not write')
    args=p.parse_args()
    indexed=load(REG/'eigene-lean-dateien.json')
    mv=load(MV/'PROVENIENZ.json')
    files={x['path']:x['sha256'] for x in indexed}
    files.update({rel(MV/n):r['sha256'] for n,r in mv['files'].items() if r['kind']=='lean'})
    files.update({rel(MV/'archiv/abweichend'/n):mv['zip']['members'][n]['sha256'] for n in mv['zip']['variant_files']})
    files.update({r['checked_source']:r['sha256'] for r in strict_rows()})   # auch forschung/ und die eigenen Quellsaetze
    files.update({r['checked_source']:r['sha256'] for r in vorlagen_reparatur()})   # Originale der reparierten Fassungen
    runs=defaultdict(list)
    for row in evidence_rows():
        source=ROOT/str(row['checked_source']); key=(source.name,row['sha256'])
        need(files.get(rel(source))==row['sha256'] and sha(source)==row['sha256'], f'evidence source outside indexed archive: {source}')
        need(row['status'] in LABELS, f'unknown evidence status: {row["status"]}')
        runs[key].append(row)
    all_rows=[]
    for path,h in sorted(files.items()):
        source=ROOT/path
        need(sha(source)==h,f'catalogue source drift: {path}')
        all_rows.append(dict(path=path,sha256=h,evidence=runs[(source.name,h)]))
    page_name=run_path(str(ROOT/'tools/build_catalogue.py'))['page_name']
    docs_of={d['path']:'docs/module/'+page_name(d['path']) for d in indexed}
    for entries in runs.values():
        for row in entries:
            if row['run']==MV_EVIDENCE.name:
                docs_of[row['checked_source']]=f'docs/mathverify-nachweise/{row["module"]}.md'
    outputs={OUT:json.dumps({'schema_version':1,'files':all_rows},ensure_ascii=False,indent=2)+'\n',ROOT/'docs/PRUEFSTATUS.md':render(all_rows,docs_of)}
    for file,value in outputs.items():
        if args.check:
            need(file.is_file() and file.read_bytes()==value.encode(),f'stale evidence index: {rel(file)}')
        else:
            file.write_text(value,encoding='utf-8')
    linked=sum(bool(r['evidence']) for r in all_rows)
    print('EVIDENCE_INDEX_OK',len(all_rows),'paths',linked,'with matching evidence',sum(len(r['evidence']) for r in all_rows),'receipt links')


if __name__=='__main__':
    main()
