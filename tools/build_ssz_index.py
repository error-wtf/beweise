#!/usr/bin/env python3
"""Render the SSZ source/variant index from byte-verified inventory and existing module catalogues."""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
from runpy import run_path
from urllib.parse import quote

ROOT=Path(__file__).resolve().parents[1]
_verifier=run_path(str(ROOT/'tools/verify_ssz.py'))
load,verify_scope=_verifier['load'],_verifier['verify_scope']

TITLES={
 'abschluss':'Abschluss und Evidenzlogik', 'arbeitsfassungen':'Weitere SSZ-Arbeitsfassungen',
 'identifizierbarkeit':'D/N, Rang und Identifizierbarkeit', 'operatoren':'Operatoren, Zwangsreduktion und Spektrum',
 'portal-historisch':'Historische Portal-Fassungen', 'portal-v2':'Portal V2: Regularität und Modellgrenzen',
 'profile-qnm':'Profile, P0, Orbitbedingungen und QNM', 'pruefquellen':'Audit-Consumer und Kontrollen; keine zusätzlichen Physikbeweise',
 'transport':'Transport, PPN und Sagnac', 'traversal-segmente':'Traversal, Referenzwalk und Segmentmaß',
}


def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--check',action='store_true'); a=p.parse_args()
    states,reasons=verify_scope()
    e=load(ROOT/'register/ssz-provenienz.json'); source=load(ROOT/'register/deklarationen-quelltext.json')
    modules={r['source']:r['page'] for r in source}
    files=defaultdict(list)
    for r in e['rows']:
        if r['status']!='EXCLUDED': files[r['group']].append(r)
    unknown=sorted(set(files)-TITLES.keys())
    if unknown: raise ValueError(f'undocumented SSZ grouping {unknown}')
    own={r['source'] for r in source if r['source'].startswith('eigen/ssz/')}
    if not own<={p for rs in files.values() for r in rs for p in r['archive_paths']}:
        raise ValueError('existing SSZ source missing from unified index')
    nested=Counter(r['status'] for r in e['nested_inventory']); outer=Counter(r['status'] for r in e['containers'])
    lines=['# SSZ-Dateiindex – Quellen und Fassungen','',
           '[Leseführung und mathematische Grenzen](SSZ.md) · [Maschinenlesbare Herkunft](../register/ssz-provenienz.json) · [Prüfstatus](PRUEFSTATUS.md)','',
           f'{len(own)} Dateien unter `eigen/ssz/`. Im abgeglichenen Zusatzkorpus sind {states["SOURCE_IMPORTED"]} byteverschiedene Dateien neu aufgenommen und {states["ALREADY_ARCHIVED"]} bereits im Repo vertreten. Das sind keine Theoremzahlen.','',
           f'Erfasst: {len(e["roots"])} Verzeichnisse, {outer["MEMBERS_SCANNED"]} äußere Container, {e["nested_unique_containers"]} byteverschiedene geprüfte verschachtelte Container ({nested["MEMBERS_SCANNED"]} Fundstellen).','',
           f'Im ersten Lauf ungeöffnet: {outer["NOT_OPENED_SIZE_LIMIT"]} großer äußerer TAR-Container, {e["nested_skipped"]["NON_ZIP_PARENT"]} verschachtelte Fundstellen in TAR-Eltern und {nested["SIZE_OR_FORMAT"]} verschachtelter Container über der Größen-/Formatgrenze; {e["nested_skipped"]["DEEPER_NESTING"]} weitere Archivmitglieder auf tieferer Ebene in den eindeutigen verschachtelten Containern. Die [separate TAR-Nachprüfung](SSZ-VERWANDT-REGISTER.md) erfasst inzwischen den großen Container und eine zusätzliche passende Archivebene in den TAR-Eltern. Keine Vollständigkeitszusage über alle Archive, fremde Rechner oder alle Git-Historien.','',
           f'Im Vorauswahlkorpus nicht übernommen: {states["EXCLUDED"]} Hashes. Gründe (können sich überschneiden): '+', '.join(f'`{k}` {v}' for k,v in sorted(reasons.items()))+'. Bibliotheks-/Build-Verzeichnisse wurden nicht als eigene Beweisquellen eingelesen.','',
           'Ein ZIP-Zeitstempel hat keine belegte Zone. Datierung und Quellenzuordnung sind in den Modulseiten und im Register getrennt verzeichnet. Der Veröffentlichungsstand des Archivs ist kein individuelles Urheberdatum.','']
    for group, rows in sorted(files.items()):
        lines.extend([f'## {TITLES[group]}','','| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |','|---|---|---|---|'])
        for row in sorted(rows,key=lambda r:(Path(r['primary_origin']).name,r['sha256'])):
            paths=row['archive_paths']; src=next((x for x in paths if x.startswith('eigen/ssz/')),paths[0]); page=modules.get(src)
            if not (ROOT/src).is_file() or (page and not (ROOT/page).is_file()): raise ValueError(f'missing index destination: {src}')
            detail=f'[Modulseite](../{quote(page)})' if page else '[Mathverify](MATHVERIFY.md)'
            label='neu aufgenommen' if row['status']=='SOURCE_IMPORTED' else 'bytegleich vorhanden'
            lines.append(f'| [`{Path(src).name}`](../{quote(src)}) | `{row["sha256"][:12]}` | {label} | {detail} |')
        lines.append('')
    out=ROOT/'docs/SSZ-REGISTER.md'; text='\n'.join(lines).rstrip()+'\n'
    if a.check:
        if out.read_text(encoding='utf-8')!=text: raise ValueError('outdated SSZ index')
    else: out.write_text(text,encoding='utf-8')
    print('SSZ_INDEX_OK',len(own),'SSZ paths;',sum(map(len,files.values())),'distinct in linked import inventory',dict(states))


if __name__=='__main__': main()
