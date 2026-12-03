#!/usr/bin/env python3
"""Render the SSZ-related catalogue from the version and replay receipts."""
import argparse
from pathlib import Path
from runpy import run_path
from urllib.parse import quote

ROOT=Path(__file__).resolve().parents[1]
v=run_path(str(ROOT/'tools/verify_ssz_related.py'))
LABELS={'uhren-frequenz':'Uhren, Frequenzschleifen und Rindler','kosmologie':'FLRW und Kosmologie',
        'radiale-transformation':'Radialtransformation und Langer-Term','transport-fehler':'Bedingte Transport-Fehlerschranken',
        'segmentenergie':'Segmentenergie und Summenidentitäten','spektral-und-gitter':'Stetige Spektralüberdeckung und diskrete Vergleiche',
        'abschluss-und-kondition':'Kondition, Fixpunkte, Mason und Abschlusslogik','abnahme-und-negativtests':'Prüf- und Negativkontrollen'}


def main():
    p=argparse.ArgumentParser(description=__doc__); p.add_argument('--check',action='store_true'); a=p.parse_args()
    doc,counts=v['verify_inventory'](); tar=v['verify_tar']()
    replay={r['source_sha256']:r for r in v['verify_replay']()}
    modules={x['source']:x['page'] for x in v['load'](ROOT/'register/deklarationen-quelltext.json')}
    text=['# Register: SSZ-verwandte Lean-Beweise und Prüfquellen','',
          '[Leseführung und Aussagegrenzen](SSZ-VERWANDT.md) · [Maschinenlesbarer Abgleich](../register/ssz-verwandt.json) · [Laufbelege](../evidence/ssz-verwandt/receipt.json)','',
          f'{counts["IMPORTED_BYTE_IDENTICAL"]} byteverschiedene Dateien neu aufgenommen; {counts["LINKED_EXISTING"]} bereits archivierte Fassungen verknüpft. Das sind keine Theoremzahlen.','']
    for key,label in LABELS.items():
        info=doc['contexts'][key]; subset=[r for r in doc['rows'] if key in r['contexts']]; assert subset
        text.extend([f'## {label}','',info['meaning'],'',f'Bezug aus `'+info['source']+f'` (SHA-256 `{info["sha256"]}`). Die lokale Fundstelle ist eine Herkunftsangabe, kein mitveröffentlichter Bericht.','',
                     '| Originalname | Fassung | Rolle | Quelltext und Einzelnachweise | Eigener Replay |','|---|---|---|---|---|'])
        for r in sorted(subset,key=lambda x:(Path(x['archive_paths'][0]).name,x['sha256'])):
            h=r['sha256']; source=r['archive_paths'][0]; page=modules.get(source); proof=f'[Quelle](../{quote(source)})'
            if page: proof+=f' · [Modulseite](../{quote(page)})'
            matched=replay.get(h); raw=f'[Rohlog](../evidence/ssz-verwandt/{matched["module"]}.log)' if matched else '—'
            status='neu' if r['status']=='IMPORTED_BYTE_IDENTICAL' else 'verlinkt'
            role={'CONTROL_OR_FAILED_VERSION':'Negativkontrolle oder Fehllauf','FORMAL_VERIFICATION_METHOD':'Prüfmethodik','HISTORICAL_OR_CURRENT_LEAN':'Lean-Quelle'}[r['type']]
            text.append(f'| `{Path(source).name}` | `{h[:12]}` · {status} | {role} | {proof} | {raw} |')
        text.append('')
    text.extend(['## Nachprüfung der im Kernindex zunächst offenen TAR-Abdeckung','',
                 f'Der [TAR-Nachtrag](../register/ssz-tar-nachtrag.json) führt {len(tar["completed"])} TAR-Eltern und {len(tar["rows"])} gefundene Lean-Fundstellen (einschließlich Wiederholungen). Alle darin gefundenen Bytefassungen sind im früheren SSZ-Inventar identifiziert; daraus entstanden keine neuen Quellenimporte. Der große TAR-Gesamtdigest wurde separat geprüft.','',
                 'Das betrifft direkte Quellen und eine zusätzliche passende Archivebene innerhalb der TAR-Eltern. Tiefer verschachtelte Archive, Größen- und Formatgrenzen sowie fremde oder nicht freigegebene Kandidaten werden separat ausgewiesen. Eine lückenlose Erhebung fremder Rechner oder aller Git-Historien wird nicht behauptet.'])
    out=ROOT/'docs/SSZ-VERWANDT-REGISTER.md'; rendered='\n'.join(text).rstrip()+'\n'
    if a.check:
        if out.read_text(encoding='utf-8')!=rendered: raise ValueError('stale SSZ related index')
    else: out.write_text(rendered,encoding='utf-8')
    print('SSZ_RELATED_INDEX_OK',len(doc['contexts']),len(doc['rows']),len(replay))


if __name__=='__main__': main()
