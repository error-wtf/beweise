#!/usr/bin/env python3
"""Verify SSZ source coverage and the scope and bytes of two separate evidence sets."""
from collections import Counter
from pathlib import Path, PurePosixPath
import hashlib
import json
import re

ROOT=Path(__file__).resolve().parents[1]
PORTAL=ROOT/'evidence/ssz-portal-v2'
PROJECT=ROOT/'eigen/ssz/ergaenzungen/portal-v2'
HISTORICAL=ROOT/'evidence/ssz-identifizierbarkeit-20261013'
MODULES=('HermiteBridgeExact','RegularityGlue','ResearchClaimRegistry','SSZCanonicalModel',
         'CanonicalJets','SSZCanonicalRegularity','CanonicalRegistryBinding','Check',
         'CheckScopeAndSeams','CheckAllSeamScales')
ALLOW={'propext','Classical.choice','Quot.sound'}
AX=re.compile(r"^'([^']+)' depends on axioms: \[(.*)\]$",re.M)


def need(ok,reason):
    if not ok:
        raise ValueError(reason)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def load(p):
    return json.loads(p.read_text(encoding='utf-8'))


def verify_portal():
    receipt=PORTAL/'receipt.json'; doc=load(receipt); stages=doc['stages']
    model=load(PORTAL/'model-source.json'); lock=model['sources']['CANONICAL_LOCK.json']
    need(model['commit']=='cfa9df80e06cc62e411f2f5847daf3547805b8ad' and
         lock['archive_path']==(PORTAL/'CANONICAL_LOCK.json').relative_to(ROOT).as_posix() and
         lock['sha256']==sha(PORTAL/'CANONICAL_LOCK.json'),'Portal model-source mismatch')
    need(set(stages)==set(MODULES) and {p.stem for p in PROJECT.glob('*.lean')}==set(MODULES),'Portal replay scope is incomplete')
    need(doc['library_rebuilt'] is False and doc['warning_as_error'] is True and 'v4.35.0-rc4' in doc['toolchain'].replace('version ','v'),'incorrect Portal run mode')
    pins={p['name']:p['rev'] for p in load(ROOT/'projekte/mathverify/lake-manifest.json')['packages']}
    need(doc['package_revisions']==pins,'incorrect Portal package pins')
    for module,row in stages.items():
        source=PROJECT/f'{module}.lean'; log=PORTAL/'logs'/f'{module}.log'
        need(sha(source)==row['source_sha256'] and sha(log)==row['log_sha256'] and row['exit_code']==0, f'Portal source/log/exit mismatch: {module}')
        parsed={k:[a.strip() for a in raw.split(',') if a.strip()] for k,raw in AX.findall(log.read_text())}
        need(parsed==row['axioms'] and all(set(x)<=ALLOW for x in parsed.values()), f'Portal axiom mismatch: {module}')
    need({'SSZCanonicalRegularity.canonical_xi_C2','SSZCanonicalRegularity.canonical_derivatives'}<=stages['Check']['axioms'].keys(), 'C² and derivative queries missing')
    need({'rejects_unscaled_strong','rejects_unscaled_weak'}==stages['CheckAllSeamScales']['axioms'].keys(), 'both seam controls are required')
    symbolic=load(PORTAL/'symbolic-receipt.json')
    need(symbolic['exit_code']==0 and symbolic['source_sha256']==sha(PORTAL/'check_symbolic.py')
         and symbolic['log_sha256']==sha(PORTAL/'symbolic-replay.log'), 'symbolic replay evidence mismatch')
    return stages


def verify_historical():
    doc=load(HISTORICAL/'receipt.json')
    need(doc['status']=='HISTORICAL_OUTPUT_NOT_REPLAYED','historical SSZ evidence must stay historical')
    index={r['path']:r['sha256'] for r in load(ROOT/'register/eigene-lean-dateien.json')}
    need({p['source_root'] for p in doc['packages']}=={'physics/SSZ_DN_CHAIN_LEAN_V1','physics/SSZ_DN_LEAN_CLOSURE_V1','physics/SSZ_NOGO_RANK1_LEAN_V1','physics/SSZ_RANK2_LEAN_V1'},'unexpected historical SSZ packages')
    logs=[]
    for pkg in doc['packages']:
        for row in pkg['sources']:
            need(index.get(row['path'])==row['sha256']==sha(ROOT/row['path']),f'historical SSZ source mismatch: {row["name"]}')
        for bound in pkg['bound_imports']:
            need(any(PurePosixPath(p).stem==bound['module'] and h==bound['sha256'] for p,h in index.items()),'historical SSZ dependency not bound')
        for row in pkg['logs']:
            p=ROOT/row['path']; need(p.is_relative_to(HISTORICAL) and row['matches_historical_manifest'] is True and sha(p)==row['sha256'],f'historical SSZ log mismatch: {p.name}')
            logs.append(p)
    need(len(logs)==5 and len(set(logs))==5 and set(logs)==set(HISTORICAL.glob('*/*.txt')),'historical SSZ log coverage mismatch')
    return len(logs)


def verify_scope():
    doc=load(ROOT/'register/ssz-provenienz.json'); seen=set(); imported=set(); stats=Counter(); index=Counter()
    for item in doc['rows']:
        h=item['sha256']; status=item['status']; paths=item['archive_paths']
        need(re.fullmatch(r'[0-9a-f]{64}',h) and h not in seen and item['occurrences'],f'duplicate or invalid SSZ inventory row {h}')
        seen.add(h); stats[status]+=1
        if status=='EXCLUDED':
            need(not paths and item['reasons'],'excluded source must not have an archive path')
            for reason in item['reasons']: index[reason]+=1
            continue
        need(status in {'SOURCE_IMPORTED','ALREADY_ARCHIVED'} and paths and item['group'],f'unmapped SSZ digest {h}')
        need(item['primary_origin'] in {q['origin'] for q in item['occurrences']},f'SSZ origin is not an enumerated location {h}')
        for name in paths:
            p=(ROOT/name).resolve()
            need(p.is_relative_to(ROOT) and p.suffix=='.lean' and p.stat().st_size==item['bytes'] and sha(p)==h,f'SSZ source mismatch {name}')
            if status=='SOURCE_IMPORTED':
                need(p.is_relative_to(PROJECT.parent) and name not in imported,f'wrong or duplicate SSZ import destination {name}')
                imported.add(name)
    actual={p.relative_to(ROOT).as_posix() for p in PROJECT.parent.rglob('*.lean')}
    need(actual==imported and bool(actual),'SSZ imported path set mismatch')
    return stats,index


if __name__=='__main__':
    states,reasons=verify_scope(); ran=verify_portal(); old=verify_historical()
    print('SSZ_ARCHIVE_OK',dict(states),'excluded reasons',dict(reasons),'; new build',len(ran),'stages',sum(len(r['axioms']) for r in ran.values()),'axiom queries;',old,'historical logs')
