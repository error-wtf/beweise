#!/usr/bin/env python3
"""Read-only validation of the SSZ-related inventory and source-bound Lean evidence."""
from collections import Counter
from pathlib import Path, PurePosixPath
import hashlib
import json
import re

ROOT=Path(__file__).resolve().parents[1]
REG=ROOT/'register'
EVIDENCE=ROOT/'evidence/ssz-verwandt'
ALLOW={'propext','Classical.choice','Quot.sound'}
BLOCK=re.compile(r"^'([^'\n]+)' depends on axioms: \[([\w., \t\r\n]*)\]$",re.M)
DECL=re.compile(r'^#print axioms\s+(\S+)',re.M)
MODULES={'FrequencyLoopNoGo','RindlerFrequencyCounterexample','FLRWLapseEquivalence','RadialSchrodingerTransform'}


def need(ok,reason):
    if not ok:
        raise ValueError(reason)


def load(p):
    return json.loads(p.read_text(encoding='utf-8'))


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def axiom_readback(raw):
    rows=BLOCK.findall(raw)
    d={n:[x.strip() for x in payload.split(',') if x.strip()] for n,payload in rows}
    need(len(d)==len(rows),'duplicated axiom output')
    need(len(re.findall(r"^'[^'\n]+' depends on axioms:",raw,re.M))==len(rows),'unparsed axiom output')
    need(all(set(x)<=ALLOW for x in d.values()),'disallowed axiom output')
    return d


def valid_source_path(s):
    p=PurePosixPath(s)
    return bool(p.parts) and not p.is_absolute() and p.as_posix()==s and '.' not in p.parts and '..' not in p.parts


def verify_inventory():
    doc=load(REG/'ssz-verwandt.json')
    counts=Counter(); seen=set(); added=set(); ctx=doc['contexts']; covered=set()
    for key,item in ctx.items():
        need(valid_source_path(item['source']) and re.fullmatch(r'[0-9a-f]{64}',item['sha256']) and item['meaning'].strip(),f'invalid SSZ relation: {key}')
    for row in doc['rows']:
        h=row['sha256']; paths=row['archive_paths']; status=row['status']
        need(re.fullmatch(r'[0-9a-f]{64}',h) and h not in seen and paths and len(set(paths))==len(paths),f'invalid SSZ variant: {h}')
        need(status in {'LINKED_EXISTING','IMPORTED_BYTE_IDENTICAL'} and row['type'] in {'CONTROL_OR_FAILED_VERSION','FORMAL_VERIFICATION_METHOD','HISTORICAL_OR_CURRENT_LEAN'},'unknown evidence class')
        need(row['contexts'] and ctx.keys()>=set(row['contexts']),f'unknown SSZ relation at {h}')
        need(row['origins'] and all(valid_source_path(x['path']) and x['mtime_utc'] for x in row['origins']),f'unbound SSZ provenance at {h}')
        for p in paths:
            path=(ROOT/p).resolve()
            need(valid_source_path(p) and path.is_relative_to(ROOT) and path.suffix=='.lean' and path.stat().st_size==row['bytes'] and sha(path)==h,f'SSZ-related file mismatch: {p}')
            if status=='IMPORTED_BYTE_IDENTICAL':
                need(path.is_relative_to(ROOT/'eigen/ssz-verwandt') and p not in added,'wrong SSZ-related import destination')
                added.add(p)
        seen.add(h); counts[status]+=1; covered.update(row['contexts'])
    need(covered==ctx.keys(),'uncovered SSZ relation')
    need(added=={p.relative_to(ROOT).as_posix() for p in (ROOT/'eigen/ssz-verwandt').rglob('*.lean')},'incomplete SSZ-related file set')
    return doc,counts


def verify_tar():
    report=load(REG/'ssz-tar-nachtrag.json'); main=report['completed'][0]; base=load(REG/'ssz-provenienz.json')
    need(report['oversize_tar_digest_verified']['path']==main['path'] and
         report['oversize_tar_digest_verified']['sha256']=='2439f12fd4c73879934ea2237d329c3393e2663a2a39c26b31aafa8717679468', 'missing separate large-TAR digest evidence')
    sizes={r['sha256']:r['bytes'] for r in base['rows']}
    parents={r['path']:r['lean_occurrences'] for r in report['completed']}
    targets={r['path'] for r in base['containers'] if r['path'].endswith(('.tar','.gz','.tgz'))}
    need(len(parents)==len(report['completed']) and parents.keys()==targets and main['scope']['direct']>0,'TAR coverage scope mismatch')
    observed=Counter()
    for r in report['rows']:
        outer,_,tail=r['path'].partition('!')
        need(valid_source_path(outer) and tail and sizes.get(r['sha256'])==r['bytes'],f'TAR row does not match recorded SSZ digest: {r["path"]}')
        observed[outer]+=1
    need(all(observed[p]==n for p,n in parents.items()) and observed.keys()<=parents.keys(),'TAR source counts mismatch')
    return report


def verify_replay():
    doc=load(EVIDENCE/'receipt.json'); early=load(EVIDENCE/'attempt-01-parser.json'); rr=doc['stages']
    pins={r['name']:r['rev'] for r in load(ROOT/'projekte/mathverify/lake-manifest.json')['packages']}
    need(doc['package_revisions']==pins and doc['library_rebuilt'] is False and doc['warning_as_error'] is True and 'version 4.35.0-rc4,' in doc['lean'],'wrong SSZ-related build configuration')
    need(len(rr)==len(MODULES) and {x['module'] for x in rr}==MODULES,'missing or duplicate SSZ-related replay')
    need(len(early['stages'])==len(rr) and [x['module'] for x in early['stages'] if x['status']=='NOT_ACCEPTED']==['RindlerFrequencyCounterexample'],'original parser failure must remain visible')
    idx={r['path']:r for r in load(REG/'eigene-lean-dateien.json')}
    for old,row in zip(early['stages'],rr):
        module=row['module']; f=ROOT/row['archive_path']; data=idx.get(row['archive_path']); log=EVIDENCE/(module+'.log')
        need(data and data['origin']==row['origin'] and f.stem==module and data['sha256']==sha(f)==row['source_sha256'],'replay source mismatch')
        need(all(old[k]==row[k] for k in ('module','origin','source_sha256','log_sha256','exit_code')),'original build versus parser correction mismatch')
        need(sha(log)==row['log_sha256'] and row['exit_code']==0 and row['status']=='REPLAYED_WITH_NAMED_AXIOM_QUERIES',f'bad Lean log or failed replay: {module}')
        names=axiom_readback(log.read_text()); expected=set(DECL.findall(f.read_text()))
        need(names==row['axioms'] and expected and len(names)==len(expected) and all(sum(k==n or k.endswith('.'+n) for k in names)==1 for n in expected),f'missing or changed named axiom result: {module}')
    return rr


if __name__=='__main__':
    _,c=verify_inventory(); a=verify_tar(); b=verify_replay()
    print('SSZ_RELATED_OK',dict(c),'TAR receipts',len(a['completed']),len(a['rows']),'fresh modules and axioms',len(b),sum(len(x['axioms']) for x in b))
