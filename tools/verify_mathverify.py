#!/usr/bin/env python3
"""Verify all Mathverify source bytes, exact ZIP membership and optional live/replay evidence."""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path, PurePosixPath
import os
import zipfile

ROOT=Path(__file__).resolve().parents[1]
PROJECT=ROOT/'projekte/mathverify'
ALLOW={'propext','Classical.choice','Quot.sound'}


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def lean_tree(root, excluded):
    result=set()
    for folder, dirs, names in os.walk(root, followlinks=False):
        dirs[:]=sorted(v for v in dirs if v not in excluded)
        for name in names:
            if name.endswith('.lean'):
                p=Path(folder)/name
                need(p.is_file() and not p.is_symlink(),f'nonregular Lean source: {p}')
                result.add(p.relative_to(root).as_posix())
    return result


def verify_replay(records, hist, root):
    receipt=json.loads((root/'receipt.json').read_text())
    expected={n for n,r in records.items() if r['kind']=='lean'}|{'archiv/abweichend/'+n for n in hist['variant_files']}
    seen=set(); verdicts=Counter(); n_theorems=0
    need(receipt.get('library_rebuilt') is False, 'unexpected replay scope')
    manifest=PROJECT/'lake-manifest.json'
    need(receipt['lake_manifest_sha256']==sha(manifest.read_bytes()),'replay manifests differ')
    pins={p['name']:p['rev'] for p in json.loads(manifest.read_text())['packages']}
    need(receipt['package_revisions']==pins,'Mathverify replay package revisions mismatch')
    for mod,r in receipt['stages'].items():
        rel=r['source']; need(rel in expected and rel not in seen,f'unexpected/duplicate module: {mod}'); seen.add(rel)
        need(sha((PROJECT/rel).read_bytes())==r['source_sha256'],f'replay source digest mismatch: {mod}')
        verdict=r['verdict']; verdicts[verdict]+=1
        for label in ('build','audit'):
            if label+'_log_sha256' in r:
                need(sha((root/'logs'/f'{mod}.{label}.log').read_bytes())==r[label+'_log_sha256'],f'log digest mismatch: {mod}:{label}')
        if verdict=='ELABORATION_FAILED':
            need(r['build_exit']!=0 and not r['olean_produced'],f'false red result {mod}')
        elif verdict=='DEPENDENCY_FAILED':
            need(any(not receipt['stages'][d]['olean_produced'] for d in r['local_imports']), f'no failed dependency in {mod}')
        else:
            need(verdict in {'BUILT_AND_AUDITED','NEGATIVE_CONTROL_OK'},f'unresolved replay status: {mod} {verdict}')
            need(r['build_exit']==r['audit_exit']==0 and r['olean_produced'],f'build or audit evidence missing: {mod}')
            payload=(root/'declarations'/f'{mod}.json').read_bytes(); data=json.loads(payload)
            need(sha(payload)==r['declarations_sha256'] and len(data)==r['theorems'],f'declaration inventory mismatch: {mod}')
            need(not r['declared_axioms'],f'declared axioms outside scope: {mod}')
            bad=set().union(*(d['axioms'] for d in data))-ALLOW
            if verdict=='NEGATIVE_CONTROL_OK':
                need(mod=='Mathverify.GoalTest' and bad=={'sorryAx'} and any(d['name']=='huir_sorry_test' and 'sorryAx' in d['axioms'] for d in data),'sorry negative control missing')
            else:
                need(not bad,f'nonstandard axioms in {mod}')
                n_theorems+=len(data)
    need(seen==expected and verdicts['NEGATIVE_CONTROL_OK']==1,'replay inventory not complete')
    return dict(verdicts), n_theorems


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-source',type=Path,help='also verify the live project tree without writing it')
    parser.add_argument('--require-replay',action='store_true',help='require actual captured Lean build and axiom evidence')
    args=parser.parse_args()
    proven=json.loads((PROJECT/'PROVENIENZ.json').read_text()); files=proven['files']; arch=proven['zip']
    excluded=set(proven['scope']['excluded_directory_names']); current={n for n,r in files.items() if r['kind']=='lean'}
    need(current==lean_tree(PROJECT,excluded|{'archiv'}),'Lean/project file sets differ')
    if args.check_source:
        need(current==lean_tree(args.check_source,excluded),'live Lean file sets differ')
    for n,r in files.items():
        raw=(PROJECT/n).read_bytes(); need(len(raw)==r['bytes'] and sha(raw)==r['sha256'],f'project digest mismatch {n}')
        if r['thematic_copy']:
            need(raw==(ROOT/r['thematic_copy']).read_bytes(),f'thematic duplicate does not match {n}')
        if args.check_source:
            need(raw==(args.check_source/n).read_bytes(),f'live source bytes differ {n}')
    zpath=PROJECT/arch['path']; need(sha(zpath.read_bytes())==arch['sha256'],'archive byte digest mismatch')
    with zipfile.ZipFile(zpath) as z:
        actual=[i.filename for i in z.infolist() if not i.is_dir()]; expect=arch['members']
        need(len(actual)==len(set(actual)) and set(actual)==expect.keys() and z.testzip() is None,'ZIP corpus corrupt or incomplete')
        differs=set()
        for n in actual:
            p=PurePosixPath(n); need(not p.is_absolute() and '..' not in p.parts,f'unsafe archive member {n}')
            raw=z.read(n); stated=expect[n]; need(len(raw)==stated['bytes'] and sha(raw)==stated['sha256'],f'ZIP member digest mismatch {n}')
            same=n in files and raw==(PROJECT/n).read_bytes(); need(same==stated['byte_equal_to_current'],f'wrong variant status {n}')
            if not same:
                differs.add(n)
                need(raw==(PROJECT/'archiv/abweichend'/n).read_bytes(),f'separated variant digest mismatch {n}')
        need(differs==set(arch['variant_files'])==lean_tree(PROJECT/'archiv/abweichend',set()),'variant inventory incomplete')
    proof_dir=ROOT/'evidence/mathverify-20261203'
    result=None
    if proof_dir.is_dir() or args.require_replay:
        result=verify_replay(files,arch,proof_dir)
    print('MATHVERIFY_SNAPSHOT_OK', len(current), 'Lean files;', sum(n.endswith('.lean') for n in arch['members']), 'historical ZIP Lean files;', len(differs),'byte-distinct archived variants;', 'live_source_checked='+str(bool(args.check_source)), 'replay='+str(result))


if __name__=='__main__':
    main()
