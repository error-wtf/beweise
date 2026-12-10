#!/usr/bin/env python3
"""One read-only acceptance check for a checkout or git archive (no network or Lean build)."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import os
import re
import subprocess as sp
import sys

ROOT=Path(__file__).resolve().parents[1]
LOCAL_DIRS={'.git','.audit','.lake','__pycache__'}
MANIFEST_LINE=re.compile(r'([0-9a-f]{64})  ([^\\\r\n]+)')


def need(ok,reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def read_manifest(path):
    rows={}
    for number,line in enumerate(path.read_text(encoding='utf-8').splitlines(),1):
        match=MANIFEST_LINE.fullmatch(line)
        need(match is not None, f'invalid manifest row {number}: {path.name}')
        if match is None: raise AssertionError('unreachable')
        h,name=match.groups(); p=PurePosixPath(name)
        need(not p.is_absolute() and p.as_posix()==name and '..' not in p.parts and name not in rows,
             f'unsafe or duplicate manifest entry: {name}')
        rows[name]=h
    need(bool(rows), f'empty manifest: {path.name}')
    return rows


def verify_manifest(root):
    path=root/'SHA256SUMS'; expected=read_manifest(path); files=set()
    for dirname, dirs, names in os.walk(root,followlinks=False):
        dirs[:]=sorted(x for x in dirs if x not in LOCAL_DIRS)
        for entry in dirs:
            need(not (Path(dirname)/entry).is_symlink(),f'symlinked directory: {entry}')
        for name in names:
            f=Path(dirname)/name; r=f.relative_to(root).as_posix()
            if r in {'SHA256SUMS','.git'}:
                continue
            need(f.is_file() and not f.is_symlink(),f'nonregular or symlinked file: {r}')
            files.add(r)
    missing=sorted(expected.keys()-files); extra=sorted(files-expected.keys())
    need(not missing and not extra,f'manifest coverage mismatch: missing={missing[:8]} extra={extra[:8]}')
    for name,h in expected.items():
        need(sha(root/name)==h,f'archive digest mismatch: {name}')
    return len(expected)


def verify_green(root):
    p=root/'evidence/green-separation-20261125'; run=p/'replay-20261203'
    manifest=p/'SHA256SUMS'; entries=read_manifest(manifest)
    for name,h in entries.items():
        need(sha(p/name)==h,f'historical Green source mismatch: {name}')
    r=json.loads((run/'receipt.json').read_text())
    need(r['source_manifest_sha256']==sha(manifest) and r['python_flint']=='0.9.0' and r['precision_bits']==192, 'Green replay input or environment receipt mismatch')
    need(set(r['runs'])=={'gegenprobe','segment'}, 'incomplete Green replay receipt')
    results=[]
    for n,item in sorted(r['runs'].items()):
        script=p/f'{n}.py'; replay=run/f'{n}.log'; original=p/f'{n}.log'
        need(item['exit_code']==0 and item['byte_equal_to_historical_log'] is True and
             sha(script)==item['script_sha256'] and sha(replay)==item['stdout_sha256'] and replay.read_bytes()==original.read_bytes(),
             f'Green witness replay error: {n}')
        results.append(replay.read_bytes())
    need(b''.join(results)==(p/'green-arb-rerun-20261202.log').read_bytes(), 'historical Green rerun does not match preserved component logs')
    need(b'STRICT_SEAM_SEPARATION_COUNTEREXAMPLE' in results[0] and b'min |u_minus-u_plus| >=' in results[1], 'Green witness log marker missing')
    return len(results)


def verify_historical_controls(root):
    base=PurePosixPath('evidence/rh-historische-kontrollen')
    receipt=root/base/'provenienz.json'
    entries={}
    for row in json.loads(receipt.read_text())['files']:
        rel=row['source_relative_to_rh_research']; path=PurePosixPath(rel)
        need(rel not in entries and path.as_posix()==rel and not path.is_absolute()
             and '..' not in path.parts and path.suffix in {'.log','.json'}
             and row['archive_path']==(base/path).as_posix(), f'invalid historical source mapping: {rel}')
        need(row['kind']=='historical_output_not_replayed', f'unexpected historical evidence level: {rel}')
        need(sha(root/base/path)==row['sha256'], f'historical control digest mismatch: {rel}')
        entries[rel]=row['sha256']
    files={p.relative_to(root/base).as_posix() for p in (root/base).rglob('*') if p.is_file() and p!=receipt}
    need(entries and files==entries.keys(), 'historical control inventory mismatch')
    return len(entries)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--local-history',action='store_true',help='also verify the optional local content bank')
    args=p.parse_args()
    n=verify_manifest(ROOT)
    # Berechtigungs-Vorprüfung vor jedem Lauf (Bash): unlesbare Dateien, nicht betretbare Ordner, unerwartete Eigentümer.
    # Fehlen die Bestände (frischer Klon, CI), endet sie mit 2; Probleme vor Ort sind ein Fehler. Fehlt auf einem fremden
    # Rechner auch der Benutzer selbst (kein Home-Verzeichnis), endet sie mit 1, bevor etwas geprüft wird: Dort gibt es
    # keine Bestände; ein vorhandenes Home-Verzeichnis bleibt ein Fehler.
    ziel=re.search(r'^ZIEL=(\w+)',(ROOT/'tools/fix_research_permissions.sh').read_text(encoding='utf-8'),re.M).group(1)
    vor=sp.run(['bash',str(ROOT/'tools/fix_research_permissions.sh'),'--preflight'],cwd=ROOT)
    if not Path('/home',ziel).exists() and vor.returncode==1:
        print(f'permission preflight not applicable on this machine (no home of {ziel}): no local holdings to check')
    else:
        need(vor.returncode in (0,2),f'permission preflight failed with exit code {vor.returncode}')
    green=verify_green(ROOT)
    historical=verify_historical_controls(ROOT)
    checks=(('build_evidence_index.py','--check'),('build_contributions.py','--check'),
            ('build_catalogue.py','--check'),('build_mathverify_catalogue.py','--check'),
            ('build_rh_roadmap.py','--check'),('verify_mathverify.py','--require-replay'),
            ('verify_ssz.py',),('build_ssz_index.py','--check'),
            ('verify_ssz_related.py',),('build_ssz_related_index.py','--check'),
            ('build_research_register.py','--check'),
            ('compare_statements.py','--check'),
            ('verify_versions.py','--check'),('build_source_inventory.py','--check'),('check_coverage.py','--check'),('build_verification.py','--check'),
            ('classify_unverified.py','--check'),('register_originals.py','--check'),('build_toolchain_locks.py','--check'),
            ('build_correction_register.py','--check'),('build_version_graph.py','--check'),
            ('verify_archive.py',*(['--local-history'] if args.local_history else [])))
    for script,*options in checks:
        sp.run([sys.executable,'-IB',str(ROOT/'tools'/script),*options],cwd=ROOT,check=True)
    print(f'RELEASE_ARCHIVE_OK {n} bytes-verified manifest entries; {green} stored Green repro logs; '
          f'{historical} historical controls; {len(checks)} subchecks')


if __name__=='__main__':
    main()
