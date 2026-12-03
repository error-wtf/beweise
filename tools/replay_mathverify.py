#!/usr/bin/env python3
"""Fresh Mathverify module builds and kernel declarations, with networkless Linux sandbox."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import re
from runpy import run_path
import shutil
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT/'projekte/mathverify'
mask = run_path(str(ROOT/'tools/build_catalogue.py'))['mask']
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
EXTERNAL = {'Lean', 'Mathlib', 'Init', 'Std'}
AUDIT = '''import @MODULE@
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `@MODULE@ | throwError "audited module missing"
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if env.getModuleIdxFor? n == some idx then
      match ci with
      | .thmInfo _ =>
        let ty ← liftTermElabM (Meta.ppExpr ci.type)
        let row := Json.mkObj [("name", toJson (toString n)), ("type", toJson (toString ty)),
          ("axioms", toJson ((← Lean.collectAxioms n).map toString))]
        logInfo m!"MV_ROW {row.compress}"
        count := count + 1
      | .axiomInfo _ => logInfo m!"MV_DECLARED_AXIOM {(toJson (toString n)).compress}"
      | _ => pure ()
  logInfo m!"MV_END {count}"
'''


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', type=Path, required=True, help='existing checkouts and oleans matching lake-manifest.json')
    parser.add_argument('--toolchain', type=Path, required=True, help='installed Lean toolchain root matching lean-toolchain')
    parser.add_argument('--out', type=Path, required=True, help='new evidence directory')
    parser.add_argument('--jobs', type=int, default=3, help='parallel workers, 1..4')
    args=parser.parse_args()
    need(1<=args.jobs<=4,'jobs outside supported range')
    toolchain=args.toolchain.resolve()
    packages_dir=args.packages.resolve()
    packages=json.loads((PROJECT/'lake-manifest.json').read_text())['packages']
    allowed_names=[]
    for pkg in packages:
        key=pkg['name']; pc=(packages_dir/key).resolve()
        head=sp.check_output(['git','-c',f'safe.directory={pc}','-C',str(pc),'rev-parse','HEAD'],text=True).strip()
        need(head==pkg['rev'], f'dependency pin mismatch {key}')
        cache=pc/'.lake/build/lib/lean'
        if cache.is_dir(): allowed_names.append((key,cache))
    need(any(k=='mathlib' and (p/'Mathlib.olean').is_file() for k,p in allowed_names),'Mathlib.olean missing')
    sources={str(Path(*Path(n).with_suffix('').parts)).replace('/','.'):PROJECT/n
             for n,r in json.loads((PROJECT/'PROVENIENZ.json').read_text())['files'].items() if r['kind']=='lean'}
    original='ArchiveVariant.SszItem9Unterbestimmung'
    sources[original]=PROJECT/'archiv/abweichend/Mathverify/SszItem9Unterbestimmung.lean'
    imports_pattern=re.compile(r'^(?:(?:public|private|meta) )?import (?:all )?([\w.]+)',re.M)
    local={}
    for mod,p in sources.items():
        imports=imports_pattern.findall(mask(p.read_text()))
        need(all(dep in sources or dep.split('.')[0] in EXTERNAL for dep in imports),f'unresolved direct imports in {mod}')
        local[mod]=set(imports)&sources.keys()
    args.out.mkdir(parents=True,exist_ok=False)
    log_path=args.out/'logs'; log_path.mkdir(); statements_path=args.out/'declarations'; statements_path.mkdir()
    records={}
    receipt={'stages':records,'archive_variant':original,'library_rebuilt':False,'sandbox':'bwrap, separate PID/network, host system and package caches read-only',
             'package_revisions':{p['name']:p['rev'] for p in packages},'lake_manifest_sha256':digest(PROJECT/'lake-manifest.json')}
    with tempfile.TemporaryDirectory(prefix='mathverify-build-') as td:
        work=Path(td)
        cmd=['bwrap','--die-with-parent','--unshare-net','--unshare-pid','--ro-bind','/usr','/usr','--ro-bind','/lib','/lib','--ro-bind','/lib64','/lib64',
             '--ro-bind',str(toolchain),'/toolchain','--bind',str(work),'/work','--dev','/dev','--proc','/proc','--tmpfs','/tmp','--chdir','/work','--clearenv',
             '--setenv','HOME','/tmp','--setenv','PATH','/toolchain/bin:/usr/bin','--setenv','LANG','C.UTF-8']
        for name, cache in allowed_names:
            cmd+=['--ro-bind',str(cache),'/deps/'+name]
        cmd+=['--setenv','LEAN_PATH',':'.join(['/work',*('/deps/'+n for n,_ in allowed_names)]),'/toolchain/bin/lean']
        version=sp.check_output([*cmd,'--version'],text=True,timeout=10).strip()
        pin=(PROJECT/'lean-toolchain').read_text().strip().split(':v',1)[1]
        need(f'version {pin},' in version,'toolchain version mismatch')
        receipt['lean']=version
        for mod,p in sources.items():
            target=work/Path(*mod.split('.')).with_suffix('.lean')
            target.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(p,target)
            need(digest(target)==digest(p),f'bad source copy: {mod}')

        def run(mod,label,*xs):
            try:
                proc=sp.run([*cmd,'-j1',*map(str,xs)],stdout=sp.PIPE,stderr=sp.STDOUT,timeout=180)
                rc,raw=proc.returncode,proc.stdout
            except sp.TimeoutExpired as ex:
                rc,raw=124,ex.output or b''
            log=log_path/f'{mod}.{label}.log'; log.write_bytes(raw)
            return rc,raw.decode(errors='replace'),digest(log)

        def compile_one(mod):
            path=Path(*mod.split('.')).with_suffix('.lean')
            artifact=path.with_suffix('.olean')
            status,raw,log_hash=run(mod,'build','-o',artifact,path)
            row={'source':str(sources[mod].relative_to(PROJECT)), 'source_sha256':digest(work/path),'local_imports':sorted(local[mod]),
                 'build_exit':status,'build_log_sha256':log_hash,'warnings':len(re.findall(r':\d+:\d+: warning(?:\([^\n]*?\))?:',raw)), 'olean_produced':(work/artifact).is_file()}
            if status!=0 or not row['olean_produced']:
                row['verdict']='BUILD_TIMEOUT' if status==124 else ('ELABORATION_FAILED' if status==1 and re.search(r':\d+:\d+: error',raw) else 'BUILD_INFRA_FAILED')
                return row
            probe=f'Audit_{mod.replace(".","_")}.lean'
            (work/probe).write_text(AUDIT.replace('@MODULE@',mod))
            audit_rc,text,audit_hash=run(mod,'audit','-DwarningAsError=true',probe)
            # CLI diagnostics may be rendered with or without a source-position prefix.
            messages=[re.sub(r'^.+?:\d+:\d+: info: ', '', line, count=1) for line in text.splitlines()]
            data=[json.loads(line.removeprefix('MV_ROW ')) for line in messages if line.startswith('MV_ROW ')]
            axioms=[json.loads(line.removeprefix('MV_DECLARED_AXIOM ')) for line in messages if line.startswith('MV_DECLARED_AXIOM ')]
            markers=[m[1] for line in messages if (m:=re.fullmatch(r'MV_END (\d+)', line))]
            row.update(audit_exit=audit_rc,audit_log_sha256=audit_hash,theorems=len(data),declared_axioms=axioms)
            if audit_rc!=0 or markers!=[str(len(data))] or len({d['name'] for d in data})!=len(data):
                row['verdict']='AUDIT_FAILED'; return row
            data.sort(key=lambda d:d['name'])
            report=statements_path/f'{mod}.json'; report.write_text(json.dumps(data,ensure_ascii=False,indent=2)+'\n')
            bad=sorted(set().union(*(d['axioms'] for d in data))-ALLOW)
            row.update(forbidden_axioms=bad,declarations_sha256=digest(report))
            controlled=(mod=='Mathverify.GoalTest' and not axioms and bad==['sorryAx'] and
                        any(d['name']=='huir_sorry_test' and 'sorryAx' in d['axioms'] for d in data) and
                        any(d['name']=='huir_add_comm_test' and not set(d['axioms'])-ALLOW for d in data))
            row['verdict']='NEGATIVE_CONTROL_OK' if controlled else ('AXIOMS_OUTSIDE_POLICY' if bad or axioms else 'BUILT_AND_AUDITED')
            return row

        try:
            with ThreadPoolExecutor(max_workers=args.jobs) as pool:
                while records.keys()!=sources.keys():
                    ready=[n for n in sorted(sources) if n not in records and local[n]<=records.keys()]
                    need(ready,'dependency cycle')
                    runnable=[]
                    for mod in ready:
                        if any(not records[d]['olean_produced'] for d in local[mod]):
                            records[mod]={'source':str(sources[mod].relative_to(PROJECT)),'source_sha256':digest(sources[mod]),
                                          'local_imports':sorted(local[mod]),'verdict':'DEPENDENCY_FAILED','olean_produced':False}
                        else:
                            runnable.append(mod)
                    for mod,result in zip(runnable,pool.map(compile_one,runnable)):
                        records[mod]=result
                        print(mod,result['verdict'],result.get('theorems',0),flush=True)
        finally:
            (args.out/'receipt.json').write_text(json.dumps(receipt,ensure_ascii=False,indent=2)+'\n')
    need(records.keys()==sources.keys(),'incomplete replay')
    need(records['Mathverify.GoalTest']['verdict']=='NEGATIVE_CONTROL_OK','negative control failed')
    need(not any(r['verdict'] in {'AUDIT_FAILED','BUILD_TIMEOUT','BUILD_INFRA_FAILED','AXIOMS_OUTSIDE_POLICY'} for r in records.values()),'environment, audit or axiom gate failure')
    print('MATHVERIFY_REPLAY_CLASSIFIED',len(records),'source failures',sum(r['verdict']=='ELABORATION_FAILED' for r in records.values()),flush=True)


if __name__=='__main__':
    main()
