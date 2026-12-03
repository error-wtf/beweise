#!/usr/bin/env python3
"""Replay the archived SSZ Portal V2 modules using the pinned local Mathlib cache."""
import argparse
import json
from pathlib import Path
from runpy import run_path
import shutil
import subprocess as sp

ROOT=Path(__file__).resolve().parents[1]
v=run_path(str(ROOT/'tools/verify_ssz.py'))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--packages',required=True,type=Path,help='directory containing pinned Lake package checkouts and caches')
    p.add_argument('--lean',required=True,type=Path,help='absolute path to the Lean 4.35.0-rc4 binary')
    p.add_argument('--out',required=True,type=Path,help='new output directory')
    p.add_argument('--through',choices=v['MODULES'],help='replay only the prefix through this stage, not a full receipt')
    args=p.parse_args()
    expected=v['verify_portal']()
    lean=args.lean.resolve(strict=True)
    toolchain=sp.check_output([lean,'--version'],text=True).strip()
    if toolchain!=v['load'](v['PORTAL']/'receipt.json')['toolchain']:
        p.error('versions differ from the recorded Lean binary')
    pins={q['name']:q['rev'] for q in v['load'](ROOT/'projekte/mathverify/lake-manifest.json')['packages']}
    libs=[]
    for name,pin in pins.items():
        d=(args.packages/name).resolve(strict=True)
        head=sp.check_output(['git','-c',f'safe.directory={d}','-C',d,'rev-parse','HEAD'],text=True).strip()
        if head!=pin:
            p.error(f'{name} does not match the recorded revision')
        cache=d/'.lake/build/lib/lean'
        if cache.is_dir(): libs.append(str(cache))
    if shutil.which('bwrap') is None:
        p.error('bubblewrap (bwrap) is required')
    out=args.out.resolve(); out.mkdir(parents=True,exist_ok=False)
    logs=out/'logs'; logs.mkdir(); build=out/'build'; build.mkdir(); stages={}
    modules=v['MODULES'] if not args.through else v['MODULES'][:v['MODULES'].index(args.through)+1]
    for m in modules:
        shutil.copyfile(v['PROJECT']/f'{m}.lean',build/f'{m}.lean')
    for m in modules:
        res=sp.run(['bwrap','--ro-bind','/','/','--dev','/dev','--proc','/proc','--unshare-net',
                    '--unshare-pid','--die-with-parent','--bind',str(build),str(build),'--chdir',str(build),
                    '--clearenv','--setenv','LEAN_PATH',':'.join([str(build),*libs]),'--',str(lean),
                    '-DwarningAsError=true','-R',str(build),'-o',f'{m}.olean',f'{m}.lean'],capture_output=True,timeout=160)
        log=logs/f'{m}.log'; log.write_bytes(res.stdout+res.stderr)
        axioms={name:[x.strip() for x in raw.split(',') if x.strip()] for name,raw in v['AX'].findall(log.read_text())}
        h=v['sha'](build/f'{m}.lean')
        if res.returncode or not (build/f'{m}.olean').is_file():
            raise SystemExit(f'SSZ build failed for {m}: exit={res.returncode}; see {log}')
        if h!=expected[m]['source_sha256'] or axioms!=expected[m]['axioms']:
            raise SystemExit(f'SSZ source/axiom comparison failed for {m}; see {log}')
        stages[m]=dict(source_sha256=h, log_sha256=v['sha'](log), exit_code=res.returncode, axioms=axioms)
        print(m,len(axioms),flush=True)
    (out/'receipt.json').write_text(json.dumps(dict(toolchain=toolchain,package_revisions=pins,library_rebuilt=False,
        warning_as_error=True,sandbox='bwrap, fresh local oleans, unshare-net',stages=stages),indent=2)+'\n')
    print('SSZ_PORTAL_FRESH_OK' if modules==v['MODULES'] else 'SSZ_PORTAL_PREFIX_OK',
          len(stages),sum(len(s['axioms']) for s in stages.values()))


if __name__=='__main__': main()
