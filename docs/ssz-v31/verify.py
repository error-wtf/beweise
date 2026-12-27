"""Rebuild V31 and its local imports, optionally reusing historical modules."""
from pathlib import Path
import os, subprocess as sp, sys, tempfile, hashlib
here = Path(__file__).resolve().parent
os.chdir(here)
sys.path.insert(0,str(here.parent/'ssz-v27'))
from sources import roots, sources, visit, repo
roots[:0]=[here,here.parent/'ssz-v30',here.parent/'ssz-v29',here.parent/'ssz-v28']
sources.clear()
visit('CheckV31')
manifest=''.join(f'{hashlib.sha256(path.read_bytes()).hexdigest()} {mod} {path.relative_to(repo)}\n'
                 for mod,path in sources.items())
if sys.argv[1:]==['--list']:
    print(manifest,end='')
    sys.exit()
if manifest!=Path('SOURCES.txt').read_text():
    raise ValueError('dependency drift')
sp.run(['sha256sum','-c','INPUTS.sha256'],check=True)
with tempfile.TemporaryDirectory() as td:
    cache=os.environ.get('SSZ_BUILD')
    os.environ['LEAN_PATH']=os.pathsep.join([td]+([cache] if cache else [])+[os.environ['LEAN_PATH']])
    for m,path in sources.items():
        dest=Path(m.replace('.','/')+'.lean')
        new=m.startswith(('V27','V28','V29','V30','V31','CheckV31'))
        if cache and not new and (Path(cache)/dest.with_suffix('.olean')).is_file():
            print('cache',m)
            continue
        file=Path(td)/dest
        file.parent.mkdir(parents=True,exist_ok=True)
        file.write_bytes(path.read_bytes())
        out=sp.check_output(['lean',*(['-DwarningAsError=true'] if new else []),
            '--root='+td,'-o',file.with_suffix('.olean'),file],text=True)
        if m=='CheckV31':
            if out!=Path('lean.txt').read_text() or out.count('depends on axioms:')!=52 or 'sorryAx' in out:
                raise ValueError('type or axiom drift')
        elif new:
            sp.run(['leanchecker',m],check=True)
            print('kernel',m)
    for n,body in enumerate(['example (p : Parameters) (u : QuarticDomain p) (Q : ℝ) (h : 0 < Q) : quarticInfimum p Q ≤ field p u := general_recovery p u h',
        'example (A B : ℝ) : A = B := virial_balance (A:=A) (B:=B)',
        'example {Z : ℝ → ℝ} (h : Radial Z) : (1:ℝ) ≤ radialEnergy 1 1 Z := radial_lower h one_pos one_pos']):
        f=Path(td)/'Negative.lean'
        f.write_text('import V31Criterion\nopen MeasureTheory SSZ.M1 SSZ.V31 SSZPaper.Korrektur.Analytic\n'+body)
        r=sp.run(['lean','--root='+td,f],capture_output=True,text=True)
        if not r.returncode or 'type mismatch' not in r.stdout.lower(): raise ValueError(r.stdout)
        print('negative',n,'rejected')
    out=sp.check_output([sys.executable,'-IB','independent.py'],text=True)
    if 'NANODA_OK 52 ' not in out: raise ValueError('missing Nanoda result')
    print(out.splitlines()[-1])
