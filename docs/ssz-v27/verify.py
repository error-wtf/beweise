"""Rebuild from source or use explicitly supplied historical Mathlib-compatible cache."""
from sources import here,sources,repo
import os,subprocess as sp,tempfile,sys,re,hashlib
from pathlib import Path
os.chdir(here)
def run(*cmd,**kw):
    return sp.run(cmd,check=True,text=True,**kw)
def capture(*cmd):
    return run(*cmd,stdout=sp.PIPE).stdout
run('sha256sum','-c','INPUTS.sha256')
if capture(sys.executable,'-B','sources.py')!=Path('SOURCES.txt').read_text():
    raise ValueError('source dependency change')
if capture(sys.executable,'-B','checks.py')!=Path('controls.txt').read_text():
    raise ValueError('interval or mutation result changed')
with tempfile.TemporaryDirectory() as td:
    cache=os.environ.get('SSZ_BUILD')
    os.environ['LEAN_PATH']=os.pathsep.join([td]+([cache] if cache else [])+[os.environ['LEAN_PATH']])
    for m,path in sources.items():
        dest=Path(m.replace('.','/')+'.lean')
        if cache and (Path(cache)/dest.with_suffix('.olean')).is_file() and not m.startswith(('V27','CheckV27')):
            print('cache',m)
            continue
        file=Path(td)/dest
        file.parent.mkdir(parents=True,exist_ok=True)
        file.write_bytes(path.read_bytes())
        opts=['-DwarningAsError=true'] if m.startswith(('V27','CheckV27')) else []
        out=capture('lean',*opts,'--root='+td,'-o',file.with_suffix('.olean'),file)
        if m=='CheckV27':
            if out!=Path('lean.txt').read_text():raise ValueError('type or axiom difference')
            if out.count('depends on axioms:')!=35 or 'sorryAx' in out:raise ValueError('axiom coverage')
        if m.startswith('V27'):
            run('leanchecker',m)
            print('kernel',m,flush=True)
    for n,body in enumerate(['import V27History\nopen SSZPaper.Analytic\nexample : ∀ p : Parameters, QuarticPositiveInfimumTarget p := quartic_positive_infimum_refuted',
      'import V27Targets\nimport V27History\nopen SSZPaper.Analytic\nexample : ∀ p : Parameters, UnboundedGravityCollapseTarget p := SSZPaper.Korrektur.Analytic.unbounded_gravity_collapse_closed']):
        f=Path(td)/'Negative.lean'
        f.write_text(body)
        r=sp.run(['lean','--root='+td,f],capture_output=True,text=True)
        if r.returncode==0 or 'type mismatch' not in r.stdout.lower(): raise ValueError(r.stdout)
        print('negative',n,'rejected')
    out=capture(sys.executable,'-IB','independent.py')
    if 'NANODA_OK 34 ' not in out:raise ValueError('missing Nanoda result')
    print(out.splitlines()[-1])
