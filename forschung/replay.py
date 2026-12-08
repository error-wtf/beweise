"""Replay the new Lean modules, exporting exactly the designated declarations to Nanoda.
Usage: python3 replay.py --bin /path/to/toolchain/bin --packages /path/to/.lake/packages --out NEW_DIR
"""
import argparse, hashlib, json, os, re, shutil, subprocess
from pathlib import Path

def main():
 p=argparse.ArgumentParser(description=__doc__)
 for k in ('bin','packages','out'): p.add_argument('--'+k,type=Path,required=True)
 a=p.parse_args(); tools=a.bin.resolve(); dest=a.out.resolve(); deps=sorted(a.packages.resolve().glob('*/.lake/build/lib/lean'))
 if not deps: raise ValueError('no compiled dependency directories')
 dest.mkdir(mode=0o700,parents=True,exist_ok=False)
 here=Path(__file__).resolve().parent; rh=here/'riemann/prim-inversion'; ss=here/'ssz/traversal-uhr'
 sources=list((here.parent/'eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249').glob('ReferenceQuantumWalk.lean'))
 if len(sources)!=1: raise ValueError('reference coin missing')
 sources += [rh/(s+'.lean') for s in ('Exclusion','PrimeCoefficient','Rectangle','Transport','EulerTransfer','SquarefreeSupport','GcdSplit','GcdRearrange','MuMuCoefficients','ResidualFactor','VaughanIdentity','ParityIndicator','Multilinear')]+[ss/(s+'.lean') for s in ('TraversalClock','FourierCoin','BandLimit','MovingSource','FirstOrderCone','SecondOrderCone','SagnacFactorization','TwoComponentTransfer','InnerOuterSegmentation','FiniteTraversalClock','MixedStateClock','SegmentationInertia','ComovingPhaseAndSymmetry')]
 env=dict(os.environ,PATH=str(tools)+os.pathsep+os.environ['PATH'],LEAN_PATH=os.pathsep.join(map(str,[dest,*deps])))
 def run(args,**kw): return subprocess.run(args,cwd=dest,env=env,check=True,**kw)
 rows=[]
 for idx,src in enumerate(sources):
  stem=src.stem; shutil.copyfile(src,dest/src.name)
  names=re.findall(r'^#print axioms (\S+)',src.read_text(),re.M)
  comp=run([tools/'lean','-R','.','-o',stem+'.olean',src.name],capture_output=True,text=True)
  (dest/(stem+'.compile.log')).write_text(comp.stdout+comp.stderr)
  if idx==0: continue
  if not names or 'sorryAx' in comp.stdout or not all(n in comp.stdout for n in names): raise ValueError('incomplete compilation: '+stem)
  export=dest/(stem+'.ndjson'); cfg=dest/(stem+'.json')
  with export.open('w') as f: run([tools/'leanexport',stem,'--',*names],stdout=f)
  cfg.write_text(json.dumps(dict(export_file_path=str(export),permitted_axioms=['propext','Classical.choice','Quot.sound'],unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,pp_declars=names,pp_to_stdout=True)))
  with (dest/(stem+'.nano.log')).open('w') as f: run([tools/'nanoda_bin',cfg],stdout=f)
  rows.append(dict(module=stem,source_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),declarations=names,export_bytes=export.stat().st_size)); print('NANODA PASS',stem,len(names),flush=True)
 (dest/'receipt.json').write_text(json.dumps(rows,indent=2)+'\n')
if __name__=='__main__':main()
