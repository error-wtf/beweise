"""Resolve all local Lean imports without substituting historical SSZ modules."""
from pathlib import Path
import re,hashlib
here=Path(__file__).resolve().parent
repo=here.parents[1]
research=repo/'forschung'
ssz=research/'ssz'
dossier=research/'abdeckung/dossiers/beweisversuche'
roots=[here,ssz/'gesamtmanuskript',ssz/'carmen-core',ssz/'phasemodelle/v25',
       research/'fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur',dossier/'M0',dossier/'V26_SagnacClosure']
def resolve(mod):
    path=mod.replace('.','/')+'.lean'
    options=[root/path for root in roots if (root/path).is_file()]
    if len(options)!=1: raise ValueError((mod,options))
    return options[0]
sources={}
def visit(mod):
    if mod in sources or mod.split('.')[0] in ('Mathlib','Lean','Std','Init'): return
    path=resolve(mod)
    for dep in re.findall(r'^import\s+([\w.]+)',path.read_text(),re.M):
        visit(dep)
    sources[mod]=path
visit('CheckV27')
if __name__=='__main__':
    for mod,path in sources.items():
        print(hashlib.sha256(path.read_bytes()).hexdigest(),mod,path.relative_to(repo))
