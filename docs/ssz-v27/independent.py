"""Independent replay of all 34 V27 theorems with the pinned tools."""
from pathlib import Path
import hashlib, re, json, subprocess as sp, tempfile
names = re.findall(r'^#check (\S+)',Path('CheckV27.lean').read_text(),re.M)[:-1]
if len(names)!=34 or len(set(names))!=34:
    raise ValueError('scope')
mods=['V27Plateau','V27Metric','V27History','V27Bounds']
with tempfile.TemporaryDirectory() as d:
    export = Path(d)/'data'
    cfg = Path(d)/'config'
    with export.open('wb') as out:
        sp.run(['leanexport', *mods, '--', *names], check=True, stdout=out)
    cfg.write_text(json.dumps(dict(export_file_path=str(export),
        permitted_axioms=['Classical.choice','Quot.sound','propext'],
        unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True,
        pp_declars=names,pp_to_stdout=True)))
    output = sp.check_output(['nanoda_bin',cfg], text=True)
    found = re.findall(r'^(?:theorem|lemma)\s+([^\s:{]+?)(?:\.\{[^}]*\})?(?=\s|:)',output,re.M)
    if sorted(found) != sorted(names):
        raise ValueError(('mismatch',set(found)^set(names)))
    print(output)
    print('NANODA_OK',len(found),'stdout-sha256',hashlib.sha256(output.encode()).hexdigest())
