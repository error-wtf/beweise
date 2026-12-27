"""Run with the compiled modules on LEAN_PATH. Only theorems are exported."""
import hashlib, json, re, subprocess as sp, tempfile, sys
from pathlib import Path
here = Path(__file__).resolve().parent
v5 = '--v5' in sys.argv
folder = here.parent/'rh-green-v5' if v5 else here
names = re.findall(r'^#check (\S+)', (folder/('CheckV5.lean' if v5 else 'CheckB12.lean')).read_text(), re.M)
if not v5:
    names = [x for x in names if x.split('.')[-1] not in {'step','moment','term','poly'}]
if len(set(names)) != len(names) or len(names) != (65 if v5 else 22):
    raise ValueError('scope')
if '--all-v5' in sys.argv:
    if not v5:
        raise ValueError('also pass --v5')
    names = [name for p in sorted(folder.glob('*.lean')) if p.name != 'CheckV5.lean'
             for text in [p.read_text()]
             for ns in re.findall(r'^namespace (.*)', text, re.M)
             for name in [ns+'.'+s for s in re.findall(r'^theorem (\S+)', text, re.M)]]
    if len(set(names)) != 116:
        raise ValueError('V5 theorem count')
mods = ['GreenOrientationNoGo','DoubleExponentialCountermodel','CountermodelSchurPositivity',
        'GaussianCoshCountermodel','FourierPerturbationStability','ArithmeticThetaSeparation'] if v5 else ['PTATGMain']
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
