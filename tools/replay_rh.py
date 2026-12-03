#!/usr/bin/env python3
"""Rebuild the RH source set with pinned dependency caches and audit axiom receipts."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parents[1]
PROJECT = ROOT / 'eigen/riemann/replay'
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
AXIOM_CONTROL = '''axiom archiveContamination : False
private theorem relay : False := archiveContamination
theorem archiveApex : False := relay
#print axioms archiveApex
'''


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def axioms(text):
    result = {}
    for match in re.finditer(r"^'([^'\n]+)' (?:depends on axioms: \[([^\[\]]*)\]|does not depend on any axioms)$", text, re.M):
        name, values = match.groups()
        require(name not in result, f'duplicate axiom report: {name}')
        values = {a.strip() for a in values.split(',')} if values else set()
        require('' not in values, f'malformed axiom report: {name}')
        result[name] = values
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--packages', type=Path, default=PROJECT/'.lake/packages', help='directory of manifest-pinned Lake package checkouts with cached oleans')
    parser.add_argument('--lean', type=Path, help='absolute path to the pinned Lean executable; default uses elan')
    parser.add_argument('--out', type=Path, required=True, help='new evidence directory; must not exist')
    parser.add_argument('--only', action='append', metavar='MODULE', help='replay this module and its local imports; repeatable')
    args = parser.parse_args()
    pin = (PROJECT/'lean-toolchain').read_text().strip()
    lean = args.lean.resolve() if args.lean else Path(sp.check_output(['elan', 'which', 'lean'], cwd=PROJECT, text=True).strip()).resolve()
    env = os.environ.copy()
    env['PATH'] = str(lean.parent) + os.pathsep + env['PATH']
    version = sp.check_output([lean, '--version'], env=env, text=True).strip()
    require(f'version {pin.split(":v",1)[1]},' in version, f'Lean pin mismatch: {version}')
    packages = json.loads((PROJECT/'lake-manifest.json').read_text())['packages']
    caches, pins = [], {}
    for package in packages:
        p = (args.packages/package['name']).resolve()
        head = sp.check_output(['git', '-c', f'safe.directory={p}', '-C', p, 'rev-parse', 'HEAD'], text=True).strip()
        require(head == package['rev'], f'dependency pin mismatch: {package["name"]}')
        pins[package['name']] = head
        cache = p/'.lake/build/lib/lean'
        if cache.is_dir():
            caches.append(cache)
    require(any((c/'Mathlib.olean').is_file() for c in caches), 'Mathlib.olean missing (run lake exe cache get in the pinned project)')
    sources = {p.stem: p for p in (PROJECT/'src').glob('*.lean')}
    require(bool(sources), 'empty source set')
    targets = sorted(set(args.only or sources))
    require(set(targets) <= sources.keys(), f'unknown targets: {sorted(set(targets)-sources.keys())}')
    args.out.mkdir(parents=True, exist_ok=False)
    records, visiting = {}, set()
    receipt = {'lean': version, 'package_revisions': pins, 'library_rebuilt': False,
               'stages': records, 'negative_control_pass': False, 'requested_targets': targets}
    axiom_line = re.compile(r'^\s*#print axioms\s+(\S+)', re.M)
    imports_pattern = re.compile(r'^(?:public |private )?import (?:all )?([\w.]+)', re.M)

    with tempfile.TemporaryDirectory(prefix='beweise-lean-') as td:
        build = Path(td)
        env['LEAN_PATH'] = os.pathsep.join(map(str, [build, *caches]))

        def compile_one(name, at, control=False):
            local = build/f'{name}.lean'
            if control:
                local.write_text(AXIOM_CONTROL)
            else:
                shutil.copyfile(at, local)
            command = [lean, '-j1', '-DwarningAsError=true', '-o', name + '.olean', local.name]
            proc = sp.run(command, cwd=build, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, timeout=120)
            log = args.out/(name+'.log')
            log.write_bytes(proc.stdout)
            record = {'source_sha256': digest(local), 'exit_code': proc.returncode, 'log_sha256': digest(log)}
            records[name] = record
            require(proc.returncode == 0 and (build/(name+'.olean')).is_file(), f'{name}: compiler failed; see {log}')
            found = axioms(proc.stdout.decode())
            extras = set().union(*found.values()) - ALLOW
            declared = axiom_line.findall(local.read_text())
            record['axioms'] = {n: sorted(a) for n,a in found.items()}
            if control:
                require(extras == {'archiveContamination'} and found.get('archiveApex') == {'archiveContamination'}, 'negative control did not expose transitive axiom')
                receipt['negative_control_pass'] = True
            else:
                require(not extras, f'{name}: forbidden axioms {extras}')
                require(all(any(n == d or n.endswith('.'+d) for n in found) for d in declared), f'{name}: missing requested axiom receipt')
            print(name, 'CONTROL_REJECTS_AXIOM' if control else 'BUILT', len(found), flush=True)

        def visit(name):
            if name in records:
                return
            require(name not in visiting, f'import cycle at {name}')
            visiting.add(name)
            source = sources[name]
            for dep in imports_pattern.findall(source.read_text()):
                if dep in sources:
                    visit(dep)
                else:
                    require(dep.split('.')[0] in {'Lean','Mathlib','Std','Init'}, f'{name}: unresolved local import {dep}')
            compile_one(name, source)
            visiting.remove(name)

        try:
            compile_one('ArchiveAxiomControl', None, control=True)
            for module in targets:
                visit(module)
            if not args.only:
                require(set(records) == set(sources) | {'ArchiveAxiomControl'}, 'incomplete replay')
            print('REPLAY_OK', len(records)-1, sum(len(x['axioms']) for n,x in records.items() if n != 'ArchiveAxiomControl'))
        finally:
            (args.out/'receipt.json').write_text(json.dumps(receipt, ensure_ascii=False, indent=2)+'\n')


if __name__ == '__main__':
    main()
