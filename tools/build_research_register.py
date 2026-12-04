"""Generate and verify the research-branch module register (forschung/REGISTER.md) from the Nanoda receipt.

Sources of truth: forschung/belege/nanoda.json (written by forschung/replay.py: one row per module with the
SHA-256 of the replayed source and the exported declaration names) and the module lists inside forschung/replay.py.
Without --check the register is written (after all verifications pass). With --check nothing is written and any
drift fails the release gate: a source whose bytes no longer match the receipt, a module listed in the replay but
missing from the receipt (or vice versa), a stale count marker in forschung/PRUEFSTAND.md, or a register page that
differs from the regenerated one. No Lean build happens here; the register reports what the receipt certifies.
"""
import argparse
import hashlib
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RECEIPT = ROOT / 'forschung/belege/nanoda.json'
REPLAY = ROOT / 'forschung/replay.py'
OUTPUT = ROOT / 'forschung/REGISTER.md'
STATUS = ROOT / 'forschung/PRUEFSTAND.md'
MARKER = re.compile(r'<!--\s*research-register:\s*modules=(\d+)\s+declarations=(\d+)\s*-->')
LIST = re.compile(r"\b(rh|ss)/\(s\+'\.lean'\)\s+for\s+s\s+in\s*\(([^)]*)\)")


def need(ok, reason):
    if not ok:
        raise SystemExit('RESEARCH_REGISTER_FAIL ' + reason)


def load_receipt(path=RECEIPT):
    rows = json.loads(Path(path).read_text(encoding='utf-8'))
    need(isinstance(rows, list) and rows, 'receipt must be a non-empty list')
    for row in rows:
        need({'module', 'source_sha256', 'declarations'} <= set(row), 'receipt row lacks fields: ' + str(row)[:80])
        need(len(row['source_sha256']) == 64, 'receipt hash must be 64 hex characters: ' + row['module'])
    names = [row['module'] for row in rows]
    need(len(set(names)) == len(names), 'duplicate module in receipt')
    return rows


def modules_from_replay(text):
    """Return {module: line} from the two tuple lists in forschung/replay.py ('rh' → RH, 'ss' → SSZ)."""
    found = {}
    for line, body in LIST.findall(text):
        for name in re.findall(r"'([^']+)'", body):
            need(name not in found, 'module listed twice in replay.py: ' + name)
            found[name] = {'rh': 'RH', 'ss': 'SSZ'}[line]
    need(found, 'no module lists found in replay.py')
    return found


def source_path(module, root=ROOT):
    hits = sorted((root / 'forschung').rglob(module + '.lean'))
    need(len(hits) == 1, f'expected exactly one source file for {module}, found {len(hits)}')
    return hits[0]


def verify_sources(rows, root=ROOT):
    """Every receipt hash must equal the SHA-256 of the module source in the working tree."""
    for row in rows:
        path = source_path(row['module'], root)
        digest = hashlib.sha256(path.read_bytes()).hexdigest()
        need(digest == row['source_sha256'], 'source bytes differ from receipt: ' + row['module'])


def verify_lists(rows, listed):
    in_receipt = {row['module'] for row in rows}
    missing = sorted(set(listed) - in_receipt)
    extra = sorted(in_receipt - set(listed))
    need(not missing and not extra, f'replay/receipt drift: missing from receipt {missing}, not in replay {extra}')


def verify_marker(rows, text=None):
    text = STATUS.read_text(encoding='utf-8') if text is None else text
    found = MARKER.search(text)
    need(found is not None, 'count marker missing in PRUEFSTAND.md')
    assert found is not None
    modules, declarations = len(rows), sum(len(row['declarations']) for row in rows)
    need((int(found.group(1)), int(found.group(2))) == (modules, declarations),
         f'count marker {found.group(1)}/{found.group(2)} differs from receipt {modules}/{declarations}')


def render(rows, listed):
    modules, declarations = len(rows), sum(len(row['declarations']) for row in rows)
    lines = [
        '# Register der Forschungsmodule (Forschungszweig)',
        '',
        'Generiert aus der Nanoda-Quittung [belege/nanoda.json](belege/nanoda.json) und der Modulliste in '
        '[replay.py](replay.py) durch `tools/build_research_register.py`; `--check` läuft im Release-Tor '
        '(`tools/check_release.py`) und vergleicht Quellhashes, Modullisten und die Zählung in '
        '[PRUEFSTAND.md](PRUEFSTAND.md) gegen diese Seite. Keine handgeschriebene Einordnung.',
        '',
        f'Stand der Quittung: {modules} Module, {declarations} exportierte Deklarationen. Axiome: nur '
        '`propext`, `Classical.choice`, `Quot.sound` (Nanoda-Konfiguration der Quittung, '
        '`unpermitted_axiom_hard_error`). Die Hashes sind die der replizierten Dateien. Fachliche Einordnung, '
        'Grenzen und Korrekturen: [PRUEFSTAND.md](PRUEFSTAND.md) und [belege/kontrollen.txt](belege/kontrollen.txt).',
        '', '| Linie | Modul | Quelle | Deklarationen | SHA-256 der Quelle |', '|---|---|---|---:|---|',
    ]
    for row in sorted(rows, key=lambda r: (listed.get(r['module'], 'ZZ'), r['module'])):
        path = source_path(row['module']).relative_to(ROOT / 'forschung').as_posix()
        lines.append(f"| {listed.get(row['module'], '?')} | `{row['module']}` | `{path}` | "
                     f"{len(row['declarations'])} | `{row['source_sha256']}` |")
    lines.append('')
    return '\n'.join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--check', action='store_true', help='fail if the register is stale or any binding drifted')
    args = parser.parse_args()
    rows = load_receipt()
    listed = modules_from_replay(REPLAY.read_text(encoding='utf-8'))
    verify_sources(rows)
    verify_lists(rows, listed)
    verify_marker(rows)
    content = render(rows, listed)
    if args.check:
        need(OUTPUT.exists() and OUTPUT.read_text(encoding='utf-8') == content, 'register page is stale')
        print(f'RESEARCH_REGISTER_OK {len(rows)} modules; {sum(len(r["declarations"]) for r in rows)} declarations; '
              'source hashes, replay lists and count marker consistent')
    else:
        OUTPUT.write_text(content, encoding='utf-8')
        print(f'wrote {OUTPUT.relative_to(ROOT).as_posix()} ({len(rows)} modules)')


if __name__ == '__main__':
    sys.exit(main())
