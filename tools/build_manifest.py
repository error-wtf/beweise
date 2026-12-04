#!/usr/bin/env python3
"""Write SHA256SUMS over the whole tree with the exact walk rules of tools/check_release.py.

The acceptance check (check_release.verify_manifest) demands complete coverage: every regular file except the
manifest itself and the local directories LOCAL_DIRS must be listed with its current digest. This builder walks
the tree with the same exclusions (imported from check_release, so the two cannot diverge), writes the rows
C-sorted as `<sha256>  <path>` and reads the result back through verify_manifest. It never deletes or rewrites
any other file. Run it last, after all other edits, from the intended file set; then run check_release.py.
"""
import hashlib
import importlib.util
import os
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('check_release', ROOT / 'tools/check_release.py')
assert spec is not None and spec.loader is not None
check_release = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check_release)
LOCAL_DIRS = check_release.LOCAL_DIRS


def digest(path):
    with path.open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def collect(root):
    rows = {}
    for dirname, dirs, names in os.walk(root, followlinks=False):
        dirs[:] = sorted(x for x in dirs if x not in LOCAL_DIRS)
        for entry in dirs:
            if (Path(dirname) / entry).is_symlink():
                raise SystemExit('MANIFEST_FAIL symlinked directory: ' + entry)
        for name in names:
            file = Path(dirname) / name
            relative = file.relative_to(root).as_posix()
            if relative in {'SHA256SUMS', '.git'}:
                continue
            if not file.is_file() or file.is_symlink():
                raise SystemExit('MANIFEST_FAIL nonregular or symlinked file: ' + relative)
            rows[relative] = digest(file)
    if not rows:
        raise SystemExit('MANIFEST_FAIL empty tree')
    return rows


def main():
    rows = collect(ROOT)
    manifest = ROOT / 'SHA256SUMS'
    manifest.write_text(''.join(f'{rows[name]}  {name}\n' for name in sorted(rows)), encoding='utf-8')
    count = check_release.verify_manifest(ROOT)
    print(f'MANIFEST_WRITTEN {count} entries; verify_manifest read-back OK')
    return 0


if __name__ == '__main__':
    sys.exit(main())
