"""Check public PDF coverage, file integrity and README links without a PDF parser."""
import hashlib
import json
from pathlib import Path

root = Path(__file__).resolve().parents[1] / 'docs/pdf'
rows = json.loads((root/'katalog.json').read_text(encoding='utf-8'))
index = (root/'README.md').read_text(encoding='utf-8')
paths = {p.relative_to(root).as_posix() for p in root.rglob('*.pdf')}
if paths != {row['file'] for row in rows} or len(paths) != len(rows):
    raise ValueError('catalog coverage')
if len({row['sha256'] for row in rows}) != len(rows):
    raise ValueError('duplicate document')
for row in rows:
    path = root / row['file']
    data = path.read_bytes()
    if not data.startswith(b'%PDF-') or hashlib.sha256(data).hexdigest() != row['sha256']:
        raise ValueError(path)
    if f"]({row['file']})" not in index or row['pages'] < 1:
        raise ValueError(row['file'])
print('PDF_OK', len(rows), 'files, declared pages', sum(row['pages'] for row in rows))
