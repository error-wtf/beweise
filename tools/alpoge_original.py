#!/usr/bin/env python3
"""Obtain or verify Alpöge's first-release archive without executing its contents."""
import argparse
import gzip
import hashlib
import io
from pathlib import Path, PurePosixPath
import shutil
import tarfile
from urllib.request import urlopen

SHA = '9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc'
BYTES = 239275554
NLEAN = 175187


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def verify(path):
    require(path.stat().st_size == BYTES, 'archive size mismatch')
    with path.open('rb') as f:
        require(hashlib.file_digest(f, 'sha256').hexdigest() == SHA, 'archive SHA-256 mismatch')


def download(path):
    partial = path.with_name(path.name + '.partial')
    require(not path.exists(), 'destination already exists; use index/verify')
    with partial.open('xb') as f:
        for part in range(1, 15):
            with urlopen(f'https://alpo.ge/lean.tar.gz.part{part:02d}', timeout=120) as data:
                require(data.geturl().startswith('https://alpo.ge/'), 'unexpected source host')
                shutil.copyfileobj(data, f, length=1024**2)
                require(f.tell() <= BYTES, 'download exceeds expected length')
    verify(partial)
    partial.rename(path)


def index(path, output):
    verify(path)
    seen, modules, rows = set(), 0, []
    with tarfile.open(path, 'r|gz') as archive:
        for entry in archive:
            name = PurePosixPath(entry.name)
            require(not name.is_absolute() and '..' not in name.parts and name.parts[0] == 'lean', 'unsafe archive path')
            if entry.isdir():
                continue
            require(entry.isfile() and entry.name not in seen and not any(c in entry.name for c in '\t\r\n'), 'unexpected archive member')
            seen.add(entry.name)
            stream = archive.extractfile(entry)
            if stream is None:
                raise ValueError(f'unreadable member: {entry.name}')
            with stream:
                raw = stream.read()
            require(len(raw) == entry.size, 'archive member length mismatch')
            lines = raw.count(b'\n')
            if raw and not raw.endswith(b'\n'):
                lines += 1
            modules += name.suffix == '.lean'
            rows.append((entry.name, hashlib.sha256(raw).hexdigest(), len(raw), lines, entry.mtime))
    require(modules == NLEAN, 'unexpected number of Lean modules')
    with output.open('xb') as file, gzip.GzipFile(filename='', mode='wb', fileobj=file, mtime=0) as encoded:
        with io.TextIOWrapper(encoded, encoding='utf-8', newline='\n') as text:
            text.write('archive_member\tsha256\tbytes\tlines\ttar_mtime_epoch\n')
            for row in sorted(rows):
                text.write('\t'.join(map(str, row)) + '\n')
    print(f'ORIGINAL_INDEX_OK archive_sha256={SHA} members={len(rows)} lean={modules}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('action', choices=['download','verify','index'])
    parser.add_argument('archive', type=Path)
    parser.add_argument('output', type=Path, nargs='?')
    args = parser.parse_args()
    if args.action == 'download' and args.output is None:
        download(args.archive)
    elif args.action == 'verify' and args.output is None:
        verify(args.archive)
        print(f'ORIGINAL_ARCHIVE_OK sha256={SHA} bytes={BYTES}')
    elif args.action == 'index' and args.output is not None:
        index(args.archive, args.output)
    else:
        parser.error('index needs OUTPUT; download and verify do not accept it')


if __name__ == '__main__':
    main()
