#!/usr/bin/env python3
"""Verify tracked and optional local archive content; no GitHub credentials or Lean execution."""
import argparse
from collections import Counter, defaultdict
import csv
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
from urllib.parse import unquote

ROOT = Path(__file__).resolve().parents[1]
REG = ROOT/'register'
EXTERNAL = ROOT/'third-party/alpoge-sernau-20261125'
ALLOW = {'propext', 'Classical.choice', 'Quot.sound'}
HEX = re.compile(r'[0-9a-f]{64}')


def need(ok, reason):
    if not ok:
        raise ValueError(reason)


def sha(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def load(name):
    return json.loads((REG/name).read_text())


def verify_links(pages):
    count = 0
    graph_doc=ROOT/'docs/RH-FORSCHUNGSINDEX.md'
    graph_anchors={h.lower() for h in re.findall(r'^### ([A-Z0-9-]+)$', graph_doc.read_text(), re.M)}
    for doc in pages:
        for hit in re.finditer(r'\[[^\]\n]+\]\(([^\s)]+)\)', doc.read_text()):
            target = unquote(hit[1]); loc, _, frag = target.partition('#')
            if not loc or '://' in loc or loc.startswith('mailto:'):
                if not loc and frag and doc.name=='RH-FORSCHUNGSINDEX.md':
                    need(frag in graph_anchors, f'unknown research-node anchor: {frag}')
                    count+=1
                continue
            to = (doc.parent/loc).resolve()
            need(to.is_relative_to(ROOT) and to.exists(), f'broken link {target} in {doc.relative_to(ROOT)}')
            if to==graph_doc and frag:
                need(frag in graph_anchors, f'unknown research-node anchor: {frag}')
            if frag.startswith('L') and frag[1:].isdigit():
                need(0 < int(frag[1:]) <= len(to.read_bytes().splitlines()), f'bad source line link {target}')
            count += 1
    return count


def verify_historical(local):
    coverage = load('abdeckung.json')
    classes = defaultdict(set)
    originals = {}
    with gzip.open(REG/'alpoge-original.tsv.gz', 'rt') as f:
        for row in csv.DictReader(f, delimiter='\t'):
            member = row['archive_member']
            need(member not in originals and PurePosixPath(member).parts[0]=='lean' and '..' not in PurePosixPath(member).parts, f'bad original member {member}')
            need(bool(HEX.fullmatch(row['sha256'])) and int(row['bytes']) >= 0 and int(row['lines']) >= 0, f'bad original member data {member}')
            originals[member] = row['sha256']
    need(sum(path.endswith('.lean') for path in originals)==175187 and len(originals)==175190, 'original member totals')
    need(not any(PurePosixPath(p).name.upper().startswith(('LICENSE','NOTICE','COPYING')) for p in originals), 'unexpected original license file')
    digests, counts, found = {}, Counter(), {}
    with (REG/'historische-fundstellen.tsv').open() as f:
        for row in csv.DictReader(f,delimiter='\t'):
            h, s = row['sha256'],row['Archivstatus']; n=int(row['bytes'])
            need(not row['Herkunft_relativ'].startswith('/') and bool(HEX.fullmatch(h)) and n>=0, 'bad history row')
            need(h not in found or found[h]==n,'same digest with different lengths'); found[h]=n
            classes[s].add(h); counts[s]+=1
            for path in filter(None,row['Repo_Dateien_gleicher_Bytes'].split(';')):
                p=(ROOT/path).resolve()
                need(p.is_relative_to(ROOT) and p.is_file(),'remote file location absent')
                if path not in digests: digests[path]=sha(p)
                need(digests[path]==h and p.stat().st_size==n, f'historical path mismatch {path}')
            for path in filter(None,row['Originalarchiv_Member_gleicher_Bytes'].split(';')):
                need(originals.get(path)==h, f'original cross-reference mismatch {path}')
    committed = classes['BEI_GLEICHEN_BYTES_ENTHALTEN']|classes['FREMDVERSION_BYTEIDENTISCH_ENTHALTEN']
    linked = classes['ALPOEGE_ORIGINAL_VERLINKT']
    need(len(committed) == coverage['historic_hashes_also_in_repo'] and len(linked)==coverage['historic_original_only_hashes'], 'history classification drift')
    need(len(found.keys()-committed-linked)==coverage['local_only_hashes'], 'local-only count mismatch')
    need(len(found)==coverage['unique_sha256'] and sum(counts.values())==coverage['occurrences'] and counts==coverage['rows_by_class'], 'history scope drift')
    if local:
        bank=ROOT/'.audit/altbestand'
        need(len(list(bank.glob('*.lean')))==len(found), 'incomplete local content bank')
        for h,n in found.items():
            p=bank/f'{h}.lean'
            need(p.is_file() and p.stat().st_size==n and sha(p)==h, f'local history mismatch {h}')
    return len(found), sum(counts.values())


def verify_evidence():
    old_dir=ROOT/'evidence/rh-20261202'
    old_doc=json.loads((old_dir/'receipt.json').read_text())
    need(old_doc['library_rebuilt'] is False, 'unexpected historical build mode')
    old=old_doc['build_receipts']
    need(len(old)==53 and 'AxiomControl' in old, 'incomplete archived RH evidence set (52 sources and one control)')
    src=ROOT/'eigen/riemann/replay/src'
    expected_sources={p.stem for p in src.glob('*.lean')}
    pins={p['name']:p['rev'] for p in json.loads((src.parent/'lake-manifest.json').read_text())['packages']}
    need(sha(src.parent/'lake-manifest.json')==old_doc['lake_manifest_sha256'], 'historical package manifest mismatch')
    count=0
    for name,row in old.items():
        need(sha(old_dir/f'{name}.log')==row['log_sha256'], f'historical log mismatch {name}')
        if name=='AxiomControl':
            need(row['verdict']=='REJECTED_AS_EXPECTED','negative control not recorded')
        else:
            need(sha(src/f'{name}.lean')==row['source_sha256'] and row['exit_code']==0 and row['verdict']=='BUILT', f'historical evidence mismatch {name}')
            need(not set().union(*row['axioms'].values())-ALLOW, f'historical forbidden axiom {name}')
            count+=len(row['axioms'])
    fresh={}
    scopes={'replay-rh': expected_sources, 'replay-prime': {'PrimeCompensator'}}
    need(bool(expected_sources) and scopes['replay-prime'] <= expected_sources, 'RH source closure missing')
    need({p.name for p in (ROOT/'evidence').glob('replay-*') if p.is_dir()}==set(scopes), 'unexpected or missing RH replay directory')
    for run,names in sorted(scopes.items()):
        folder=ROOT/'evidence'/run
        doc=json.loads((folder/'receipt.json').read_text()); seen=doc['stages']
        need(set(seen)==names|{'ArchiveAxiomControl'}, f'incomplete or foreign RH replay module set: {run}')
        need(doc.get('requested_targets', sorted(names))==sorted(names), f'RH replay target metadata mismatch: {run}')
        need(doc['negative_control_pass'] is True and doc['library_rebuilt'] is False, f'bad replay proof mode {run}')
        need(doc['package_revisions']==pins, f'RH replay package revisions mismatch: {run}')
        for name,row in seen.items():
            need(row['exit_code']==0 and sha(folder/f'{name}.log')==row['log_sha256'], f'proof-run log mismatch {name}')
            if name=='ArchiveAxiomControl':
                need(row['axioms'].get('archiveApex')==['archiveContamination'], 'negative replay control missed')
            else:
                need(sha(src/f'{name}.lean')==row['source_sha256'] and not set().union(*row['axioms'].values())-ALLOW, f'proof-run source or axiom mismatch {name}')
        fresh[folder.name]=len(seen)-1
    return len(old)-1,count,fresh


def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--local-history',action='store_true',help='also read the private content bank (not in a Git clone)')
    args=arg.parse_args()
    own = load('eigene-lean-dateien.json'); docs=load('deklarationen-quelltext.json')
    index={r['path']:r for r in own}; sources={str(p.relative_to(ROOT)) for p in (ROOT/'eigen').rglob('*.lean')}
    need(len(index)==len(own) and set(index)==sources, 'own inventory missing or duplicate source')
    need({r['source'] for r in docs}==sources and len(docs)==len(sources),'proof catalogue scope mismatch')
    count=0
    for d in docs:
        p=ROOT/d['source']; stated=index[d['source']]; raw=p.read_bytes(); lines=raw.decode().splitlines()
        need(sha(p)==d['sha256']==stated['sha256'] and len(raw)==stated['size'] and (ROOT/d['page']).is_file(),f'proof catalogue mismatch {p}')
        for item in d['declarations_lexical']:
            n=item['line']; need(1<=n<=len(lines) and bool(item['signature'].strip()),f'bad declaration metadata {p}')
            count+=1
    external_counts=[len(list((EXTERNAL/sub/'src').rglob('*.lean'))) for sub in ('grh','grh-compact')]
    need(external_counts==[803,794],f'external src inventory mismatch: {external_counts}')
    history, occurrences=verify_historical(args.local_history)
    older,ax_count,replays=verify_evidence()
    links=verify_links([ROOT/'README.md', ROOT/'AUTHORS.md', *((ROOT/'docs').glob('*.md')),
                        *((ROOT/'docs/module').glob('*.md')), *((ROOT/'docs/mathverify-nachweise').glob('*.md')),
                        *((ROOT/'projekte/mathverify').rglob('*.md')), *((ROOT/'forschung').rglob('*.md'))])
    print(f'ARCHIVE_OK own={len(sources)} lexical_declarations={count} external_editions={external_counts} original_modules=175187 historic_distinct={history} historic_occurrences={occurrences} documentation_links={links} historical_replay={older}/{ax_count} fresh_replays={replays} local={args.local_history}')


if __name__=='__main__':
    main()
