#!/usr/bin/env python3
"""Publish the frozen RH research graph with local source/receipt links and open obligations."""
import argparse
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
import json
from pathlib import Path, PurePosixPath
import re
from urllib.parse import quote

ROOT=Path(__file__).resolve().parents[1]
RESEARCH=ROOT/'quellen/riemann-forschung'
GRAPH=RESEARCH/'PROOF_GRAPH.json'
STATUS=ROOT/'register/datei-pruefstatus.json'
REPORT=ROOT/'docs/RH-FORSCHUNGSINDEX.md'
DATA=ROOT/'register/rh-forschungsindex.json'
HISTORICAL=ROOT/'evidence/rh-historische-kontrollen/provenienz.json'
LITERATURE={'Lagarias, Acta Arith. 89 (1999), (1.4)–(1.5)':
            'https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8932.pdf'}


def need(ok,reason):
    if not ok:
        raise ValueError(reason)


def load(p):
    return json.loads(p.read_text(encoding='utf-8'))


def link(path, label):
    return f'[{label}](../{quote(path)})'


def item_link(name):
    return f'[{name}](#{name.lower()})'


def resolve_paths(own):
    aliases=defaultdict(set)
    for r in own:
        aliases[r['origin']].add(r['path'])
        if r['origin'].startswith('beweise/RH_RESEARCH/'):
            aliases[r['origin'].removeprefix('beweise/RH_RESEARCH/')].add(r['path'])
    aliases['beweise/RH_Green_Routenentscheid_v3.bWQqVRk2/BEFUND.md'].add('evidence/green-separation-20261125/BEFUND.md')
    aliases['INDEPENDENT_AUDITS/green-arb-rerun.log'].add('evidence/green-separation-20261125/green-arb-rerun-20261202.log')
    for r in load(HISTORICAL)['files']:
        aliases[r['source_relative_to_rh_research']].add(r['archive_path'])

    def map_reference(reference):
        if not reference:
            return None
        short=reference.removeprefix('/home/error/')
        # Never construct a link to a host path. Copied manuscripts are navigational, not new evidence.
        paths=set(aliases.get(short,()))
        normalized=PurePosixPath(short)
        if not normalized.is_absolute() and '..' not in normalized.parts and (RESEARCH/short).is_file():
            paths.add((RESEARCH/short).relative_to(ROOT).as_posix())
        need(len(paths)<=1,f'ambiguous graph source mapping: {short}')
        if paths:
            path=next(iter(paths)); need((ROOT/path).is_file(),f'missing mapped graph source: {path}')
            return path
        return None

    return map_reference


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--check',action='store_true',help='check existing outputs without writing')
    args=cli.parse_args()
    model=load(GRAPH); nodes=model['nodes']; names={n['id'] for n in nodes}
    need(len(names)==len(nodes) and model['target'] in names,'duplicate id or missing root')
    need(all(re.fullmatch(r'[A-Z0-9]+(?:-[A-Z0-9]+)*',n) for n in names),'bad node id')
    lookup=resolve_paths(load(ROOT/'register/eigene-lean-dateien.json'))
    seen={}
    for entry in load(STATUS)['files']:
        for row in entry['evidence']:
            if row['run']!='replay-rh':
                continue
            for name in row['named_axiom_queries']:
                value=row['log']
                need(name not in seen or seen[name]==value, f'conflicting named RH evidence: {name}')
                seen[name]=value
    rows=[]
    graph=TopologicalSorter()
    for node in nodes:
        dep=list(node.get('source_inputs',[]))
        choices=node.get('alternatives',[]); formal=node.get('formal_alternatives',[])
        all_refs=set(dep)|{ref for option in [*choices,*formal] for ref in option}
        need(all_refs<=names,f'dangling research edge: {node["id"]}: {sorted(all_refs-names)}')
        graph.add(node['id'],*sorted(all_refs))
        declarations=list(node.get('lean_declarations',[]))
        if node.get('lean_declaration'): declarations.append(node['lean_declaration'])
        if node.get('equivalence_declaration'): declarations.append(node['equivalence_declaration'])
        refs={k:{'original':node[k], 'archive_path':lookup(node[k]),
                 'external_url':LITERATURE.get(node[k])} for k in ('source','evidence') if node.get(k)}
        rows.append(dict(id=node['id'], statement=node['statement'], status_in_frozen_graph=node['status'],
                         sources=refs, direct_inputs=dep, alternatives=choices, formal_alternatives=formal,
                         named_receipts={n:seen.get(n) for n in dict.fromkeys(declarations)},
                         qualification={k:node[k] for k in ('scope_note','equivalent_to','equivalence_note','obstruction','formal_missing','counterexamples') if k in node}))
    tuple(graph.static_order())  # Test the union of proof and source edges; equivalences are annotations.
    tally=Counter(r['status_in_frozen_graph'] for r in rows)
    refs=[v for r in rows for v in r['sources'].values()]
    located=sum(bool(v['archive_path']) for v in refs)
    external=sum(bool(v['external_url']) for v in refs)
    need(all(bool(v['archive_path']) != bool(v['external_url']) for v in refs),
         'source/evidence link is missing or ambiguous')
    text=['# RH-Forschungsindex – Belege und offene Schritte', '',
          'Lesbare Projektion des unveränderten [Forschungsgraphen](../quellen/riemann-forschung/PROOF_GRAPH.json). **Die interne RH-Route ist offen.** Die Statuslabel sind die des eingefrorenen Forschungsstands; diese Darstellung prüft Quellenzuordnung und Verweise, nicht die Vollständigkeit des mathematischen Beweises.', '',
          'Eine vorhandene Axiomabfrage bestätigt, dass der benannte Satz im gepinnten Replay ausgegeben wurde; sie entlädt keine Voraussetzung aus dem Satztyp. [Historische Kontrollen](RH-KONTROLLEN.md) sind Originalprotokolle, keine neu ausgeführten Prüfungen.', '',
          f'{len(rows)} Knoten; alle {len(refs)} Quell-/Belegangaben sind aufgelöst: {located} Archivverweise und {external} externe Literaturverweise (Mehrfachbezüge mitgezählt).', '',
          '| Status im Originalgraphen | Zahl |', '|---|---:|']
    text.extend(f'| `{s}` | {n} |' for s,n in sorted(tally.items()))
    text.extend(['','## Offene Aussagen', '','| Knoten | Erforderliche Aussage |','|---|---|'])
    for r in rows:
        if r['status_in_frozen_graph']=='OPEN':
            text.append(f'| {item_link(r["id"])} | {r["statement"].replace("|", chr(92)+"|")} |')
    text.extend(['','## Alle Knoten', ''])
    for r in rows:
        text.extend([f'### {r["id"]}','','Status aus der Quelle: `'+r['status_in_frozen_graph']+'`.','',r['statement'],''])
        for field,label in (('source','Quelltext'),('evidence','Berichteter Beleg')):
            ent=r['sources'].get(field)
            if not ent: continue
            path=ent['archive_path']; raw=ent['original'].removeprefix('/home/error/')
            target=link(path,raw) if path else f'[{raw}]({ent["external_url"]}) (externe Literatur)'
            text.append(f'- {label}: {target}.')
        if r['direct_inputs']: text.append('- Quellenknoten: '+', '.join(map(item_link,r['direct_inputs']))+'.')
        for key,label in (('alternatives','Alternativer Zielpfad'),('formal_alternatives','Formale Alternative')):
            for choice in r[key]: text.append(f'- {label}: '+ ' + '.join(map(item_link,choice))+'.')
        for name,path in r['named_receipts'].items():
            text.append(f'- Deklaration `{name}`: '+(link(path,'benannte Axiomabfrage im RH-Replay') if path else 'kein gleichnamiger Axiom-Output im erfassten RH-Lauf')+'.')
        for k,v in r['qualification'].items():
            payload='; '.join(map(str,v)) if isinstance(v,list) else str(v)
            text.append(f'- `{k}`: {payload}')
        text.append('')
    text += ['[Leseführung und Grenzen der Beweiswege](LESEWEGE.md) · [Maschinenlesbarer Index](../register/rh-forschungsindex.json) · [Prioritäten im Original](../quellen/riemann-forschung/PROOF_OBLIGATIONS.yaml)', '']
    outputs={REPORT:'\n'.join(text), DATA:json.dumps({'schema_version':1,'target':model['target'],'nodes':rows},ensure_ascii=False,indent=2)+'\n'}
    for p,out in outputs.items():
        if args.check:
            need(p.is_file() and p.read_bytes()==out.encode(),f'stale research index: {p.relative_to(ROOT)}')
        else:
            p.write_text(out,encoding='utf-8')
    print('RH_RESEARCH_INDEX_OK',len(rows),'nodes;',tally['OPEN'],'open;',located,'archive links;',external,'literature links; acyclic')


if __name__=='__main__':
    main()
