#!/usr/bin/env python3
"""Check and render public-facing examples against committed sources and run receipts."""
import argparse
from pathlib import Path
import re
from runpy import run_path
from urllib.parse import quote

ROOT=Path(__file__).resolve().parents[1]
ALLOW={'propext','Classical.choice','Quot.sound'}


def need(ok,reason):
    if not ok:
        raise ValueError(reason)


def asset(path,label):
    return f'[{label}](../{quote(path)})'


def verify_claim(claim,receipts,sha,load):
    name=claim['declaration']; name_short=name.rsplit('.',1)[-1]; path=claim['source']; f=ROOT/path
    need(path.startswith(('eigen/','projekte/mathverify/')) and f.suffix=='.lean',f'not an own Lean source: {name}')
    source_lines=f.read_text(encoding='utf-8').splitlines(); line=claim['line']
    need(1<=line<=len(source_lines) and re.match(r'^\s*theorem\s+'+re.escape(name_short)+r'(?=\W|$)',source_lines[line-1]), f'changed source statement: {name}')
    row=receipts[(claim['run'],claim['consumer'])]
    need(row['checked_source']==path and row['sha256']==sha(f),f'source or digest mismatch: {name}')
    if row['auditor']:
        candidates=[q for q in load(ROOT/row['auditor']) if q['name']==name]
        need(len(candidates)==1 and candidates[0]['type'].strip(),f'audited type absent: {name}')
        axioms=candidates[0]['axioms']; dest=row['auditor']; label='elaborierter Typ und Axiome'
    else:
        need(name in (row['named_axiom_queries'] or {}),f'named axiom query absent: {name}')
        axioms=row['named_axiom_queries'][name]; dest=row['log']; label='Axiom-Rohlog'
    need(set(axioms)<=ALLOW,f'unexpected axiom: {name}')
    return f'- [`{name}`](../{quote(path)}#L{line}) — {asset(dest,label)} · {asset(row["receipt"],"Laufquittung")}'


def main():
    arg=argparse.ArgumentParser(description=__doc__); arg.add_argument('--check',action='store_true'); a=arg.parse_args()
    e=run_path(str(ROOT/'tools/build_evidence_index.py')); sha=e['sha']; load=e['load']; d=load(ROOT/'register/eigene-beitraege.json')
    need(d['schema_version']==1 and d['team']==['Carmen Casu','Lino Casu'],'ownership scope changed')
    rows={(r['run'],r['module']):r for r in e['evidence_rows']()}; claims=0; witnesses=0; seen=set()
    text=['# Unsere Beiträge: Aussagen, Beweise und Gegenbeispiele','',
          '**Carmen Casu und Lino Casu.** Diese Auswahl zeigt, was wir mathematisch formuliert, formalisiert oder widerlegt haben. Sie behauptet weder Priorität für klassische Mathematik noch den Abschluss von SSZ oder einen eigenen Beweis von RH. [Autorenschaft und Rollen](../AUTHORS.md).','',
          'Jeder Beitrag nennt seine Aussage, Grenze und den direkt überprüfbaren Nachweis. Git- und Dateizeiten ordnen den Stand ein; sie ersetzen weder den Satz noch dessen Prüfung. Die Lean-Sätze sind seit dem 10.12.2026 im strikten Replay geprüft (Compile mit Warnung=Fehler, elaborierter Typ und Axiombasis jedes Theorems, öffentliche Theoreme mit Nanoda): [Prüfstand](../forschung/PRUEFSTAND.md) und [Satzregister](../forschung/SATZREGISTER.md).','']
    for i,entry in enumerate(d['items'],1):
        need(entry['id'] not in seen and entry['contribution'].strip() and entry['limit'].strip() and (ROOT/'docs'/entry['followup']).is_file(),'incomplete or duplicate contribution')
        seen.add(entry['id']); text.extend([f'## {i}. {entry["title"]}', '', f'**{entry["line"]}: {entry["status"]}.**', '',entry['contribution'], '', '**Grenze:** '+entry['limit'], ''])
        if 'claims' in entry:
            need(bool(entry['claims']) and 'witness' not in entry,'missing or ambiguous evidence')
            for claim in entry['claims']:
                text.append(verify_claim(claim,rows,sha,load)); claims+=1
        else:
            need(entry.get('witness')=='green-arb','unknown witness')
            green=run_path(str(ROOT/'tools/check_release.py'))['verify_green']
            need(green(ROOT)==2,'Green replay evidence missing')
            base='evidence/green-separation-20261125/replay-20261203/'
            for file,label in (('gegenprobe.log','Gegensätzliche Endpunktzeichen und Ganzsegmenteinschluss'),('segment.log','Unabhängig formulierter Sprung-Einschluss im selben Intervallbackend'),('receipt.json','Laufquittung')):
                text.append('- '+asset(base+file,label))
            witnesses+=1
        text.extend(['',f'[Vertiefung]({quote(entry["followup"])})',''])
    need(bool(claims) and witnesses==1,'contribution catalogue incomplete')
    text.extend(['## Selbst prüfen und zitieren','',
                 'Ein Git-Commit bindet die hier zitierten Dateiversionen. Die Nachweisseiten verlinken auf die Satzsignatur im Lean-Quelltext, auf transitive Axiome oder Intervall-Ausgaben und auf die Quittung des jeweiligen Laufs. [Prüfbefehle und ihre Reichweite](REPRODUZIEREN.md) erklären, was lokal reproduzierbar ist und welche Bibliotheken verwendet werden. Bitte bei Zitaten Commit und Satzname oder Gegenbeleg angeben ([Zitiervorschlag](../CITATION.cff)).','',
                 '## Externe Arbeiten sind separat gekennzeichnet','',
                 'Die [Alpöge-/Sernau-Formalisation](ALPOEGE.md) ist eine externe RH-/GRH-Arbeit mit eigenen Autorinnen, Autoren, Prüfbelegen und Lizenzhinweisen. Sie ist nicht unser Ergebnis und keine Prämisse unserer hier dokumentierten RH-/Volterra-Arbeit.'])
    name=ROOT/'docs/BEITRAEGE.md'; result='\n'.join(text).rstrip()+'\n'
    if a.check:
        need(name.read_text(encoding='utf-8')==result,'public contributions page differs from checked entries')
    else:
        name.write_text(result,encoding='utf-8')
    print('OWN_CONTRIBUTIONS_OK',len(seen),'entries',claims,'named claims',witnesses,'interval witness')


if __name__=='__main__': main()
