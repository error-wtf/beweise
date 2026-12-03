#!/usr/bin/env python3
"""Render exact elaborated types and replay outcomes for the complete Mathverify project."""
import argparse
import json
from pathlib import Path
from urllib.parse import quote

ROOT=Path(__file__).resolve().parents[1]
PROJECT=ROOT/'projekte/mathverify'
EVIDENCE=ROOT/'evidence/mathverify-20261203'
PAGE_DIR=ROOT/'docs/mathverify-nachweise'
TEXTS={
    'Main':'Programmstart und Ausgabetest, kein mathematischer Satz. Importiert `Mathverify`, deshalb hängt sein Build vom vollständigen Sammelimport ab.',
    'Mathverify':'Sammelmodul des Originalprojekts, keine neue Beweisaussage. Es importiert nur einen Teil der Dateien. Der Vollständigkeitsnachweis inventarisiert und prüft darüber hinaus alle anderen Lean-Module separat.',
    'Mathverify.GoalTest':'Absichtliche Negativkontrolle: Neben der korrekten Nat-Addition steht ein mit `sorry` zugelassener Satz `1 = 2`. Dass Lean diese Datei mit Warnung elaboriert, ist kein Beweis von `1 = 2`. Das transitive `sorryAx` darf nur hier als erwarteter Testbefund auftreten.',
    'ArchiveVariant.SszItem9Unterbestimmung':'Die ältere Fassung aus `Mathverify_new.zip` behandelt Entkopplung, Gegenbeispiel und verschiedene β-Endpunkte. Der später hinzugekommene p=3-ODE-Abschnitt steht nicht in dieser Fassung. Ein grüner Lauf hier zertifiziert deshalb den aktuellen Abschnitt nicht.',
}
LABELS={
 'BUILT_AND_AUDITED':'Quelle neu elaboriert; Theorem-Deklarationen des Moduls und transitive Axiome aus Lean ausgelesen.',
 'NEGATIVE_CONTROL_OK':'Erwartete Negativkontrolle erkannt; nicht als abgeschlossener Beweis werten.',
 'ELABORATION_FAILED':'Lean meldet einen Fehler im unveränderten Quelltext. Keine Kernel-Axiomfreigabe für diese Dateifassung; ein Syntax-/Elaborationsfehler widerlegt nicht automatisch die mathematische Aussage.',
 'DEPENDENCY_FAILED':'Nicht separat elaboriert: mindestens ein benötigter lokaler Import hat keine neu gebaute `.olean` geliefert.',
}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true',help='compare generated docs bytewise, without changing files')
    args=parser.parse_args()
    proven=json.loads((PROJECT/'PROVENIENZ.json').read_text())
    receipt=json.loads((EVIDENCE/'receipt.json').read_text())
    prior={r['source']:r['page'] for r in json.loads((ROOT/'register/deklarationen-quelltext.json').read_text())}
    index=['# Mathverify – vollständige Modulliste','',
           'Alle Lean-Dateien des Projektbaums, nicht nur das Standardziel von Lake und nicht nur die in `Mathverify.lean` importierten Module.', '',
           'Zum Umfang, zur Datierung und zum historischen ZIP siehe [Mathverify-Dossier](../../docs/MATHVERIFY.md).','',
           '| Modul | Quelltext | Build und Theoreme | Status |', '|---|---|---|---|']
    outputs={}
    for mod,r in sorted(receipt['stages'].items(),key=lambda x:(x[0]==receipt['archive_variant'],x[0])):
        rel=r['source']; src='projekte/mathverify/'+quote(rel); page=f'docs/mathverify-nachweise/{quote(mod)}.md'; state=r['verdict']
        index.append(f'| `{mod}` | [{Path(rel).name}]({quote(rel)}) | [Details]({"../../"+page}) | `{state}` |')
        row=proven['files'].get(rel)
        content=[f'# {mod}','',f'- [Exakter Lean-Quelltext](../../{src})',f'- SHA-256: `{r["source_sha256"]}`.',
                 f'- Status: `{state}` — {LABELS[state]}',
                 '- Lokale Importe: '+(', '.join(f'`{d}`' for d in r['local_imports']) if r['local_imports'] else 'keine.')]
        if row:
            anchor=row['git_exact_earliest_seen']
            content.append(f'- Arbeitsstand: mtime `{row["mtime_utc"]}` (UTC; kein Schöpfungsdatum).')
            if anchor:
                content.append(f'- Git-Zuordnung für dieselben Bytes: `{anchor["commit"]}`, Label `{anchor["git_author_label"]}`, Git-Autorzeit `{anchor["git_author_datetime"]}`.')
            else:
                content.append('- Kein identischer Quellblob in der abgefragten Pfadhistorie verankert; individuelle Autoren- und Entstehungsdatierung offen.')
        else:
            n=rel.removeprefix('archiv/abweichend/'); record=proven['zip']['members'][n]
            content.append(f'- Original: `Mathverify_new.zip` / `{n}`; ZIP-Zeit `{record["zip_mtime_local_no_zone"]}` ohne Zeitzone, kein Schöpfungsdatum.')
        if 'build_log_sha256' in r:
            content.append(f'- [Build-Rohlog](../../evidence/mathverify-20261203/logs/{quote(mod)}.build.log), Warnungen: {r["warnings"]}.')
        if 'audit_log_sha256' in r:
            content.append(f'- [Axiom-/Typ-Rohlog](../../evidence/mathverify-20261203/logs/{quote(mod)}.audit.log).')
        if row and row['thematic_copy']:
            read=prior[row['thematic_copy']]
            content.append(f'- [Fachliche Einordnung und syntaktische Quellstellen](../../{read}) der bytegleichen thematischen Kopie.')
        if mod in TEXTS: content+=['','## Rolle des Moduls','',TEXTS[mod]]
        if 'declarations_sha256' in r:
            data=json.loads((EVIDENCE/'declarations'/f'{mod}.json').read_text())
            content+=['','## Aus Lean ausgelesene Theorem-Typen und Axiome','']
            if not data: content+=['Das Lean-Modul exportiert keine Theorem-Deklaration unter seinem eigenen Modulindex.','']
            for decl in data:
                note=', '.join(f'`{a}`' for a in decl['axioms']) if decl['axioms'] else 'keine'
                content += [f'### `{decl["name"]}`', '', '```lean', decl['type'], '```', '', f'Transitive Axiome: {note}.','']
        content+=['','Die formal elaborierte Aussage und ihre Voraussetzungen sind maßgeblich; kein eigenständiger wissenschaftlicher Vollbeweis durch einen Archivimport. [Autoren und Lizenzrahmen](../../AUTHORS.md).','']
        outputs[ROOT/page]= '\n'.join(content)
    outputs[PROJECT/'MODULE.md']='\n'.join(index)+'\n'
    expected={p for p in outputs if p.parent==PAGE_DIR}
    if PAGE_DIR.exists() and set(PAGE_DIR.glob('*.md'))-expected: raise ValueError('unexpected module pages')
    for path,text in outputs.items():
        if args.check:
            if path.read_bytes()!=text.encode(): raise ValueError(f'generated docs not current: {path.relative_to(ROOT)}')
        else:
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_text(text)
    print('MATHVERIFY_CATALOGUE_OK', len(outputs)-1,'module pages')


if __name__=='__main__':
    main()
