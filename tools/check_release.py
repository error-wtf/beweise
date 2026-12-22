#!/usr/bin/env python3
"""One read-only acceptance check for a checkout or git archive (no network or Lean build)."""
import argparse
import hashlib
import json
from pathlib import Path, PurePosixPath
import os
import re
import subprocess as sp
import sys

ROOT=Path(__file__).resolve().parents[1]
LOCAL_DIRS={'.git','.audit','.lake','__pycache__'}
MANIFEST_LINE=re.compile(r'([0-9a-f]{64})  ([^\\\r\n]+)')


def need(ok,reason):
    if not ok:
        raise ValueError(reason)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f,'sha256').hexdigest()


def read_manifest(path):
    rows={}
    for number,line in enumerate(path.read_text(encoding='utf-8').splitlines(),1):
        match=MANIFEST_LINE.fullmatch(line)
        need(match is not None, f'invalid manifest row {number}: {path.name}')
        if match is None: raise AssertionError('unreachable')
        h,name=match.groups(); p=PurePosixPath(name)
        need(not p.is_absolute() and p.as_posix()==name and '..' not in p.parts and name not in rows,
             f'unsafe or duplicate manifest entry: {name}')
        rows[name]=h
    need(bool(rows), f'empty manifest: {path.name}')
    return rows


def verify_manifest(root):
    path=root/'SHA256SUMS'; expected=read_manifest(path); files=set()
    for dirname, dirs, names in os.walk(root,followlinks=False):
        dirs[:]=sorted(x for x in dirs if x not in LOCAL_DIRS)
        for entry in dirs:
            need(not (Path(dirname)/entry).is_symlink(),f'symlinked directory: {entry}')
        for name in names:
            f=Path(dirname)/name; r=f.relative_to(root).as_posix()
            if r in {'SHA256SUMS','.git'}:
                continue
            need(f.is_file() and not f.is_symlink(),f'nonregular or symlinked file: {r}')
            files.add(r)
    missing=sorted(expected.keys()-files); extra=sorted(files-expected.keys())
    need(not missing and not extra,f'manifest coverage mismatch: missing={missing[:8]} extra={extra[:8]}')
    for name,h in expected.items():
        need(sha(root/name)==h,f'archive digest mismatch: {name}')
    return len(expected)


def verify_green(root):
    p=root/'evidence/green-separation-20261125'; run=p/'replay-20261203'
    manifest=p/'SHA256SUMS'; entries=read_manifest(manifest)
    for name,h in entries.items():
        need(sha(p/name)==h,f'historical Green source mismatch: {name}')
    r=json.loads((run/'receipt.json').read_text())
    need(r['source_manifest_sha256']==sha(manifest) and r['python_flint']=='0.9.0' and r['precision_bits']==192, 'Green replay input or environment receipt mismatch')
    need(set(r['runs'])=={'gegenprobe','segment'}, 'incomplete Green replay receipt')
    results=[]
    for n,item in sorted(r['runs'].items()):
        script=p/f'{n}.py'; replay=run/f'{n}.log'; original=p/f'{n}.log'
        need(item['exit_code']==0 and item['byte_equal_to_historical_log'] is True and
             sha(script)==item['script_sha256'] and sha(replay)==item['stdout_sha256'] and replay.read_bytes()==original.read_bytes(),
             f'Green witness replay error: {n}')
        results.append(replay.read_bytes())
    need(b''.join(results)==(p/'green-arb-rerun-20261202.log').read_bytes(), 'historical Green rerun does not match preserved component logs')
    need(b'STRICT_SEAM_SEPARATION_COUNTEREXAMPLE' in results[0] and b'min |u_minus-u_plus| >=' in results[1], 'Green witness log marker missing')
    return len(results)


def verify_historical_controls(root):
    base=PurePosixPath('evidence/rh-historische-kontrollen')
    receipt=root/base/'provenienz.json'
    entries={}
    for row in json.loads(receipt.read_text())['files']:
        rel=row['source_relative_to_rh_research']; path=PurePosixPath(rel)
        need(rel not in entries and path.as_posix()==rel and not path.is_absolute()
             and '..' not in path.parts and path.suffix in {'.log','.json'}
             and row['archive_path']==(base/path).as_posix(), f'invalid historical source mapping: {rel}')
        need(row['kind']=='historical_output_not_replayed', f'unexpected historical evidence level: {rel}')
        need(sha(root/base/path)==row['sha256'], f'historical control digest mismatch: {rel}')
        entries[rel]=row['sha256']
    files={p.relative_to(root/base).as_posix() for p in (root/base).rglob('*') if p.is_file() and p!=receipt}
    need(entries and files==entries.keys(), 'historical control inventory mismatch')
    return len(entries)


# Teilprüfungen, die örtliche Forschungsbestände außerhalb des Repos brauchen. Fehlt auf einem Rechner jede Wurzel dieser
# Bestände (frischer Klon, CI), gibt es dort nichts zu prüfen; die Teilprüfung wird übergangen und das genannt.
BESTANDSPRUEFUNGEN={'register_originals.py'}
TEILPRUEFUNGEN=(('build_evidence_index.py','--check'),('build_contributions.py','--check'),
        ('build_catalogue.py','--check'),('build_mathverify_catalogue.py','--check'),
        ('build_rh_roadmap.py','--check'),('verify_mathverify.py','--require-replay'),
        ('verify_ssz.py',),('build_ssz_index.py','--check'),
        ('verify_ssz_related.py',),('build_ssz_related_index.py','--check'),
        ('build_research_register.py','--check'),('check_scientific_integrity.py',),
        ('compare_statements.py','--check'),
        ('verify_versions.py','--check'),('build_source_inventory.py','--check'),('check_coverage.py','--check'),('build_verification.py','--check'),
        ('classify_unverified.py','--check'),('register_originals.py','--check'),('build_toolchain_locks.py','--check'),
        ('build_correction_register.py','--check'),('build_version_graph.py','--check'))


def forschungswurzeln(skript):
    """Die Standardwurzeln der Berechtigungs-Vorprüfung: die literale Liste im Skript."""
    m=re.search(r'^STANDARDWURZELN=\(\n(.*?)^\)',skript.read_text(encoding='utf-8'),re.M|re.S)
    need(m is not None,'permission preflight script: list of standard roots not found')
    wurzeln=re.findall(r'^\s*(/home/[^/\s]+/\S+)\s*$',m.group(1),re.M)
    need(wurzeln,'permission preflight script: empty list of standard roots')
    return wurzeln


def bestand_vorhanden(wurzeln,vorhanden=lambda w: Path(w).exists()):
    """Gibt es auf diesem Rechner mindestens eine der ForschungsWurzeln?"""
    return any(vorhanden(w) for w in wurzeln)


def audit_stand(root):
    """Ziel A (Audit-Vollständigkeit): Zahl der auditierten unter den geforderten Einheiten und die noch fehlenden."""
    einheiten=json.loads((root/'forschung/abdeckung/EINHEITEN.json').read_text(encoding='utf-8'))
    gefordert={e for e,v in einheiten.items() if v.get('audit')=='gefordert'}
    auditiert={f.stem for f in (root/'forschung/abdeckung/claims').glob('*.json')}
    return len(auditiert&gefordert),len(gefordert),sorted(gefordert-auditiert)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--local-history',action='store_true',help='also verify the optional local content bank')
    args=p.parse_args()
    n=verify_manifest(ROOT)
    # Berechtigungs-Vorprüfung vor jedem Lauf (Bash): unlesbare Dateien, nicht betretbare Ordner, unerwartete Eigentümer.
    # Fehlen die Bestände (frischer Klon, CI), endet sie mit 2; Probleme vor Ort sind ein Fehler. Fehlt auf einem fremden
    # Rechner auch der Benutzer selbst (kein Home-Verzeichnis), endet sie mit 1, bevor etwas geprüft wird: Dort gibt es
    # keine Bestände; ein vorhandenes Home-Verzeichnis bleibt ein Fehler.
    # Berechtigungs-Vorprüfung vor jedem Lauf (Bash): unlesbare Dateien und nicht betretbare Ordner in den Forschungsbeständen.
    # Sie prüft nur, wo Bestände liegen: Existiert keine der Wurzeln des Skripts (frischer Klon, CI), gibt es nichts zu prüfen,
    # und das Tor darf nicht an ihrem Endecode scheitern (das Skript bricht ohne Benutzer oder ohne jede Wurzel schon vor der
    # eigentlichen Prüfung mit 1 ab). Sonst bedeuten 0 und 2 Bestehen (2: alle Wurzeln fehlen). Bekannte Grenze: Fehlt nur
    # eine einzelne Wurzel, endet das Skript ebenfalls mit 1 und das Tor scheitert; das Skript ist das Werkzeug des Nutzers
    # für seine sudo-Läufe und bleibt hier unverändert.
    vor_skript=ROOT/'tools/fix_research_permissions.sh'
    wurzeln=forschungswurzeln(vor_skript)
    if not bestand_vorhanden(wurzeln):
        print(f'permission preflight not applicable on this machine: none of the {len(wurzeln)} research roots exists')
    else:
        vor=sp.run(['bash',str(vor_skript),'--preflight'],cwd=ROOT)
        need(vor.returncode in (0,2),f'permission preflight failed with exit code {vor.returncode}')
    green=verify_green(ROOT)
    historical=verify_historical_controls(ROOT)
    bestand=bestand_vorhanden(wurzeln)
    checks=TEILPRUEFUNGEN+(('verify_archive.py',*(['--local-history'] if args.local_history else [])),)
    uebergangen=0
    for script,*options in checks:
        if script in BESTANDSPRUEFUNGEN and not bestand:
            print(f'{script}: not applicable on this machine (it checks local research holdings; none of the {len(wurzeln)} research roots exists)')
            uebergangen+=1
            continue
        sp.run([sys.executable,'-IB',str(ROOT/'tools'/script),*options],cwd=ROOT,check=True)
    print(f'RELEASE_ARCHIVE_OK {n} bytes-verified manifest entries; {green} stored Green repro logs; '
          f'{historical} historical controls; {len(checks)-uebergangen} of {len(checks)} subchecks'
          + (f' ({uebergangen} not applicable: no local research holdings on this machine)' if uebergangen else ''))
    # Das Tor ist grün, weil das Archiv stimmt – nicht, weil die Arbeit fertig wäre. Ziel A ist ein eigenes Abschlusskriterium.
    auditiert,gefordert,fehlend=audit_stand(ROOT)
    if fehlend:
        print(f'AUDIT_COMPLETENESS criterion A (audit completeness) NOT met: {auditiert} of {gefordert} required units audited; '
              f'missing: {", ".join(fehlend)}')
    else:
        print(f'AUDIT_COMPLETENESS criterion A (audit completeness): {auditiert} of {gefordert} required units have an audit file'
              ' (counter-checks and proof completeness are separate criteria)')


if __name__=='__main__':
    main()
