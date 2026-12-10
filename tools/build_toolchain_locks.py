#!/usr/bin/env python3
"""TOOLCHAIN_LOCKS: Werkzeug- und Bibliotheksstand des strikten Replays, festgehalten und nachprüfbar (INV-03).

    python3 -IB tools/build_toolchain_locks.py [--check]

Quelle ist die Quittung des strikten Replays (forschung/belege/quittung.json): Lean-Version, SHA-256 der drei
Werkzeuge (lean, leanexport, nanoda_bin), Revisionen der neun Bibliothekspakete, Hash von Mathlib.olean. Das Werkzeug
gleicht sie mit dem Rechner und mit den im Repo abgelegten Lake-Manifesten und Toolchain-Dateien ab und schreibt
forschung/abdeckung/TOOLCHAIN_LOCKS.json und .md. Mit --check wird nichts geschrieben; Abweichungen sind Fehler:
  - die Werkzeuge unter der Toolchain haben nicht mehr den Hash aus der Quittung, oder `lean --version` weicht ab;
  - das Lake-Manifest projekte/mathverify/lake-manifest.json (des Replay-Paketsatzes) nennt andere Revisionen;
  - die auf dem Rechner ausgecheckten Pakete (falls vorhanden) stehen auf einer anderen Revision.
Liegen Toolchain oder Pakete nicht vor (frischer Klon, CI), wird nur der Repo-Teil geprüft; das steht dann im Bericht.
Unter --check werden die örtlichen Angaben, die nur auf dem Rechner der Entstehung prüfbar waren (Toolchain-Pfad, Hashes
und Revisionen auf dem Rechner, Prüfungsvermerke), dann aus der gespeicherten Fassung übernommen und nicht bestätigt;
das steht in der Schlusszeile. Sind Toolchain und Pakete vorhanden, muss alles mit der gespeicherten Fassung übereinstimmen.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess as sp

ROOT = Path(__file__).resolve().parents[1]
ABD = ROOT / 'forschung/abdeckung'
AUSGABEN = [ABD / 'TOOLCHAIN_LOCKS.json', ABD / 'TOOLCHAIN_LOCKS.md']
PAKETE = Path('/home/error/math-verify/.lake/packages')
KANONISCH = 'projekte/mathverify/lake-manifest.json'   # das Manifest, dessen Pakete der Replay benutzt


def need(ok, grund):
    if not ok:
        raise SystemExit('TOOLCHAIN_LOCKS_FAIL ' + grund)


def sha(pfad):
    return hashlib.sha256(Path(pfad).read_bytes()).hexdigest()


def git(*args):
    return sp.run(['git', '-c', 'safe.directory=*', *args], capture_output=True, text=True).stdout.strip()


def repo_dateien(name):
    """Alle Dateien dieses Namens im Repo (Git-Index und Arbeitsbaum, ohne .lake und .git)."""
    namen = git('-C', str(ROOT), 'ls-files', '-z', '--cached', '--others', '--exclude-standard').split('\0')
    return sorted({n for n in namen if n.endswith('/' + name) or n == name})


def sammeln():
    q = json.loads((ROOT / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))
    version = q['lean'].split('version ')[1].split(',')[0]
    bin_ = Path('/home/error/.elan/toolchains') / f'leanprover--lean4---v{version}' / 'bin'
    d = {'schema_version': 1, 'quittung': {'beendet_utc': q['beendet_utc'], 'replay_sha256': q['replay_sha256'],
                                            'modulliste_sha256': q['modulliste_sha256']},
         'lean': {'version': version, 'meldung': q['lean'], 'toolchain': str(bin_) if bin_.is_dir() else None},
         'werkzeuge': [], 'bibliotheken': [], 'manifeste': [], 'toolchain_dateien': [], 'pruefung': []}
    for name, soll in sorted(q['werkzeug_sha256'].items()):
        pfad = bin_ / name
        ist = sha(pfad) if pfad.is_file() else None
        d['werkzeuge'].append({'name': name, 'sha256': soll, 'sha256_auf_dem_rechner': ist, 'pfad': str(pfad) if ist else None})
        if ist is not None:
            need(ist == soll, f'{name}: Hash auf dem Rechner weicht von der Quittung ab')
    if (bin_ / 'lean').is_file():
        meldung = sp.check_output([str(bin_ / 'lean'), '--version'], text=True).strip()
        need(meldung == q['lean'], f'lean --version weicht ab: {meldung}')
        d['pruefung'].append('lean --version und die drei Werkzeug-Hashes stimmen mit der Quittung überein')
    else:
        d['pruefung'].append('Toolchain auf dem Rechner nicht vorhanden; nur Repo-Teil geprüft')
    for name, rev in sorted(q['bibliothek_revisionen'].items()):
        ort = PAKETE / name
        kopf = git('-C', str(ort), 'rev-parse', 'HEAD') if ort.is_dir() else None
        if kopf is not None:
            need(kopf == rev, f'{name}: Paket auf dem Rechner steht auf {kopf}, Replay pinnt {rev}')
        d['bibliotheken'].append({'name': name, 'revision': rev, 'revision_auf_dem_rechner': kopf})
    if all(b['revision_auf_dem_rechner'] is not None for b in d['bibliotheken']):
        d['pruefung'].append('alle neun Pakete auf dem Rechner stehen auf den gepinnten Revisionen')
    for n in repo_dateien('lake-manifest.json'):
        m = json.loads((ROOT / n).read_text(encoding='utf-8'))
        pakete = {p['name']: (p.get('rev'), p.get('url')) for p in m.get('packages', [])}
        # Die Toolchain steht nicht im Manifest, sondern in der Datei lean-toolchain daneben.
        nebenan = (ROOT / n).parent / 'lean-toolchain'
        toolchain = nebenan.read_text(encoding='utf-8').strip() if nebenan.is_file() else None
        gleiche_menge = set(pakete) == set(q['bibliothek_revisionen'])
        abweich = sorted(k for k in q['bibliothek_revisionen'] if k in pakete and pakete[k][0] != q['bibliothek_revisionen'][k])
        if n == KANONISCH:
            need(gleiche_menge and not abweich, f'{n}: Revisionen weichen von der Quittung ab: {abweich}')
        d['manifeste'].append({'pfad': n, 'sha256': sha(ROOT / n), 'toolchain': toolchain,
                               'pakete': [{'name': k, 'revision': v[0], 'url': v[1]} for k, v in sorted(pakete.items())],
                               'entspricht_den_replay_pins': gleiche_menge and not abweich, 'abweichungen': abweich})
    for n in repo_dateien('lean-toolchain'):
        d['toolchain_dateien'].append({'pfad': n, 'inhalt': (ROOT / n).read_text(encoding='utf-8').strip()})
    d['mathlib_olean_sha256'] = q['mathlib_olean_sha256']
    return d


def uebernehmen(frisch, gespeichert):
    """Örtliche Angaben, die auf diesem Rechner nicht prüfbar sind (Wert null), aus der gespeicherten Fassung übernehmen.
    Liefert die Zahl der übernommenen Angaben. Was hier prüfbar ist, bleibt der frisch erhobene Wert."""
    if not isinstance(gespeichert, dict) or gespeichert.get('schema_version') != frisch['schema_version']:
        return 0
    alt = {w['name']: w for w in gespeichert.get('werkzeuge', [])}
    n = 0
    if frisch['lean']['toolchain'] is None and isinstance(gespeichert.get('lean', {}).get('toolchain'), str):
        frisch['lean']['toolchain'] = gespeichert['lean']['toolchain']
        n += 1
    for w in frisch['werkzeuge']:
        a = alt.get(w['name'])
        if not isinstance(a, dict) or a.get('sha256') != w['sha256']:
            continue
        for feld in ('sha256_auf_dem_rechner', 'pfad'):
            if w[feld] is None and a.get(feld) is not None:
                w[feld] = a[feld]
                n += 1
    alt = {b['name']: b for b in gespeichert.get('bibliotheken', [])}
    for b in frisch['bibliotheken']:
        a = alt.get(b['name'])
        if b['revision_auf_dem_rechner'] is None and isinstance(a, dict) and a.get('revision') == b['revision'] \
                and a.get('revision_auf_dem_rechner') is not None:
            b['revision_auf_dem_rechner'] = a['revision_auf_dem_rechner']
            n += 1
    if n and isinstance(gespeichert.get('pruefung'), list):
        frisch['pruefung'] = list(gespeichert['pruefung'])
    return n


def render(d):
    t = ['# TOOLCHAIN_LOCKS – Werkzeug- und Bibliotheksstand des strikten Replays', '',
         f"Erzeugt von `tools/build_toolchain_locks.py` aus der Quittung vom {d['quittung']['beendet_utc']}. "
         'Maschinenlesbar: [TOOLCHAIN_LOCKS.json](TOOLCHAIN_LOCKS.json). Der Replay selbst prüft Version, Paketrevisionen '
         'und Hashes vor jedem Lauf; diese Datei hält den Stand fest, damit er außerhalb der Quittung lesbar ist.', '',
         '## Werkzeuge', '', '| Werkzeug | SHA-256 |', '|---|---|',
         *[f"| `{w['name']}` | `{w['sha256']}` |" for w in d['werkzeuge']], '',
         f"Lean: `{d['lean']['meldung']}`. Toolchain: `{d['lean']['toolchain'] or 'auf dem Rechner nicht vorhanden'}`.", '',
         '## Bibliothekspakete (Revisions-Pins)', '', '| Paket | Revision |', '|---|---|',
         *[f"| `{b['name']}` | `{b['revision']}` |" for b in d['bibliotheken']], '',
         f"Mathlib.olean: `{json.dumps(d['mathlib_olean_sha256'])}`.", '',
         '## Lake-Manifeste im Repo', '',
         f'„entspricht den Replay-Pins“ heißt: dasselbe Paketset und dieselbe Revisionen. Verbindlich ist nur `{KANONISCH}` '
         '(der Paketsatz, den der Replay benutzt). Die anderen Manifeste gehören älteren Projektständen (Mason-Nachträge) '
         'oder fremden Beständen (Alpöge/Sernau mit Lean v4.35.0) und sind nicht Teil des Replays; Abweichungen dort sind '
         'festgehalten, aber kein Fehler.', '',
         '| Manifest | SHA-256 | Toolchain | entspricht den Replay-Pins | Abweichungen |', '|---|---|---|---|---|']
    t += [f"| `{m['pfad']}` | `{m['sha256']}` | {m['toolchain'] or '–'} | {'ja' if m['entspricht_den_replay_pins'] else 'nein'} | "
          f"{', '.join(m['abweichungen']) or '–'} |" for m in d['manifeste']]
    t += ['', '## Toolchain-Dateien im Repo', '', '| Datei | Inhalt |', '|---|---|',
          *[f"| `{x['pfad']}` | `{x['inhalt']}` |" for x in d['toolchain_dateien']], '', '## Nachprüfung auf dem Rechner', '']
    t += [f'- {p}.' for p in d['pruefung']]
    t += ['', 'Quittung: `' + json.dumps(d['quittung'], ensure_ascii=False) + '`', '']
    return '\n'.join(t)


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--check', action='store_true', help='nichts schreiben; Abweichungen sind Fehler')
    args = p.parse_args()
    d = sammeln()
    gemeldet = list(d['pruefung'])      # was dieser Lauf geprüft hat; die übernommenen Vermerke gehören zur gespeicherten Fassung
    uebernommen = 0
    if args.check and AUSGABEN[0].is_file():
        try:
            uebernommen = uebernehmen(d, json.loads(AUSGABEN[0].read_text(encoding='utf-8')))
        except json.JSONDecodeError:
            pass          # die unverständliche Fassung wird unten als Abweichung gemeldet
    ausgaben = dict(zip(AUSGABEN, [json.dumps(d, ensure_ascii=False, indent=1) + '\n', render(d)]))
    for datei, wert in ausgaben.items():
        if args.check:
            if not datei.is_file() or datei.read_text(encoding='utf-8') != wert:
                raise SystemExit('TOOLCHAIN_LOCKS_FAIL ' + datei.relative_to(ROOT).as_posix())
        else:
            datei.write_text(wert, encoding='utf-8')
    print('TOOLCHAIN_LOCKS_OK', d['lean']['version'], len(d['werkzeuge']), 'tools', len(d['bibliotheken']), 'packages',
          len(d['manifeste']), 'manifests', len(d['toolchain_dateien']), 'toolchain files;', '; '.join(gemeldet)
          + (f'; AUF DIESEM RECHNER NICHT NACHGEPRÜFT: {uebernommen} örtliche Angaben aus der gespeicherten Fassung übernommen'
             if uebernommen else ''))


if __name__ == '__main__':
    main()
