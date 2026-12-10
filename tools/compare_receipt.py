#!/usr/bin/env python3
"""Vergleicht eine frisch erzeugte Replay-Quittung mit der archivierten forschung/belege/quittung.json.

    python3 -IB tools/compare_receipt.py NEUE_QUITTUNG.json

Strikt verglichen werden alle inhaltlichen Felder: Status, Toolchain, Bibliotheksrevisionen, Werkzeug- und
Modullisten-Hashes, Negativkontrollen, Zählungen, und je Modul Rolle, Quellhash, Status, Satz- und Abfragezahlen,
aufgeloeste Abfragen mit Axiomen, Korrekturen und der Hash der elaborierten Typen. Nicht verglichen werden
Zeitstempel, Laufzeiten, Hashes von .olean-Dateien und von Protokollen (sie enthalten absolute Pfade des
Rechners) sowie die Pfade der Bibliotheks-Caches (ihre Hashes werden verglichen). Gedacht für den Replay aus
einem frischen Klon oder aus der CI: Der Ausgang ist 0 nur bei Uebereinstimmung.
"""
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
STRENG = ('status', 'lean', 'bibliothek_revisionen', 'werkzeug_sha256', 'negativkontrollen', 'umfang', 'modulliste_sha256',
          'replay_sha256', 'zahlen', 'fehlgeschlagen', 'belegverzeichnis')
JE_MODUL = ('id', 'rolle', 'pfad', 'status', 'source_sha256', 'typen_sha256', 'theoreme', 'quelldatei_saetze', 'privat', 'abfragen',
            'deklarationen', 'fremdabfragen', 'abfrage_axiome', 'korrekturen', 'grund', 'nanoda', 'deklarierte_axiome', 'export_bytes')


def abweichungen(frisch, archiv):
    """Liste der Abweichungen; leer heißt inhaltsgleich."""
    funde = [f'{feld}: frisch {str(frisch.get(feld))[:90]!r} != archiv {str(archiv.get(feld))[:90]!r}'
             for feld in STRENG if frisch.get(feld) != archiv.get(feld)]
    if sorted(frisch.get('mathlib_olean_sha256', {}).values()) != sorted(archiv.get('mathlib_olean_sha256', {}).values()):
        funde.append('mathlib_olean_sha256: Hashes der Mathlib-Oleans weichen ab')
    a, b = {r['id']: r for r in archiv['module']}, {r['id']: r for r in frisch['module']}
    funde += [f'Modulmenge: {sorted(set(a) ^ set(b))[:6]}'] if set(a) != set(b) else []
    for i in sorted(set(a) & set(b)):
        funde += [f'{i}.{feld}: frisch {str(b[i].get(feld))[:70]!r} != archiv {str(a[i].get(feld))[:70]!r}' for feld in JE_MODUL if b[i].get(feld) != a[i].get(feld)]
    return funde


def main():
    if len(sys.argv) != 2:
        raise SystemExit(__doc__)
    frisch = json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'))
    archiv = json.loads((ROOT / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))
    funde = abweichungen(frisch, archiv)
    z = archiv['zahlen']
    if funde:
        print('RECEIPT_MISMATCH', len(funde), 'Abweichungen')
        for f in funde[:40]:
            print('  ', f)
        return 1
    print(f"RECEIPT_MATCH {z['gruppen']} groups; {z['module']} modules; {z['theoreme']} theorems ({z['nanoda']} Nanoda); "
          f"{z['deklarationen']} interface declarations; {len(archiv['module'])} rows identical in content")
    return 0


if __name__ == '__main__':
    sys.exit(main())
