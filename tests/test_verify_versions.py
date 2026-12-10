"""Gegenproben für den Fassungsabgleich (tools/verify_versions.py): die echte Abgleichsdatei besteht gegen das
Repo; eine veränderte Repo-Datei, eine nicht gedeckte Datei und eine veraltete Zählung werden abgewiesen, dazu jede
veränderte Form der Abgleichsdatei, die auch ohne Ortsordner feststeht (Felder, Stand, Ordnerliste, Lage und Zählung
der Ortsangaben, Reihenfolge).
Die Vergleiche gegen die Ortsordner laufen nur, wo diese vorhanden sind (frischer Klon: übersprungen)."""
import importlib.util
import json
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('verify_versions', ROOT / 'tools/verify_versions.py')
assert spec is not None and spec.loader is not None
vv = importlib.util.module_from_spec(spec)
spec.loader.exec_module(vv)
ORTSORDNER_DA = vv.sammeln(ROOT) is not None
OHNE_ORT = 'Ortsordner fehlen auf diesem Rechner'


def kopie(wert):
    return json.loads(json.dumps(wert))


class VerifyVersionsTests(unittest.TestCase):
    def setUp(self):
        self.bericht = json.loads(vv.AUSGABE.read_text(encoding='utf-8'))

    def test_real_data_pass(self):
        z = vv.pruefen(ROOT, self.bericht)
        self.assertEqual(z['ordner'], 24)
        self.assertGreater(z['streck'], 10)
        self.assertGreater(z['vorlage'], 30)
        self.assertEqual(z['streck'] + z['vorlage'], z['verschieden'])
        self.assertEqual(vv.AUSGABE.read_text(encoding='utf-8'), vv.text(self.bericht))
        if ORTSORDNER_DA:
            self.assertEqual(vv.sammeln(ROOT) | {'zahlen': z}, self.bericht)

    def test_changed_repo_file_rejected(self):
        bericht = kopie(self.bericht)
        bericht['dateien'][0]['repo'] = 'README.md'      # vorhanden, aber anderer Inhalt
        with self.assertRaisesRegex(SystemExit, 'stored repo file differs'):
            vv.pruefen(ROOT, bericht)

    def test_uncovered_file_rejected(self):
        bericht = kopie(self.bericht)
        bericht['dateien'].append({'sha256': vv.sha((ROOT / 'tools/verify_versions.py').read_bytes()), 'name': 'Nirgendwo.lean',
                                   'repo': 'tools/verify_versions.py', 'orte': ['x/Nirgendwo.lean']})      # vorhanden, aber nicht gedeckt
        with self.assertRaisesRegex(SystemExit, 'not covered by the strict replay'):
            vv.pruefen(ROOT, bericht)

    def test_stale_counts_rejected(self):
        for feld in ('streck', 'vorlage', 'vorkommen', 'ordner'):
            bericht = kopie(self.bericht)
            bericht['zahlen'][feld] += 1
            with self.assertRaisesRegex(SystemExit, 'stored counts are stale'):
                vv.pruefen(ROOT, bericht)

    def test_aufbau_gegenproben(self):
        """Läuft auf jedem Rechner (auch ohne Ortsordner): der Aufbau der gespeicherten Abgleichsdatei ist verteidigt."""
        e0 = self.bericht['dateien'][0]
        mehrere = next(e for e in self.bericht['dateien'] if len({vv.ordner_index(o) for o in e['orte']}) > 1)
        faelle = [
            ('unexpected fields in stored comparison', lambda b: b.update(__gegenprobe__=0)),
            ('stored date or root differs', lambda b: b.update(stand='1999-01-01')),
            ('stored folder list differs from the list of the tool', lambda b: b['ordner'].reverse()),
            ('unexpected fields or no local place in a stored entry', lambda b: b['dateien'][0].pop('name')),
            ('local path outside the listed folders', lambda b: b['dateien'][0].update(orte=['x/' + e0['name']] + e0['orte'][1:])),
            ('local places of a stored entry are not in folder order',
             lambda b: b['dateien'][b['dateien'].index(mehrere)].update(orte=list(reversed(mehrere['orte'])))),
            ('file name differs between a stored entry and its local places', lambda b: b['dateien'][0].update(name='Anderer.lean')),
            ('stored file counts of the folders are stale', lambda b: b['ordner'][0].update(dateien=b['ordner'][0]['dateien'] + 1)),
            ('stored entries are not sorted by SHA-256', lambda b: b['dateien'].reverse()),
        ]
        for meldung, veraendern in faelle:
            with self.subTest(meldung=meldung):
                bericht = kopie(self.bericht)
                veraendern(bericht)
                with self.assertRaisesRegex(SystemExit, meldung):
                    vv.pruefen(ROOT, bericht)

    @unittest.skipIf(not ORTSORDNER_DA, OHNE_ORT)
    def test_local_folders_still_match(self):
        frisch = vv.sammeln(ROOT)
        self.assertEqual({e['sha256'] for e in frisch['dateien']}, {e['sha256'] for e in self.bericht['dateien']})
        self.assertEqual([o['dateien'] for o in frisch['ordner']], [o['dateien'] for o in self.bericht['ordner']])


if __name__ == '__main__':
    unittest.main()
