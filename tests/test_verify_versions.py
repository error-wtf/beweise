"""Gegenproben für den Fassungsabgleich (tools/verify_versions.py): die echte Abgleichsdatei besteht gegen das
Repo; eine veränderte Repo-Datei, eine nicht gedeckte Datei und eine veraltete Zählung werden abgewiesen, dazu jede
veränderte Form der Abgleichsdatei, die auch ohne Ortsordner feststeht (Felder, Stand, Ordnerliste, Lage und Zählung
der Ortsangaben, Reihenfolge).
Die Vergleiche gegen die Ortsordner laufen nur, wo diese vorhanden sind (frischer Klon: übersprungen)."""
import importlib.util
import json
import tempfile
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


class NachtragTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name) / 'lean'
        self.ordner = self.base / 'm1'
        self.ordner.mkdir(parents=True)
        self.p = self.ordner / 'A.lean'
        self.p.write_bytes(b'beispiel')
        self.soll = {'m1': (1, vv.sha(b'm1/A.lean\0' + vv.sha(b'beispiel').encode() + b'\n'))}

    def pruefen(self):
        return vv.nachtraege_pruefen(self.base, list(self.base.rglob('*.lean')), self.soll)

    def test_pfad_und_inhalt(self):
        self.assertEqual(self.pruefen(), {'m1': 1})
        self.p.write_bytes(b'geaendert')
        with self.assertRaisesRegex(SystemExit, 'contents differ'):
            self.pruefen()
        self.p.write_bytes(b'beispiel')
        self.p.rename(self.ordner / 'B.lean')
        with self.assertRaisesRegex(SystemExit, 'paths or contents differ'):
            self.pruefen()

    def test_zusaetzliche_und_fehlende_datei(self):
        neu = self.ordner / 'Neu.lean'
        neu.write_bytes(b'neu')
        with self.assertRaisesRegex(SystemExit, 'count differs'):
            self.pruefen()
        neu.unlink()
        self.p.unlink()
        with self.assertRaisesRegex(SystemExit, 'count differs'):
            self.pruefen()

    def test_fremde_datei_bleibt_im_historischen_abgleich(self):
        # Auch eine neu angelegte Datei direkt unter lean/ bleibt meldepflichtig.
        self.p.unlink()
        self.ordner.rmdir()
        (self.base / 'Alt.lean').write_bytes(b'alt')
        (self.base / 'Neu.lean').write_bytes(b'neu')
        with self.assertRaisesRegex(SystemExit, 'Lean file missing from the repo: lean/Neu.lean'):
            vv.sammeln(ROOT, self.base.parent, ['lean'], {vv.sha(b'alt'): ['Alt.lean']})

    def test_symlink_ist_keine_kopie(self):
        self.p.unlink()
        self.p.symlink_to(self.base / 'fehlt')
        with self.assertRaisesRegex(SystemExit, 'invalid supplementary file'):
            self.pruefen()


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
