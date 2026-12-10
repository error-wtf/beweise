"""Gegenprobe für den örtlichen Teil von TOOLCHAIN_LOCKS (tools/build_toolchain_locks.py): Unter --check dürfen nur die
Angaben aus der gespeicherten Fassung übernommen werden, die auf dem prüfenden Rechner gar nicht erhebbar sind."""
import copy
from runpy import run_path
import unittest
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]
UEBERNEHMEN=run_path(str(ROOT/'tools/build_toolchain_locks.py'))['uebernehmen']


def stand(toolchain=None,sha=None,pfad=None,rev=None,pruefung=None,werkzeug='a'):
    return {'schema_version': 1,
            'lean': {'toolchain': toolchain},
            'werkzeuge': [{'name': 'lean', 'sha256': werkzeug, 'sha256_auf_dem_rechner': sha, 'pfad': pfad}],
            'bibliotheken': [{'name': 'Mathlib', 'revision': 'r1', 'revision_auf_dem_rechner': rev}],
            'pruefung': pruefung or ['Toolchain auf dem Rechner nicht vorhanden; nur Repo-Teil geprüft']}


GESPEICHERT=stand('/toolchain/bin','a','/toolchain/bin/lean','r1',['alles stimmt'])


class ToolchainLocksTests(unittest.TestCase):
    def test_fehlende_ortliche_angaben_werden_uebernommen(self):
        frisch=stand()
        self.assertEqual(UEBERNEHMEN(frisch,GESPEICHERT),4)
        self.assertEqual(frisch,GESPEICHERT)

    def test_vorhandene_angaben_werden_nicht_ueberschrieben(self):
        frisch=stand('/andere/bin','b','/andere/bin/lean','r2',['alles stimmt'])
        self.assertEqual(UEBERNEHMEN(frisch,GESPEICHERT),0)
        self.assertEqual(frisch['lean']['toolchain'],'/andere/bin')
        self.assertEqual(frisch['werkzeuge'][0]['sha256_auf_dem_rechner'],'b')
        self.assertEqual(frisch['bibliotheken'][0]['revision_auf_dem_rechner'],'r2')

    def test_weichende_teile_gehoeren_nicht_zur_gespeicherten_fassung(self):
        """Ein Werkzeug mit anderem Hash aus der Quittung oder eine andere Paketrevision gehört nicht zur gespeicherten Fassung."""
        frisch=stand(werkzeug='c')
        UEBERNEHMEN(frisch,GESPEICHERT)
        self.assertIsNone(frisch['werkzeuge'][0]['sha256_auf_dem_rechner'])
        self.assertEqual(frisch['lean']['toolchain'],'/toolchain/bin')
        frisch=stand()
        frisch['bibliotheken'][0]['revision']='r9'
        UEBERNEHMEN(frisch,GESPEICHERT)
        self.assertIsNone(frisch['bibliotheken'][0]['revision_auf_dem_rechner'])

    def test_unpassende_gespeicherte_fassung_wird_nicht_benutzt(self):
        frisch=stand()
        for schlecht in (None, [], {**copy.deepcopy(GESPEICHERT), 'schema_version': 2}):
            self.assertEqual(UEBERNEHMEN(frisch,schlecht),0)
        self.assertEqual(frisch,stand())


if __name__=='__main__':
    unittest.main()
