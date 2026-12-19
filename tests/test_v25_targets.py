"""Die 32 Ziele aus den beiden V25-Toren von 0f96326 bleiben mit ihren elaborierten Typen erhalten.

Die beiden Prüfsummen stammen aus dem direkten Lean-Abgleich mit den damaligen Zieltypen.
Die Liste benennt die Ziele einzeln, damit eine Prüfung mit fehlenden Sätzen nicht genügt.
"""
import hashlib
import json
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
FORSCHUNG = ROOT / 'forschung'
ZIELE = {
    'CatMapErgodicity': (
        'CarmenCore.V25.',
        """torusMap_ergodic torusMap_mixing catMap_ergodic catMap_mixing
           goldBH_ergodic goldBH_mixing goldBH_sq_ergodic goldBH_sq_mixing
           catM4_ergodic catM4_mixing""".split(),
        '1dc1f6e6f3e8afed5f897b6c6569c5d7d0c901b3ad031f552194957d9d93f423',
    ),
    'SegmentationReconstruction2': (
        'CarmenCore.V25.Reconstruction.',
        """spiral_hasDerivAt spiral_speed arcHalf_eq_integral spiral_deriv_deriv spiral_curvature
           chordHalf_eq_dist arcChord_scale arcChord_even arcChord_limit_pi arcChord_limit_two
           arcChord_second_order arcChord_quadratic logSpiral_deriv twoScale_arcChord
           paperSub_value_zero paperSub_strictAnti paperSub_tendsto_two invSeg_tendsto_pi
           phiSeg_eq phiSeg_tendsto_pi invSeg_error_asymptotic invSeg_above_paperSub""".split(),
        '83b3120e07819b974bc6d87fab7341ae64dde20aa63d2621166c50d90a06899c',
    ),
}
AXIOME = {'propext', 'Classical.choice', 'Quot.sound'}


def typ_hash(typen):
    return hashlib.sha256(json.dumps(typen, ensure_ascii=False, sort_keys=True).encode()).hexdigest()


class V25Ziele(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        quittung = json.loads((FORSCHUNG / 'belege/quittung.json').read_bytes())
        cls.ordner = FORSCHUNG / quittung['belegverzeichnis'] / 'typen'
        cls.module = {r['modul']: r for r in quittung['module'] if r['gruppe'] == 'SSZ-V25'}

    def typen(self, modul):
        zeile = self.module[modul]
        self.assertEqual(zeile['status'], 'STRENG_NANODA')
        roh = (self.ordner / f'SSZ-V25__{modul}.json').read_bytes()
        self.assertEqual(hashlib.sha256(roh).hexdigest(), zeile['typen_sha256'])
        saetze = json.loads(roh)
        self.assertEqual(zeile['theoreme'], len(saetze))
        self.assertEqual(zeile['nanoda'], len(saetze))
        for s in saetze:
            self.assertLessEqual(set(s['axioms']), AXIOME, s['name'])
        typen = {s['name']: s['type'] for s in saetze}
        self.assertEqual(len(typen), len(saetze))
        return typen

    def test_fruehere_tore_unveraendert_bewiesen(self):
        for modul, (praefix, namen, erwartet) in ZIELE.items():
            with self.subTest(modul=modul):
                alle = self.typen(modul)
                ziele = {praefix + n: alle[praefix + n] for n in namen}
                self.assertEqual(len(ziele), len(namen))
                self.assertEqual(typ_hash(ziele), erwartet)

    def test_urspruengliche_torusbehauptungen_widerlegt(self):
        alle = self.typen('CatMapDynamicsErgodicErratum')
        for satz in ('not_ergodic_parabolic', 'not_mixing_parabolic',
                     'torusMap_ergodic_original_false', 'torusMap_mixing_original_false'):
            name = 'CarmenCore.V25.CatMapDynamicsErgodicErratum.' + satz
            self.assertTrue(alle[name].lstrip().startswith('¬'), name)
        # Die polymorphen Originalaussagen werden nicht nur in Universum 0 widerlegt.
        for satz in ('torusMap_ergodic_original_false', 'torusMap_mixing_original_false'):
            name = 'CarmenCore.V25.CatMapDynamicsErgodicErratum.' + satz
            self.assertRegex(alle[name], r'\{n : Type u(?:_\d+)?\}')
            self.assertNotIn('{n : Type} ', alle[name], name)
