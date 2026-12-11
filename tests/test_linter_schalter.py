"""Linter-Abschaltungen im streng geprüften Bestand stehen fest. Festlegung vom 10.12.2026: In einer als geprüft geführten
Fassung wird kein Linter abgeschaltet. Gemessen am 11.12.2026 nach Lauf 13: Eine überlieferte Zeile eines Originals und 13
Zeilen in neun der 35 reparierten Fassungen, alle `set_option linter.unusedVariables false in`, jede unmittelbar vor einer
Deklaration (also nur für diese). Der Beschluss im Journal (DECISIONS.md, 11.12.2026) macht daraus eine enge, geprüfte
Ausnahme: Voraussetzungen der Originalaussage bleiben in der Signatur und werden vom Beweis nicht benutzt; die drei Wege,
die Zeilen zu entfernen, ändern Aussage, Aussagentext oder Beweis. Dieser Test legt jede Zeile fest. Eine weitere macht ihn rot;
sie braucht einen Beschluss im Journal, ihre Begründung im Prüfstand und ihren Eintrag hier."""
import json
import re
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ZEILE = re.compile(r'^\s*set_option\s+linter\.([A-Za-z.]+)\s+false(\s+in)?\s*$')
REPARATUR = 'forschung/fassungen-korrigiert/2026-12-11/'
# Repo-Pfad der geprüften Quelle → (Linter, Zahl der Zeilen). Das Original `MasonGeneral/Loop.lean` führt seine Zeile seit
# seinem Entwurf (Stil-Linter, ohne `in`); sie ist keine Reparatur und wird nicht angefasst.
FEST = {
    'eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean': ('style.haveILetI', 1),
    REPARATUR + 'SSZ-Einzelbezug/RadialCoverCertificate.lean': ('unusedVariables', 2),        # radialLower, liftToSphere
    REPARATUR + 'SSZ-Identifizierbarkeit/dn_closure.lean': ('unusedVariables', 2),             # exp_arg_pos_lt_two, cD_mul_cN
    REPARATUR + 'SSZ-Identifizierbarkeit/nogo_stack.lean': ('unusedVariables', 2),            # donly_undistinguishable, nogo_twoChannel_proportional
    REPARATUR + 'SSZ-TransportErg/SagnacFormal.lean': ('unusedVariables', 1),                 # sagnac_full_holonomy
    REPARATUR + 'SSZ-TransportErg/a0_s5_b_nicht_kovariant.lean': ('unusedVariables', 2),      # ratio_gt_one, iteration_lemma
    REPARATUR + 'SSZ-TransportErg/kink_nullmode.lean': ('unusedVariables', 1),                # kink_energy_full_line_invariant
    REPARATUR + 'SSZ-TransportErg/t14_underdetermination.lean': ('unusedVariables', 1),       # t14_underdetermination
    REPARATUR + 'SSZ-Traversalsegmente/DiscreteLaplacianExact.lean': ('unusedVariables', 1),  # stencil_annihilates_const_iff
    REPARATUR + 'SSZ-Traversalsegmente/TraversalKernelV1.lean': ('unusedVariables', 1),       # closure_forbidden
}


def ohne_kommentare(text):
    """Zeile für Zeile: Block- und Zeilenkommentare weg (ein genanntes `set_option` im Kommentar ist keine Zeile)."""
    text = re.sub(r'/-.*?-/', lambda m: '\n' * m[0].count('\n'), text, flags=re.S)
    return re.sub(r'--[^\n]*', '', text)


class LinterSchalter(unittest.TestCase):

    def schalter(self):
        quittung = json.loads((ROOT / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))
        funde = {}
        for row in quittung['module']:
            if row['status'].startswith('STRENG'):
                zeilen = [ZEILE.match(z) for z in ohne_kommentare((ROOT / row['pfad']).read_text(encoding='utf-8')).splitlines()]
                funde[row['pfad']] = [m for m in zeilen if m]
        return {pfad: v for pfad, v in funde.items() if v}

    def test_jede_zeile_steht_fest(self):
        funde = self.schalter()
        self.assertEqual({pfad: (v[0][1], len(v)) for pfad, v in funde.items()}, FEST)

    def test_reparaturen_nur_der_eine_stil_linter_und_nur_fuer_eine_deklaration(self):
        funde = self.schalter()
        reparatur = {pfad: v for pfad, v in funde.items() if pfad.startswith(REPARATUR)}
        self.assertEqual((len(reparatur), sum(len(v) for v in reparatur.values())), (9, 13))
        for pfad, v in reparatur.items():
            with self.subTest(pfad=pfad):
                self.assertTrue(all(m[1] == 'unusedVariables' and m[2] for m in v), pfad)
        # Die Ausnahme betrifft keine Fassung, die nur Beweisinneres ändert: die Zeilen gehören zu dokumentierten Reparaturen.
        herkunft = json.loads((ROOT / json.loads((ROOT / 'forschung/module.json').read_text(encoding='utf-8'))['herkunft'])
                              .read_text(encoding='utf-8'))['dateien']
        self.assertTrue({pfad for pfad in reparatur} <= {e['repo'] for e in herkunft})

    def test_pruefstand_und_aenderungen_nennen_die_zahl(self):
        satz = '9 der 35 reparierten Fassungen enthalten 13 Zeilen `set_option linter.unusedVariables false in`'
        for name in ('forschung/PRUEFSTAND.md', 'CHANGELOG.md'):
            with self.subTest(datei=name):
                self.assertIn(satz, (ROOT / name).read_text(encoding='utf-8'))


if __name__ == '__main__':
    unittest.main()
