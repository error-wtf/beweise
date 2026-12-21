import runpy
import unittest
from fractions import Fraction as F
from pathlib import Path

api = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'tools/v18_harmonic.py'))
F_VALUES, G_VALUES, H_VALUES, PHASES = (api[k] for k in
    ('F_VALUES', 'G_VALUES', 'H_VALUES', 'PHASES'))
determinant3, dot, gram = (api[k] for k in ('determinant3', 'dot', 'gram'))
projector_data, run_checks = api['projector_data'], api['run_checks']


class HarmonicInterferenceChecks(unittest.TestCase):
    def test_exact_finite_checks(self):
        result = run_checks()
        self.assertEqual(result["status"], "FINITE_EXACT_CHECK_ONLY")
        self.assertEqual(result["shifted_gram_entries"], 64)
        self.assertEqual(result["spectrum"], (F(0), F(4, 3), F(4, 3), F(4, 3)))

    def test_tetrahedron_and_projector(self):
        g, p, scaled = projector_data()
        self.assertEqual(g, scaled)
        self.assertEqual([dot(i, i) for i in PHASES], [F(1)]*4)
        self.assertTrue(all(dot(i, j) == F(-1, 3)
                            for i in PHASES for j in PHASES if i != j))
        self.assertEqual(sum(p[i][i] for i in PHASES), 3)

    def test_mode_minor_is_nonzero(self):
        minor = ((F_VALUES[0], G_VALUES[0], H_VALUES[0]),
                 (F_VALUES[1], G_VALUES[1], H_VALUES[1]),
                 (F_VALUES[2], G_VALUES[2], H_VALUES[2]))
        self.assertNotEqual(determinant3(minor), 0)

    def test_shift_changes_gram_matrix(self):
        self.assertEqual(gram(0), gram(4))
        self.assertNotEqual(gram(0), gram(1))
        self.assertEqual(gram(1)[0], (F(-1, 3), F(-1, 3), F(-1, 3), F(1)))
        for shift in PHASES:
            matrix = gram(shift)
            self.assertEqual(sum(x == 1 for row in matrix for x in row), 4)
            self.assertEqual(sum(x == F(-1, 3) for row in matrix for x in row), 12)
            self.assertEqual(matrix, tuple(gram(0)[(i-shift) % 4] for i in PHASES))


if __name__ == "__main__":
    unittest.main()
