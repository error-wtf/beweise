import math as m
from pathlib import Path
import runpy
import unittest

api = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'tools/v25_optics.py'))


class Optics(unittest.TestCase):
    def test_times(self):
        for k in (1e-280, 1, 1e280):
            beta, d, eta = api['timing'](4*k, k)
            self.assertAlmostEqual(beta, .6)
            self.assertAlmostEqual(d, .8)
            self.assertAlmostEqual(eta, m.log(2))
        self.assertEqual(api['timing'](1, 1), (0, 1, 0))
        for bad in (0, -1, m.inf, m.nan):
            with self.assertRaises(ValueError):
                api['timing'](1, bad)

    def test_aberration_and_inverse(self):
        boost = api['aberration']
        for k in range(41):
            x = k/20-1
            r = m.sqrt(1-x*x)
            v = (x, .6*r, .8*r)
            w = boost(4, 1, v)
            self.assertAlmostEqual(m.hypot(*w), 1)
            self.assertLess(m.dist(boost(1, 4, w), v), 1e-12)
        self.assertLess(m.dist(boost(4, 1, (0, 1, 0)), (-.6, .8, 0)), 1e-14)

    def test_cross_section_anchor(self):
        def cross(t):
            return 0.25/m.sin(t/2)**4
        for anchor in (0, 2):
            b2 = api['impact_sq'](cross, 1, m.pi, anchor)
            self.assertAlmostEqual(b2, 1/m.tan(.5)**2 + anchor**2, delta=2e-6)

    def test_abel_pair(self):
        for n in (1, 2, 3, 5):
            coeff = m.sqrt(m.pi)*m.gamma((n+1)/2)/m.gamma((n+2)/2)
            for radius in (1, 2, 5):
                expected = radius**(-n)
                self.assertAlmostEqual(api['bend'](lambda r: r**(-n), radius),
                                       coeff*expected, delta=1e-6)
                self.assertAlmostEqual(api['invert'](lambda b: coeff*b**(-n), radius),
                                       expected, delta=1e-6)
        self.assertEqual(api['bend'](lambda _: 0, 2), 0)

    def test_roundtrip(self):
        def profile(r):
            return 2/r + 7.6/r**2
        for r in (15, 30, 60, 120):
            result = api['invert'](lambda b: api['bend'](profile, b, 256), r, 256)
            self.assertAlmostEqual(result, profile(r), delta=3e-7)
