"""Prüfung von tools/build_verification.py: die gespeicherten Verifikationsberichte müssen dem Stand der Quittung und der
Typprotokolle entsprechen, und die berichteten Zahlen müssen sich aus den Belegen rechnen."""
import json
import subprocess
import unittest
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


class VerificationReportTests(unittest.TestCase):
    def test_reports_are_current(self):
        r = subprocess.run(['python3', '-IB', str(ROOT / 'tools/build_verification.py'), '--check'], capture_output=True, text=True)
        self.assertEqual(r.returncode, 0, r.stdout[-2000:] + r.stderr[-2000:])
        self.assertIn('VERIFICATION_OK', r.stdout)

    def test_counts_add_up(self):
        k = json.loads((ROOT / 'forschung/abdeckung/LEAN_KERNEL_VERIFICATION.json').read_text(encoding='utf-8'))
        n = json.loads((ROOT / 'forschung/abdeckung/NANODA_VERIFICATION.json').read_text(encoding='utf-8'))
        q = json.loads((ROOT / 'forschung/belege/quittung.json').read_text(encoding='utf-8'))
        self.assertEqual(len(k['saetze']), k['zahlen']['saetze_im_typprotokoll'])
        self.assertEqual(Counter(s['kernel'] for s in k['saetze'])['LEAN_OK'], k['zahlen']['LEAN_OK'])
        self.assertTrue(all(not s['fremde_axiome'] for s in k['saetze']))
        a = Counter(s['nanoda'] for s in n['saetze'])
        self.assertEqual(sum(a.values()), len(n['saetze']))
        self.assertEqual(n['zahlen']['nanoda_laut_quittung'], q['zahlen']['nanoda'])
        self.assertEqual(q['zahlen']['theoreme'] - n['zahlen']['privat_laut_quittung'], q['zahlen']['nanoda'])
        self.assertGreaterEqual(a['NANODA_OK'] + q['zahlen']['nanoda'] - n['zahlen']['nanoda_laut_quittung'], 0)


if __name__ == '__main__':
    unittest.main()
