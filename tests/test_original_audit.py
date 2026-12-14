"""Auditzeilen, Grundklassen und überlappende Hinweise getrennt nachzählen."""
from pathlib import Path
import re
import unittest


class OriginalAudit(unittest.TestCase):
    def test_zeilen_und_hinweise(self):
        path = Path(__file__).resolve().parents[1] / 'forschung/abdeckung/dossiers/ORIGINAL_AUDIT_BATCH1_20261213.md'
        text = path.read_text(encoding='utf-8')
        keys = dict(re.findall(r'^- (D\d+) `([FTONX]+)`$', text, re.M))
        rows = [line.strip('|').split(' | ') for line in text.splitlines() if line.startswith('| D0')]
        self.assertEqual(len(keys), 17)
        self.assertCountEqual([row[0].strip() for row in rows], keys.keys())
        totals = [0] * 8
        themes = set()
        for row in rows:
            codes = keys[row[0].strip()]
            values = list(map(int, row[1:9]))
            flags = re.findall(r'C(\d+)→F(\d+)', row[9])
            marked = {int(i) for i, _ in flags}
            self.assertTrue(marked <= set(range(1, len(codes) + 1)))
            self.assertTrue(all(i in marked for i, c in enumerate(codes, 1) if c == 'X'))
            self.assertEqual(values[1:], [len(codes), *(codes.count(c) for c in 'FTONX'), len(marked)])
            totals = [x+y for x, y in zip(totals, values)]
            themes.update(int(f) for _, f in flags)
        self.assertEqual(themes, set(range(1, 14)))
        self.assertEqual(totals, [211, 112, 16, 25, 19, 40, 12, 18])
        self.assertIn('| Gesamt | ' + ' | '.join(map(str, totals)) + ' | 13 Themen |', text)
