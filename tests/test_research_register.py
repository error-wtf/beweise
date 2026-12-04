"""Counter-checks for the research register gate (tools/build_research_register.py): the real data passes,
and every drift the gate promises to catch is rejected (tampered hash, replay/receipt drift, stale count marker,
stale page)."""
import importlib.util
import json
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
spec = importlib.util.spec_from_file_location('build_research_register', ROOT / 'tools/build_research_register.py')
assert spec is not None and spec.loader is not None
reg = importlib.util.module_from_spec(spec)
spec.loader.exec_module(reg)


def tampered(rows):
    rows = json.loads(json.dumps(rows))
    rows[0]['source_sha256'] = ('0' if rows[0]['source_sha256'][0] != '0' else '1') + rows[0]['source_sha256'][1:]
    return rows


class ResearchRegisterTests(unittest.TestCase):
    def test_replay_lists_match_receipt(self):
        rows = reg.load_receipt()
        listed = reg.modules_from_replay(reg.REPLAY.read_text(encoding='utf-8'))
        reg.verify_lists(rows, listed)
        self.assertEqual(len(rows), len(listed))
        self.assertEqual(sorted(set(listed.values())), ['RH', 'SSZ'])

    def test_source_hashes_pass(self):
        reg.verify_sources(reg.load_receipt())

    def test_tampered_hash_rejected(self):
        with self.assertRaises(SystemExit):
            reg.verify_sources(tampered(reg.load_receipt()))

    def test_replay_receipt_drift_rejected(self):
        rows = reg.load_receipt()
        listed = reg.modules_from_replay(reg.REPLAY.read_text(encoding='utf-8'))
        name = next(iter(listed))
        with self.assertRaises(SystemExit):
            reg.verify_lists(rows, {k: v for k, v in listed.items() if k != name})
        with self.assertRaises(SystemExit):
            reg.verify_lists(rows[:-1], listed)

    def test_marker_must_match_receipt(self):
        rows = reg.load_receipt()
        modules, declarations = len(rows), sum(len(r['declarations']) for r in rows)
        reg.verify_marker(rows, f'x\n<!-- research-register: modules={modules} declarations={declarations} -->\n')
        with self.assertRaises(SystemExit):
            reg.verify_marker(rows, f'<!-- research-register: modules={modules + 1} declarations={declarations} -->')
        with self.assertRaises(SystemExit):
            reg.verify_marker(rows, 'no marker here')

    def test_generated_page_is_current(self):
        rows = reg.load_receipt()
        listed = reg.modules_from_replay(reg.REPLAY.read_text(encoding='utf-8'))
        self.assertEqual(reg.OUTPUT.read_text(encoding='utf-8'), reg.render(rows, listed))

    def test_missing_or_duplicate_source_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = Path(tmp)
            (base / 'forschung/a').mkdir(parents=True)
            with self.assertRaises(SystemExit):
                reg.source_path('Nowhere', base)
            (base / 'forschung/a/Nowhere.lean').write_text('x')
            self.assertEqual(reg.source_path('Nowhere', base).name, 'Nowhere.lean')
            (base / 'forschung/b').mkdir()
            (base / 'forschung/b/Nowhere.lean').write_text('y')
            with self.assertRaises(SystemExit):
                reg.source_path('Nowhere', base)


if __name__ == '__main__':
    unittest.main()
