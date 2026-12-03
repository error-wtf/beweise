"""Controls for the real archive gates. All changes are in fresh temporary copies."""
import hashlib
import json
from pathlib import Path
from runpy import run_path
import shutil
import tempfile
import unittest
from unittest.mock import patch

ROOT=Path(__file__).resolve().parents[1]
VERIFY_MANIFEST=run_path(str(ROOT/'tools/check_release.py'))['verify_manifest']
VERIFY_EVIDENCE=run_path(str(ROOT/'tools/verify_archive.py'))['verify_evidence']


class ManifestControls(unittest.TestCase):
    def setUp(self):
        work=tempfile.TemporaryDirectory(prefix='archive-gate-manifest-')
        self.addCleanup(work.cleanup)
        self.root=Path(work.name)
        self.source=self.root/'proof.lean'
        self.source.write_bytes(b'example : True := trivial\n')
        self.manifest=self.root/'SHA256SUMS'
        self.manifest.write_text(hashlib.sha256(self.source.read_bytes()).hexdigest()+'  proof.lean\n')

    def test_exact_input_passes(self):
        self.assertEqual(VERIFY_MANIFEST(self.root),1)

    def test_byte_flip_preserving_length_rejected(self):
        current=self.source.read_bytes(); changed=current.replace(b'True',b'Unit')
        self.assertEqual(len(current),len(changed)); self.assertNotEqual(current,changed)
        self.source.write_bytes(changed)
        with self.assertRaisesRegex(ValueError,'archive digest mismatch: proof.lean'):
            VERIFY_MANIFEST(self.root)

    def test_payload_unlisted_rejected(self):
        (self.root/'extra.lean').write_bytes(self.source.read_bytes())
        with self.assertRaisesRegex(ValueError,'manifest coverage mismatch:.*extra.lean'):
            VERIFY_MANIFEST(self.root)

    def test_duplicate_manifest_line_rejected(self):
        self.manifest.write_text(self.manifest.read_text()*2)
        with self.assertRaisesRegex(ValueError,'duplicate manifest entry: proof.lean'):
            VERIFY_MANIFEST(self.root)


class RealReceiptControls(unittest.TestCase):
    def setUp(self):
        work=tempfile.TemporaryDirectory(prefix='archive-gate-evidence-')
        self.addCleanup(work.cleanup)
        self.root=Path(work.name)
        for n in ('evidence/rh-20261202','evidence/replay-rh','evidence/replay-prime','eigen/riemann/replay'):
            shutil.copytree(ROOT/n,self.root/n)
        switch=patch.dict(VERIFY_EVIDENCE.__globals__,{'ROOT':self.root})
        switch.start()
        self.addCleanup(switch.stop)

    def mutate(self,change):
        p=self.root/'evidence/replay-rh/receipt.json'
        content=json.loads(p.read_text()); change(content)
        p.write_text(json.dumps(content))

    def test_actual_receipts_pass(self):
        _,_,fresh=VERIFY_EVIDENCE()
        src=self.root/'eigen/riemann/replay/src'
        self.assertEqual(fresh['replay-rh'],len(list(src.glob('*.lean'))))
        self.assertEqual(fresh['replay-prime'],1)

    def test_removed_required_row_rejected(self):
        self.mutate(lambda d:d['stages'].pop('ConditionalConsumer'))
        with self.assertRaisesRegex(ValueError,'incomplete or foreign RH replay module set: replay-rh'):
            VERIFY_EVIDENCE()

    def test_equal_cardinality_wrong_module_rejected(self):
        def swap(d): d['stages']['WrongConsumer']=d['stages'].pop('ConditionalConsumer')
        self.mutate(swap)
        with self.assertRaisesRegex(ValueError,'incomplete or foreign RH replay module set: replay-rh'):
            VERIFY_EVIDENCE()

    def test_missing_full_run_rejected(self):
        target=self.root/'evidence/replay-rh'
        target.rename(target.with_name('hidden-original'))
        with self.assertRaisesRegex(ValueError,'unexpected or missing RH replay directory'):
            VERIFY_EVIDENCE()

    def test_wrong_library_pin_rejected(self):
        self.mutate(lambda d:d['package_revisions'].update(mathlib='0'*40))
        with self.assertRaisesRegex(ValueError,'RH replay package revisions mismatch: replay-rh'):
            VERIFY_EVIDENCE()


if __name__=='__main__':
    unittest.main()
