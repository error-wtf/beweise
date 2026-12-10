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
VERIFY_SSZ=run_path(str(ROOT/'tools/verify_ssz.py'))['verify_scope']
READ_SSZ_AXIOMS=run_path(str(ROOT/'tools/verify_ssz_related.py'))['axiom_readback']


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


class SSZScopeControls(unittest.TestCase):
    def setUp(self):
        work=tempfile.TemporaryDirectory(prefix='archive-gate-ssz-')
        self.addCleanup(work.cleanup)
        self.root=Path(work.name)
        self.inventory=self.root/'register/ssz-provenienz.json'
        data=json.loads((ROOT/'register/ssz-provenienz.json').read_text())
        for item in data['rows']:
            for name in item['archive_paths']:
                target=self.root/name
                target.parent.mkdir(parents=True,exist_ok=True)
                shutil.copyfile(ROOT/name,target)
        self.inventory.parent.mkdir(); self.inventory.write_text(json.dumps(data))
        switch=patch.dict(VERIFY_SSZ.__globals__,{'ROOT':self.root,'PROJECT':self.root/'eigen/ssz/ergaenzungen/portal-v2'})
        switch.start(); self.addCleanup(switch.stop)
        self.data=data

    def test_scoped_ssz_inventory_passes(self):
        measured,_=VERIFY_SSZ()
        self.assertGreater(measured['SOURCE_IMPORTED'],0)
        self.assertEqual(sum(measured.values()),len(self.data['rows']))

    def test_unregistered_proof_is_rejected(self):
        name=next(row['archive_paths'][0] for row in self.data['rows'] if row['status']=='SOURCE_IMPORTED')
        source=self.root/name
        shutil.copyfile(source,source.with_name('Unregistered.lean'))
        with self.assertRaisesRegex(ValueError,'SSZ imported path set mismatch'):
            VERIFY_SSZ()

    def test_relabeling_nonmatching_bytes_is_rejected(self):
        row=next(row for row in self.data['rows'] if row['status']=='SOURCE_IMPORTED')
        row['sha256']='0'*64
        self.inventory.write_text(json.dumps(self.data))
        with self.assertRaisesRegex(ValueError,'SSZ source mismatch'):
            VERIFY_SSZ()


class SSZAxiomReadbackControls(unittest.TestCase):
    def setUp(self):
        self.raw=(ROOT/'evidence/ssz-verwandt/RindlerFrequencyCounterexample.log').read_text()

    def test_multiline_real_log_is_complete(self):
        a=READ_SSZ_AXIOMS(self.raw)
        self.assertEqual(len(a),2)
        self.assertEqual(a['RindlerFrequencyCounterexample.minkowski_pullback_coefficients'],
                         ['propext','Classical.choice','Quot.sound'])

    def test_nonstandard_axiom_in_wrapped_block_is_rejected(self):
        contaminated=self.raw.replace('Classical.choice,\n','archiveContamination,\n',1)
        self.assertNotEqual(contaminated,self.raw)
        with self.assertRaisesRegex(ValueError,'disallowed axiom output'):
            READ_SSZ_AXIOMS(contaminated)

    def test_duplicate_axiom_block_is_rejected(self):
        with self.assertRaisesRegex(ValueError,'duplicated axiom output'):
            READ_SSZ_AXIOMS(self.raw+self.raw)


class PreflightApplicability(unittest.TestCase):
    """Die Berechtigungs-Vorprüfung prüft nur, wo Forschungsbestände liegen. Auf einem Rechner ohne jede der Wurzeln des
    Skripts (frischer Klon, CI) bricht das Skript schon vor der eigentlichen Prüfung mit Endecode 1 ab (kein Benutzer, keine
    aufgelöste Wurzel); das Tor darf dort nicht scheitern, wo es nichts zu prüfen gibt."""

    def test_roots_are_the_literal_list_of_the_script(self):
        wurzeln=run_path(str(ROOT/'tools/check_release.py'))['forschungswurzeln'](ROOT/'tools/fix_research_permissions.sh')
        self.assertGreater(len(wurzeln),10)
        self.assertIn('/home/error/Dokumente/beweise',wurzeln)
        self.assertEqual(len(wurzeln),len(set(wurzeln)))
        self.assertTrue(all(w.startswith('/home/error/') for w in wurzeln))

    def test_script_without_root_list_is_rejected(self):
        forschungswurzeln=run_path(str(ROOT/'tools/check_release.py'))['forschungswurzeln']
        with tempfile.TemporaryDirectory() as td:
            skript=Path(td)/'x.sh'
            skript.write_text('ZIEL=error\n',encoding='utf-8')
            with self.assertRaisesRegex(ValueError,'list of standard roots not found'):
                forschungswurzeln(skript)
            skript.write_text('STANDARDWURZELN=(\n  # nur ein Kommentar\n)\n',encoding='utf-8')
            with self.assertRaisesRegex(ValueError,'empty list of standard roots'):
                forschungswurzeln(skript)

    def test_gate_applies_only_where_holdings_exist(self):
        bestand=run_path(str(ROOT/'tools/check_release.py'))['bestand_vorhanden']
        wurzeln=['/home/error/a','/home/error/b']
        gate=run_path(str(ROOT/'tools/check_release.py'))
        self.assertEqual(gate['BESTANDSPRUEFUNGEN'],{'register_originals.py'})
        self.assertLessEqual(gate['BESTANDSPRUEFUNGEN'],{c[0] for c in gate['TEILPRUEFUNGEN']})
        self.assertIn(('build_version_graph.py','--check'),gate['TEILPRUEFUNGEN'])
        self.assertFalse(bestand(wurzeln,vorhanden=lambda w: False))
        self.assertTrue(bestand(wurzeln,vorhanden=lambda w: w.endswith('/b')))
        self.assertFalse(bestand([],vorhanden=lambda w: True))


if __name__=='__main__':
    unittest.main()
