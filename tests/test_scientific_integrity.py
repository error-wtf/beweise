"""Regression tests for the eight-principle scientific integrity gate."""
import importlib.util
import json
from pathlib import Path
import shutil
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
SPEC = importlib.util.spec_from_file_location(
    "check_scientific_integrity", ROOT / "tools/check_scientific_integrity.py"
)
assert SPEC is not None and SPEC.loader is not None
GATE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(GATE)


class ScientificIntegrityTests(unittest.TestCase):
    def test_real_policy_template_and_claim_audits_pass(self):
        GATE.check_policy(ROOT)
        GATE.check_template(ROOT)
        self.assertGreaterEqual(GATE.check_claim_audits(ROOT), 0)

    def test_missing_principle_fails_closed(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            shutil.copytree(ROOT / "docs", root / "docs")
            shutil.copy2(ROOT / "AGENTS.md", root / "AGENTS.md")
            target = root / "forschung/abdeckung"
            target.mkdir(parents=True)
            shutil.copy2(
                ROOT / "forschung/abdeckung/AUDIT_LEITFADEN.md",
                target / "AUDIT_LEITFADEN.md",
            )
            policy = root / "docs/SCIENTIFIC_INTEGRITY.md"
            policy.write_text(
                policy.read_text(encoding="utf-8").replace("Zero Fitting", ""),
                encoding="utf-8",
            )
            with self.assertRaises(ValueError):
                GATE.check_policy(root)

    def test_optional_claim_audit_rejects_open_p1(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            claims = root / "forschung/abdeckung/claims"
            claims.mkdir(parents=True)
            rows = []
            for cid, principle in GATE.PRINCIPLES.items():
                rows.append({
                    "id": cid,
                    "principle": principle,
                    "status": "PASS",
                    "severity": "P2",
                    "evidence_level": "L0",
                    "evidence": "primary artifact",
                    "action": "none",
                    "resolution": "closed",
                })
            path = claims / "unit.json"
            path.write_text(json.dumps({"integrity_audit": rows}), encoding="utf-8")
            self.assertEqual(GATE.check_claim_audits(root), 1)
            rows[6]["severity"] = "P1"
            rows[6]["resolution"] = "open"
            path.write_text(json.dumps({"integrity_audit": rows}), encoding="utf-8")
            with self.assertRaises(ValueError):
                GATE.check_claim_audits(root)


if __name__ == "__main__":
    unittest.main()
