#!/usr/bin/env python3
"""Fail-closed format checks for the eight scientific integrity principles.

Semantic mathematical review remains a human responsibility.  This gate checks
that the binding policy, agent instructions and review template are present and
that any optional machine-readable claim audit is complete and has no negative
final verdict or open P0/P1 finding.
"""
from __future__ import annotations

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
PRINCIPLES = {
    "P01": "Zero Fitting",
    "P02": "Anti-Circularity",
    "P03": "Independent Derivation",
    "P04": "Fixed-Input Validation",
    "P05": "Predictive Validation",
    "P06": "No Post-hoc Adjustment",
    "P07": "Independent Verification",
    "P08": "Falsification First",
}
STATUSES = {"PASS", "PARTIAL", "MISSING", "ERROR", "JUDGMENT"}
RESOLUTIONS = {"closed", "open", "not-applicable"}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def check_policy(root: Path) -> None:
    policy = root / "docs/SCIENTIFIC_INTEGRITY.md"
    agents = root / "AGENTS.md"
    require(policy.is_file(), "missing docs/SCIENTIFIC_INTEGRITY.md")
    require(agents.is_file(), "missing AGENTS.md")
    policy_text = " ".join(policy.read_text(encoding="utf-8").split())
    agents_text = " ".join(agents.read_text(encoding="utf-8").split())
    for principle in PRINCIPLES.values():
        require(principle in policy_text, f"policy missing {principle}")
        require(principle in agents_text, f"AGENTS.md missing {principle}")
    require("niemals" in policy_text and "Parameter-Fitting" in policy_text,
            "fitness/fitting distinction missing")
    for relative in ("docs/METHODIK.md", "docs/REPRODUZIEREN.md",
                     "forschung/abdeckung/AUDIT_LEITFADEN.md"):
        text = (root / relative).read_text(encoding="utf-8")
        require("SCIENTIFIC_INTEGRITY.md" in text, f"policy not linked from {relative}")


def check_template(root: Path) -> None:
    path = root / "docs/SCIENTIFIC_INTEGRITY_REVIEW_TEMPLATE.md"
    require(path.is_file(), "missing integrity review template")
    text = path.read_text(encoding="utf-8")
    for cid, principle in PRINCIPLES.items():
        require(text.count(f"| {cid} | {principle} |") == 1,
                f"template row missing or duplicate: {cid}")
    require("PENDING" in text, "template must remain explicitly unfilled")


def check_claim_audits(root: Path) -> int:
    directory = root / "forschung/abdeckung/claims"
    if not directory.is_dir():
        return 0
    checked = 0
    for path in sorted(directory.glob("*.json")):
        payload = json.loads(path.read_text(encoding="utf-8"))
        if "integrity_audit" not in payload:
            continue
        rows = payload["integrity_audit"]
        require(isinstance(rows, list) and len(rows) == 8,
                f"{path.name}: integrity_audit must contain eight rows")
        ids = [row.get("id") for row in rows if isinstance(row, dict)]
        require(len(set(ids)) == 8 and set(ids) == set(PRINCIPLES),
                f"{path.name}: integrity_audit IDs must be P01 through P08")
        for row in rows:
            cid = row["id"]
            require(row.get("principle") == PRINCIPLES[cid],
                    f"{path.name}: principle mismatch {cid}")
            status = row.get("status")
            severity = row.get("severity")
            level = row.get("evidence_level")
            resolution = row.get("resolution")
            require(status in STATUSES, f"{path.name}: invalid status {cid}")
            require(severity in {"P0", "P1", "P2"}, f"{path.name}: invalid severity {cid}")
            require(level in {"L0", "L1", "L2"}, f"{path.name}: invalid evidence level {cid}")
            require(resolution in RESOLUTIONS, f"{path.name}: invalid resolution {cid}")
            require(bool(row.get("evidence", "").strip()),
                    f"{path.name}: missing evidence {cid}")
            require(bool(row.get("action", "").strip()),
                    f"{path.name}: missing action {cid}")
            require(not (status == "PASS" and level == "L2"),
                    f"{path.name}: L2 cannot support PASS {cid}")
            require(status not in {"PARTIAL", "MISSING", "ERROR"},
                    f"{path.name}: negative final verdict {cid}")
            require(not (resolution == "open" and severity in {"P0", "P1"}),
                    f"{path.name}: open blocking finding {cid}")
        checked += 1
    return checked


def main() -> int:
    check_policy(ROOT)
    check_template(ROOT)
    count = check_claim_audits(ROOT)
    print(f"SCIENTIFIC_INTEGRITY_OK eight principles; {count} machine-readable claim audits")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as error:
        print(f"SCIENTIFIC_INTEGRITY_FAILED {error}", file=sys.stderr)
        sys.exit(1)
