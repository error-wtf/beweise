# Review of B19 and SSZ additions

Local coordinator, 2027-01-01 UTC. Applies separately to the B19 reduction and the SSZ identities and draft. Status of the global claims remains OPEN.

| Principle | Status | Severity | Evidence | Finding and action |
|---|---|---|---|---|
| P01 Zero fitting | PASS | P2 | L0 B19BudgetBridge, SSZ §§1–4 | Fixed cutoffs and exact rational coefficients, no observed data. Done. |
| P02 Anti-circularity | PASS | P2 | L0 budget_iff, rh_of_mid_high, SSZ §§2–4 | Budget retained as an input. Field calibration precedes the plateau identification. Done. |
| P03 Independent derivation | PARTIAL | P1 | L0 SSZ §§1–5, B19 error_budget | Algebra and reduction explicit. Global analysis requires independent mathematical review. Open. |
| P04 Fixed inputs | PASS | P2 | L0 sources.sha256, pins, binaries | Rebuild from fixed revisions with warning-as-error and only three standard axioms. Done. |
| P05 Predictive validation | JUDGMENT | P2 | L0 README scope | Pure mathematics. No observational prediction tested. Done. |
| P06 No post-hoc adjustment | PASS | P2 | L0 SSZTail, B19BudgetBridge | No changed thresholds. Initial real division definitions needed noncomputable annotations. The first probe also lacked the B16 namespace. Both corrected without changing types. Done. |
| P07 Independent verification | PARTIAL | P1 | L0 four logs, verify.sh | Kernel and Nanoda rechecks cover formal targets only. External review of the analytic steps remains open. |
| P08 Falsification first | PASS | P2 | L0 control.log, SSZ §1 | Missing proof and hidden axiom rejected. Upper curve fails at terminal data and is used only for the limiting orbit. Done. |

The first build was restarted with a clean parallel dependency build. The initial archive check failed on manifest coverage. Relative to the base revision, 200 existing files were outside the root manifest and three entries had outdated hashes. The manifest is regenerated after adding the present materials. The existing archive coverage gap reported by check_release remains separate from the static integrity result.

The B19 import graph includes PTATGKernelAndHybridBridge through EnergyToA11. The dossier lists this dependency explicitly in sources.sha256. A filename or an axiom check alone does not establish mathematical independence of every intermediate claim. The five public B19 results are restricted to their actual Lean types.
