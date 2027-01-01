# Review of B19 and SSZ additions

Local coordinator, 2027-01-01 UTC. Applies separately to the B19 reduction and the SSZ identities and draft. Status of the global claims remains OPEN.

| Principle | Status | Severity | Evidence | Finding and action |
|---|---|---|---|---|
| P01 Zero fitting | PASS | P2 | L0 B19BudgetBridge, SSZ §§1–4 | Fixed cutoffs and exact rational coefficients, no observed data. Done. |
| P02 Anti-circularity | PASS | P2 | L0 budget_iff, rh_of_mid_high, midHighBudget_of_mid_and_high, SSZ §§2–4 | Every budget remains an explicit input; the mid/high split is one-way and conditional. Field calibration precedes the plateau identification. Done. |
| P03 Independent derivation | PARTIAL | P1 | L0 SSZ §§1–5, B19 error_budget | Algebra and reduction explicit. Global analysis requires independent mathematical review. Open. |
| P04 Fixed inputs | PASS | P2 | L0 sources.sha256, pins, binaries | Rebuild from fixed revisions with warning-as-error and only three standard axioms. Done. |
| P05 Predictive validation | JUDGMENT | P2 | L0 README scope | Pure mathematics. No observational prediction tested. Done. |
| P06 No post-hoc adjustment | PASS | P2 | L0 SSZTail, B19BudgetBridge | No changed thresholds. Initial real division definitions needed noncomputable annotations. The first probe also lacked the B16 namespace. Both corrected without changing types. Done. |
| P07 Independent verification | PARTIAL | P1 | L0 four logs, verify.sh | Kernel and Nanoda rechecks cover formal targets only. External review of the analytic steps remains open. |
| P08 Falsification first | PASS | P2 | L0 control.log, SSZ §1 | Missing proof and hidden axiom rejected. Upper curve fails at terminal data and is used only for the limiting orbit. Done. |

The first build was restarted with a clean parallel dependency build. The initial archive check failed on manifest coverage. Relative to the base revision, 200 existing files were outside the root manifest and three entries had outdated hashes. The manifest is regenerated after adding the present materials. The existing archive coverage gap reported by check_release remains separate from the static integrity result.

The B19 import graph includes PTATGKernelAndHybridBridge through EnergyToA11. The dossier lists this dependency explicitly in sources.sha256. A filename or an axiom check alone does not establish mathematical independence of every intermediate claim. The six public B19 results and the two open sub-budget definitions are restricted to their actual Lean types.

## Follow-up review and fresh replay

Two separate read-only subagent audits were completed on 2027-01-01. They are subagent evidence, not external human refereeing, and do not upgrade P03 or P07. The B19 audit found no logical gap in the bridge and confirmed that `MidHighBudget` is the precise remaining open estimate; its P2 comment about the duplicated private logarithm helper remains a documentation cleanup. The SSZ audit re-derived the local algebraic and analytic steps without finding an outright error. The global ODE, rearrangement and compactness arguments remain prose and open. SSZ.md now makes the excess/Hardy–Littlewood step, the free M1 charge parameter and the non-strict charge-scaling comparison explicit.

A fresh coordinator replay initially exposed a wrapper bug: `leanexport` could not resolve the negative-control module from the nested control directory. `control.sh` now prepends that directory to `LEAN_PATH`. The corrected fresh run compiled 43 dependencies and all four new modules (47 top-level oleans), passed all negative controls and checked all 16 public theorems with both kernel tools. Its `control.log`, `rh.log`, `ssz.log`, `cal.log` and `def.log` were byte-identical to the then-recorded logs. This was a successful fresh coordinator reproduction, not a full archive replay or external review.

A follow-up subagent then developed the one-way conditional refinement `midHighBudget_of_mid_and_high` with the new open definitions `MidBandBudget` and `HighBandBudget`. Its isolated binary differed from the project pin and was not accepted as verification. In the project's pinned environment, the latest fresh replay again compiled 43 dependencies and four modules (47 top-level oleans), passed every negative control and checked all 17 public theorems with Lean, leanchecker and both Nanoda binaries. `rh.log` and `second.log` were regenerated; `control.log`, `ssz.log`, `cal.log` and `def.log` remain byte-identical. The refinement proves neither sub-budget, does not prove `MidHighBudget` unconditionally and leaves RH open.
