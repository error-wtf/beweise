# Binding Agent Instructions

Before any research, review, formalization, verification, or publication action,
[`docs/SCIENTIFIC_INTEGRITY.md`](docs/SCIENTIFIC_INTEGRITY.md),
[`docs/METHODIK.md`](docs/METHODIK.md), and [`docs/REPRODUZIEREN.md`](docs/REPRODUZIEREN.md)
must be read and applied. For semantic coverage audits,
[`forschung/abdeckung/AUDIT_LEITFADEN.md`](forschung/abdeckung/AUDIT_LEITFADEN.md)
additionally applies.

- "Fitness" means mathematical and methodological soundness, never parameter fitting.
- The eight principles Zero Fitting, Anti-Circularity, Independent Derivation, Fixed-Input
  Validation, Predictive Validation, No Post-hoc Adjustment, Independent Verification, and
  Falsification First must be checked individually for every new or modified claim.
- Freeze source revision, hashes, toolchain, package revisions, parameters, data selection, and
  acceptance criteria prior to validation. Make changes only as a new revision.
- Never use a claim to be proven directly or indirectly as a premise. Clearly distinguish
  conditional consumers, model identities, numerical investigations, and physical postulates.
- Document discrepancies, counterexamples, negative controls, and failed compiles rather than
  eliminating them via post-hoc adjustments.
- Demonstrate reproduction from versioned inputs in a fresh process. Do not equate coordinator,
  subagent, and external third-party verification.
- Reviews include an eight-line integrity check with status, severity, evidence level,
  location, and action. Open P0/P1 findings block `verified`.
- Pure mathematics may classify Predictive Validation as justifiably not applicable; no
  empirical prediction or physical clock selection follows from this.
- Do not read or output credentials, do not publish private local paths, and do not launch
  uncontrolled billable loops.
- Open mathematical problems and original target types remain unchanged and open until an
  actual valid proof exists. Historical and refuted versions remain clearly marked.
