# SSZ V16 – Geometry through Correlation
Research addendum, Core 0.5 proposal, 2026-12-09. Carmen N. Wrede's original hypotheses are not modified; no author approval is assumed.

- V15 predecessor archive preserved byte-for-byte in `predecessor/`.
- `reference/check_v16.py`: deterministic symbolic, high-precision and independent angular quadrature checks. Python dependencies: numpy, sympy, mpmath. Run `python reference/check_v16.py`.
- `formal/Correlation.lean`: 13 algebraic proof drafts, no admitted placeholders. Not kernel verified. The analytic integration, inverse theorem, dimension and measure uniqueness proofs remain in the manuscript, not formalized here.
- Lean 4.19.0 / Mathlib 4.19.0: `cd formal; lake update; lake exe cache get; lake build; lake env lean Audit.lean`. Lake unavailable in creation environment; Nanoda not run.
- No physical detection, no novelty or empirical claim. Three-dimensional sphere is an explicit reference assumption.
