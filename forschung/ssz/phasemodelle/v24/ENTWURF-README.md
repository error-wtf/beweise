# SSZ V24 / Core 0.13
Research draft; no author approval. V23 PDF and archive preserved byte-for-byte in predecessor/. This is a classical comparison model, not an SSZ prediction.

Reproduce: `python reference/check_v24.py` (numpy, sympy), then `python reference/plot.py` (matplotlib). CPU radial finite differences, velocity Verlet, dimensionless units. Initial profile is copied from V23, not independently recomputed. CSVs are sampled at t intervals 0.2. Energy proxy within r=20 is based on transformed variable u=r Psi; it is not exact physical subvolume energy. The torque balance is a discrete scheme identity, not independent continuum certification. No general perturbation, long-time, or quantum stability proof.

Lean drafts: from formal/, `lake update`, `lake exe cache get`, `lake build`, then `#print axioms` for all declarations in a separate audit. Lake unavailable; no kernel or Nanoda run. Six algebraic theorem drafts, no PDE formalization.
