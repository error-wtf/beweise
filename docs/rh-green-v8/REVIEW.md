# RH Revision 8 — Internal Technical Review

## Scope Verified
- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc4` with `-DwarningAsError=true`.
- **Modules:** 6 Lean 4 files + `CheckV8.lean` (69 audited public theorems, 0 `sorry`, 0 `axiom`, 0 `admit`).
- **Axioms:** checked via `#print axioms` in `CheckV8.lean` → `lean.txt` (standard axioms `[propext, Classical.choice, Quot.sound]` only).
- **Independent replay:** `leanchecker` executed on all 6 compiled `.olean` modules. (`nanoda` is not installed locally.)
- **Numerical certificate:** `check_v8.py` at 50 decimal digits (`mpmath` + `python-flint` Arb/ACB) → `certificate_v8.json`.

## Technical Notes & Subtle Points Fixed
1. **`phiSmooth` at `v = 0`:** In Lean, `Real.log 0 = 0`, giving `phiSmooth 0 > 0`. `phiSmoothC` fixes this cleanly with `if 0 < v then ... else 0` while remaining identical to `phiSmooth` on `(0, ∞)`.
2. **Logarithmic cutoff `D ≥ 2`:** At `X = 1, D = 1`, `D² (log 2)² ≈ 0.48 < 1`, so `Y(1) = 2 > X = 1`. `log_small_divisor_closure` explicitly requires `2 ≤ D`, guaranteeing `D² (log(2X))² ≥ 1` and `Y(X) ≤ X` for every `X ≥ 1`.
3. **`ℂ` `multipliable_nat_add_iff` `whnf` diamond:** `GInf_split` avoids `multipliable_nat_add_iff` by proving tail multipliability directly via `summable_nat_add_iff` and `Complex.multipliable_one_add_of_summable`, then matching partial products via `Finset.prod_range_add` and `tendsto_nhds_unique`.
4. **Explicit scope boundaries:**
   - `abs_channel_integral_le_sq` takes `hIBP` explicitly rather than formalizing Stieltjes integration of `w' dP`.
   - `GInf_differentiable` and `mellinWInf_ne_zero` are proved unconditionally on all of `ℂ` / `{Re z ≠ 0}`.
   - `large_divisor_abs_sum_linear_lower` rigorously confirms that smoothing alone cannot eliminate Möbius sign cancellation on the isolated `j = 2` channel (`C'/A' = 5/4 < 3/2`).
   - All large-divisor sign cancellation bounds and `RiemannHypothesis` remain strictly **OPEN**.
5. **Revisions 4–7 preserved untouched.**
