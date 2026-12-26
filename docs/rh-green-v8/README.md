# RH Revision 8 — Post-Audit Fixes: Exact Stieltjes IBP, Smooth Landau Continuation & Realized `ψ_∞ ∈ C_c^∞`

This directory contains **9 formal Lean 4 modules** plus `CheckV8.lean` (**182 audited public theorems**, `0 sorry`, `-DwarningAsError=true`, standard axioms `[propext, Classical.choice, Quot.sound]` only), verified alongside 50-dps `mpmath`/`python-flint` certificates (`certificate_v8.json`, `certificate_v8_audit_fixes.json`). Revisions 4, 5, 6, and 7 (`059aa19`, 85 independently reproduced theorems) remain completely untouched.

> **Branch & Review Status:** These audit fixes live on branch `research/rh-green-v8-audit-fixes` (branched from `main` = `92aa70f`). **Do not merge to `main` prior to independent re-verification.** No claim is made that this resolves `RiemannHypothesis`.

## Audit Defects Resolved (vs `RH_GREEN_V7_V8_ADJUDICATION`, Dec 26, 2026)

- **Priorität 1 — Exact arithmetic bridge:** `GreenV8.BSplineIBP.BwC_eq_sum_moebius_deriv_phi` and `BwC_div_X_eq_prodTW` unconditionally prove `B_w(X) = ∑_{d ≤ ⌊X⌋} μ(d) I_d(X) = ∑' n, μ(n) φ'(n/X)` and `B_w(X)/X = prodTW Wsm X` for `X ≥ 1`.
- **Defect V8-1 / Priorität 2 — `hIBP` removed & Stieltjes/Poisson bounds proved:**
  - `SmallDivisorPowerClosure.abs_channel_integral_le_sq_of_C2` replaces the defective `hIBP` hypothesis and proves double integration by parts unconditionally for `C²` windows.
  - `SmoothBSplineExactIBP.channel_integral_eq_stieltjes_bspline` proves the exact piecewise-classical (Stieltjes) identity with all 5 knot jumps `Δw'(v_j) = (-1)^j C(4, j) / ((2δ)^4 v_j^3)` at `v_j = eB exp(-4δ + 2jδ)`.
  - `abs_channel_integral_bspline_le_sq` and `small_divisor_bspline_closure_5_6` establish the analytic constant `analyticCw = (δ^{-4} + 6δ^{-3} + 11δ^{-2} + 6δ^{-1}) / (48 a_*^3) ≈ 16760.88` and unconditional closure on `d ≤ ⌊X^{5/6}⌋₊`.
  - `bspline_fourier_cubic_decay` and `abs_channel_integral_poisson_le` prove the alternative Poisson bound `(ζ(3)/(4π³)) · TV(w') · (d/X)²` (constant `≈ 7797.47`).
  - Regression test `X = 101.3, d = 100` (`verify_audit_fixes.py`): exact `I_d = 0`, naive jump-free formula `≈ 1.52029` (fails), repaired Stieltjes formula error `1.5e-48`, and all 5 single-jump mutants fail (`[225.21, 363.89, 145.12, 427.97, 148.80]`).
- **Defect V8-2 / Priorität 3 — Genuine Landau continuation:**
  - `LargeDivisorNoGoAndBridge.lean` marks `riemannZeta_ne_zero_of_generalized_product` / `riemannZeta_ne_zero_of_inf_product` explicitly as conditional helpers only (not the Landau continuation).
  - `SmoothLandauClosure.lean` generalizes `RH.A11.Closure.product_identity_of_elem_producer` to prove `product_identity_of_smooth_producer`, `riemannHypothesis_of_smooth_producer`, and `riemannHypothesis_of_bspline_producer` **without** any assumed extended-strip `hprod` or `hW_ne`.
- **Priorität 4 — Realized `ψ_∞ ∈ C_c^∞(ℝ)` (parallel):**
  - `InfiniteConvolutionRealized.lean` constructs `psiInf` as the uniform Cauchy limit of finite box convolutions `psiSuffix 0 m` and proves `ContDiff ℝ (⊤ : ℕ∞) psiInf` (`C^∞`, not real-analytic `ω`), `psiInf_nonneg`, `psiInf_even`, `psiInf_support` (`[-ℓ/2, ℓ/2]`), `psiInf_integral_eq_one`, `psiInf_gevrey2_bound` (`|iteratedDeriv r psiInf x| ≤ (2/ℓ)(16/ℓ)^r (r!)^2`), and exact Laplace transform `laplace_psiInf_eq_GInf`.
- **Priorität 6 — Concrete Mellin & `E_w(s)` identities:**
  - `laplace_bspline3_eq`, `mellin_Wsm_eq_mellinFactorM4`, `mellin_BwC_product_identity`, and `Ew_eq_W_div_s`.

## Modules

| Module | Namespace | Theorems | Content |
|---|---|---:|---|
| `SmoothMellinFactorization.lean` | `GreenV8.SmoothMellin` | 18 | Global compactly supported `phiSmoothC`, entire `sinhFactor`, `W_m(z) ≠ 0` on `Re z ≠ 0`, uniform-box Laplace, direct Mellin product identity on `Re z > 0`. |
| `SmallDivisorPowerClosure.lean` | `GreenV8.SmallDiv` | 7 | Channel sum `I_d(X) = -∑_j φ'(jd/X)`, unconditional `C²` double-IBP (`abs_channel_integral_le_sq_of_C2`, no `hIBP`), `Y = ⌊X^{5/6}⌋₊` and general `m`-fold cutoff closure. |
| `InfiniteConvolutionGevrey.lean` | `GreenV8.InfConv` | 19 | Telescoping widths `a_j = ℓ / (2(j+1)(j+2))`, `p`-series generalization, harmonic divergence at `p = 1`, Gevrey majorants, support endpoints, Fourier-decay optimization. |
| `InfiniteMellinProduct.lean` | `GreenV8.InfMellin` | 11 | Local quadratic bound, convergence, entireness, and strict non-vanishing `G_∞(z) ≠ 0`, `Ŵ_∞(z) ≠ 0` on `Re z ≠ 0`, plus `G_p(z) ≠ 0` (`p > 1`). |
| `ArithmeticPoissonAndLogClosure.lean` | `GreenV8.LogClosure` | 8 | AM–GM lower bound, stretched-exponential summability, conditional-on-Fourier-decay channel bound, logarithmic cutoff `Y(X) = ⌊X/(D² (log(2X))²)⌋₊` (`D ≥ 2`), `j` range. |
| `LargeDivisorNoGoAndBridge.lean` | `GreenV8.LargeDivNoGo` | 6 | Ratio `C'/A' = 5/4 < 3/2`, `j = 2` isolation, linear lower bound No-Go `Ω(X)`, conditional reduction, and explicitly labeled conditional helper lemmas. |
| `SmoothBSplineExactIBP.lean` | `GreenV8.BSplineIBP` | 51 | Exact `B_w = ∑ μ(n) φ'(n/X)` bridge, `B_w/X = prodTW Wsm X`, piecewise-classical Stieltjes identity with all 5 jumps, exact `‖b3'‖₁ = 4/3` and `‖b3''‖₁ = 8/3`, analytic `C_w` and `Y = ⌊X^{5/6}⌋₊` closure, cubic Fourier decay & Poisson bound, concrete Mellin `mellin_Wsm_eq_mellinFactorM4`, `mellin_BwC_product_identity`, and `Ew_eq_W_div_s`. |
| `SmoothLandauClosure.lean` | `GreenV8.SmoothLandau` | 10 | Entireness of `mellinWOf`, uniform bound on `prodTW`, Laplace–Mellin identity, **genuine Landau continuation** (`product_identity_of_smooth_producer`), `riemannHypothesis_of_smooth_producer`, and concrete `riemannHypothesis_of_bspline_producer`. |
| `InfiniteConvolutionRealized.lean` | `GreenV8.InfConvReal` | 52 | Actual construction of `psiInf` via uniform Cauchy limit of `psiSuffix 0 m`, `ContDiff ℝ (⊤ : ℕ∞) psiInf`, nonnegativity, evenness, support `[-ℓ/2, ℓ/2]`, integral `1`, Gevrey-2 derivative bounds, exact Laplace transform `= GInf z`. |

## Deferred Follow-Ups (NOT Yet Formalized in Lean)

- `φ_∞(v) := if 0 < v then psiInf (log (v / eB)) else 0` and its Gevrey-2 preservation under `log (v / eB)`.
- Stretched-exponential Fourier decay derived directly for `φ_∞'` (rather than the optimization lemma in `InfiniteConvolutionGevrey`).
- Direct Poisson-summation instantiation for `φ_∞'` closing the logarithmic small-divisor cutoff unconditionally for `ψ_∞`.
- `riemannHypothesis_of_inf_conv_producer` (instantiating `riemannHypothesis_of_smooth_producer` for `W_∞`).

## Strictly OPEN Mathematical Problems

- `BwC(X) / X ≥ -C_ε X^{-1/2+ε}` (one-sided cubic B-spline producer — sole remaining hypothesis of `riemannHypothesis_of_bspline_producer`)
- `T_*(X) ≥ -C_ε X^{-1/2+ε}` (elementary A11 producer)
- `R_∞(X) ≤ C_ε X^{1/2+ε}` (signed large-divisor cancellation, notably the isolated `j = 2` channel)
- Central boundary-layer cancellation `∫_{-L_H}^{L_H} B_H(u) e^{iαu} du = o(H^σ)`
- Uniform Mertens power bounds `M(x) = O_ε(x^{1/2+ε})`
- **`RiemannHypothesis`**

## Reproducibility

```bash
./docs/rh-green-v8/verify.sh
```

Note on verification layers: `leanchecker` replays compiled `.olean` files, but by itself does **not** reject `sorry` or extra `axiom` declarations. Soundness against `sorry`, `admit`, `native_decide`, and non-standard axioms is enforced jointly by `-DwarningAsError=true`, `#print axioms` in `CheckV8.lean` → `lean.txt`, and the static grep check in `verify.sh`. `nanoda` is not installed locally.
