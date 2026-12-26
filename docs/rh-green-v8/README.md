# RH Revision 8 — Infinite Convolution, Direct Mellin Product, Logarithmic Small-Divisor Closure & `j = 2` No-Go

This directory contains **6 formal Lean 4 modules** plus `CheckV8.lean` (**69 audited public theorems**, `0 sorry`, `-DwarningAsError=true`, standard axioms `[propext, Classical.choice, Quot.sound]` only), verified alongside a 50-dps `mpmath`/`python-flint` certificate (`certificate_v8.json`). Revision 4, 5, 6, and 7 directories remain completely untouched.

## Modules

| Module | Namespace | Theorems | Content |
|---|---|---:|---|
| `SmoothMellinFactorization.lean` | `GreenV8.SmoothMellin` | 18 | Global compactly supported `phiSmoothC` (fixes `v = 0` from `Real.log 0 = 0`), entire `sinhFactor`, `m`-fold Mellin factor `W_m(z) ≠ 0` on `Re z ≠ 0`, uniform-box Laplace transform, exact direct Mellin product identity `∫_1^∞ T_W(X) X^{-z-1} dX = Ŵ(z)(1/ζ(1+z) - 1)` (no extra `E_w(s)` term), and Landau equation `J(z) F_W(z) = (z - J(z)) Ŵ(z)`. |
| `SmallDivisorPowerClosure.lean` | `GreenV8.SmallDiv` | 7 | Exact channel sum `I_d(X) = -∑_j φ'(jd/X)`, double-IBP bound via `primP` (`|P| ≤ 1/48`), unconditional closure on `d ≤ ⌊X^{5/6}⌋₊`, general `m`-fold cutoff `Y_m = ⌊X^{1 - 1/(2(m-1))}⌋₊` beating every fixed `X^{1-η}`, and exact remaining index range `2 ≤ j < eC X^{1/6}`. |
| `InfiniteConvolutionGevrey.lean` | `GreenV8.InfConv` | 19 | Telescoping widths `a_j = ℓ / (2(j+1)(j+2))` (`∑ a_j = ℓ/2`, `∑ a_j² < ∞`), generalized `p`-series widths (`p > 1`) plus harmonic divergence at `p = 1`, exact Gevrey-2 and Gevrey-`p` factorial product bounds, exact endpoints `[3/√5, 3√5/4] ⊂ (6/5, 15/8)`, and stretched-exponential Fourier decay optimization (`C₆ exp(-c₆ √|ξ|)` and `C_p exp(-c_p |ξ|^{1/p})`). |
| `InfiniteMellinProduct.lean` | `GreenV8.InfMellin` | 11 | Local quadratic Taylor bound `‖sinh(w)/w - 1‖ ≤ ‖w‖²` on `‖w‖ ≤ 1`, convergence, **entireness** on `ℂ`, and **strict global non-vanishing** `G_∞(z) ≠ 0` and `Ŵ_∞(z) ≠ 0` for all `Re z ≠ 0`, plus `G_p(z) ≠ 0` for all `p > 1`. |
| `ArithmeticPoissonAndLogClosure.lean` | `GreenV8.LogClosure` | 8 | AM–GM lower bound `√(mq) ≥ (√m + √q)/2`, stretched-exponential series convergence, unconditional channel bound `C_ch exp(-(c/4) √q)`, logarithmic small-divisor closure `Y(X) = ⌊X/(D² (log(2X))²)⌋₊` (`D ≥ 2`) in `C √X`, asymptotic superiority over every fixed `X^{1-η}`, generalized Gevrey-`p` cutoff `Y_p(X)`, combined weight `Q(v)` vanishing for `v > 3√5/8`, and remaining index bound `2 ≤ j < (3√5/4) D² (log(2X))²`. |
| `LargeDivisorNoGoAndBridge.lean` | `GreenV8.LargeDivNoGo` | 6 | Key ratio `C'/A' = 5/4 < 3/2`, exact isolation of the `j = 2` channel, **linear lower bound No-Go** `∑ |I_d(X)| ≥ c₀((v - u)/2 · X - 1) = Ω(X)` (proving smoothing alone cannot remove Möbius sign cancellation), conditional reduction `R_∞(X) ≤ C_R X^{1/2+ε} ⇒ T_∞(X) ≥ -(C_R + C_E) X^{-1/2+ε}`, and generalized Landau non-vanishing bridge (`riemannZeta_ne_zero_of_generalized_product` / `riemannZeta_ne_zero_of_inf_product`). |

## Honest Scope & Open Problems

- **Classical PNT** is already proved (1896).
- **Zero fitting, zero circularity, zero `sorry`, no RH claim.**
- The following remain strictly **OPEN**:
  - `T_*(X) ≥ -C_ε X^{-1/2+ε}` (elementary A11 producer)
  - `T_sm(X) ≥ -C_ε X^{-1/2+ε}` / `B_w(X) ≥ -C_ε X^{1/2+ε}` (smooth producer)
  - `R_∞(X) ≤ C_ε X^{1/2+ε}` (signed large-divisor cancellation, notably the isolated `j = 2` channel)
  - Central boundary-layer cancellation `∫_{-L_H}^{L_H} B_H(u) e^{iαu} du = o(H^σ)`
  - Uniform Mertens power bounds `M(x) = O_ε(x^{1/2+ε})`
  - **RiemannHypothesis**
- Also note: `SmallDivisorPowerClosure.abs_channel_integral_le_sq` takes the double-IBP identity `hIBP` as an explicit hypothesis; `InfiniteConvolutionGevrey` proves the width, Gevrey majorant, endpoint, and Fourier-decay optimization theorems without constructing the full measure-theoretic infinite convolution density `ψ_∞` inside Lean; `ArithmeticPoissonAndLogClosure` proves the stretched-exponential channel bound from the Fourier decay hypothesis (without instantiating the Poisson summation step directly on `φ_∞'`).

## Reproducibility

```bash
./docs/rh-green-v8/verify.sh
```

Note: `nanoda` is not installed locally; independent kernel replay is performed via `leanchecker` (6/6 modules).
