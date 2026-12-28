# Priority, Originality & Open Obligations (as of December 28, 2026)

This overview cleanly separates:
1. **own proven/formalized building blocks**,
2. **external reference theorems**,
3. **the valid hybrid proof**, and
4. **strictly open research questions**.

## 1. Own Documented Research Contributions (Mathlib-only Lean 4)

Documented sum of public theorems on the standalone branches **V6–V9 + B1–B10** (excluding uninventoried V5, parked V10, and hybrid `55e7c15`):

`489 (V6–V9) + 89 (B1) + 30 (B2) + 26 (B3) + 20 (B4) + 37 (B5) + 38 (B6) + 16 (B7) + 15 (B8) + 17 (B9) + 15 (B10) = 792`

Additionally added on `main`: **B11** (`17` theorems, `c0cec40`), **B12** (`22` theorems, `e224539`), and **B13** (`19` theorems, `6c9ab1d`) — together **`58` additional Lean theorems** (`792 + 58 = 850` cumulative V6–V9 + B1–B13, still excluding V5, parked V10, and hybrid `55e7c15`).

In addition, there are the own modules documented on the archive branch `main` (`92aa70f`) under `forschung/riemann/ptatg/` (`PrimeTorusTensor.lean`, `MoebiusProducerReduction.lean`), `forschung/riemann/prim-inversion/` (`SignedNearFrequencyProducer.lean`, `DirectedCorrelationAndTorus.lean`, `RH_A11`), and the earlier suite contributions (`quellen/riemann-suite/`).

### Core Ideas of the Direct PTATG Line
- **Prime torus & convergence boundary:** `T_P^±(s) = ⊗_{p∈P} (1, ±p^{-s})`, `‖T_P^±(s)‖² = ∏_{p∈P} (1 + p^{-2σ})`, phase blindness `∂_t ‖T_P^±‖² = 0`.
- **Directed vs. undirected correlation:** `M_H(t)^2` (sum frequencies) ≠ `|M_H(t)|^2` (difference frequencies); explicit counterexample at `H = 2` (`3/4 - i` vs. `5/4`).
- **Exact Dirichlet / producer reduction:** `μ(n) = -∑_{abm=n, a,b≤H} μ(a)μ(b)` with no remainder term on `[X, RX]`.
- **Explicit 4-fold B-spline window (B9):** `W(v) = ϕ'(log v)`, `Ŵ(z) = -z ((e^{az}-1)/z)^4 ≠ 0` for `Re z ≠ 0`, `k̂(0) = -a^4`, direct real `η > 0 ⇒ ζ < 0` on `(0, 1)`.
- **Quantitative tensor energies & higher moments (B10):**
  - Exact Haar orthogonality & quadratic energy `∫ |F_X(z)|² dz = ∑ (μ(n)²/n²) W(n/X)²` (formalized).
  - Squarefree density identity `μ(n)² = ∑_{d² ∣ n} μ(d)` & explicit error bound `|Q(x) - x ∑_{d≤√x} μ(d)/d²| ≤ √x` (formalized).
  - Directed vanishing `∫ F_X(z)^j dz = 0` (`j ≥ 1`, `n ≥ 2`) & energy splitting `(Re z)² = (‖z‖² + Re(z²))/2` (formalized).
  - Higher moments `∫ |F_X(z)|^{2k} dz = ∑_m |A_k(m)|² ≤ D_max (∑ |c_n|²)^k` & Markov exponent `k = ⌈A/ε⌉₊, δ = kε ⇒ ≤ X^{-A}` (formalized).
  - Uniform scale-derivative bound `‖∂_X F_X(z)‖ ≤ card · M / X²` (formalized).
  - Explicit counterexample `z_p* = -p^{iτ}` (`μ(n) χ_{z*}(n) = μ(n)² n^{iτ}`, `Ŵ(i) ≠ 0`, rotation `Re(X_k^i c) = -r < 0`), refuting a *uniform* bound over the entire torus (formalized).

*(Analytic steps from B10 such as full partial summation `C_W X^{-1} + O_W(X^{-3/2})`, `d_k(m) ≪ m^δ`, Borel–Cantelli for a.e.-`z`, and `lim |F_X(z*)| = |Ŵ(i)|/ζ(2) > 0` are worked out mathematically but not yet formalized in Lean.)*

## 2. External Reference Theorems & Hybrid Proof

- **Valid formal hybrid proof:** `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` at commit `55e7c15` (`docs/rh-green-v11-b4/hybrid/HybridAdapter18480.lean`). It combines `grh-compact@72fead1` (`eventually_primeError_le_rpow`, `entireL_ne_zero_of_primeError_le`, **not** `New.grh` and **not** A11) with the functional equation of `ζ` (`Lean v4.35.0`, `9,839` build tasks, `207,729` transitive constants, `BAD=0`; `grh-compact` `leanchecker`: `NOT RUN`).
- This hybrid proof is **mathematically valid**, but **not independent** of Alpöge's/Sernau's proof construction.

## 3. Strictly Open Obligations

| Route | Open Main Obligation | Status |
| --- | --- | --- |
| **Direct PTATG route** | Pointwise one-sided bound at the arithmetic origin `z = 1`: `(PT)` (`T_W(X) ≥ -C_ε X^{-1/2+ε}` or `Re ∫_ℝ k̂(t) e^{-it log X} M_{⌊√(RX)⌋}(t)^2 dt ≤ 2π C_ε X^{-1/2+ε}`) | **Strictly open** |
| **Direct PTATG route (analytic bridge)** | Full Lean formalization of `k̂(t) = O((1+t^2)^{-1})`, Fourier inversion `(8.1)`/`(8.3)`, `η(s) = (1-2^{1-s})ζ(s)` on `(0,1)`, Landau's theorem & `ptatg_implies_RH : (PT) → RiemannHypothesis` | **Open** |
| **Standalone CM-theta route** | Concrete CM realization (`CMLattice.exists_formal_parameter` / `exists_log_theta` in `𝒪[[φ]]`), `thetaProducts_normal_form`, `Data.depth_indicator_jet`, `exists_test_form_inner_kernelForm`, `exists_isFitFamily`, `heightLe_liftVolume_ratio`, `exists_entireL_quadTwist_ne_zero` | **Strictly open** |
| **Priority/provenance question `openai/math`** | Reported prior history (`2025-02-13`–`2026-10-04`, `51` and `69` days before the two `openai/math` history entries) documented in Excerpts 4–6; raw `conversations.json` prior to `2026-11-24` and sentence-by-sentence comparison remain missing — *transmission path not yet proven* | **Open** |
