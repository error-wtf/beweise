# RH Revision 9 — Exact Hankel Main Term & Multiplicative Countermodel

This directory contains **3 formal Lean 4 modules** plus `CheckV9.lean` (**78 audited public theorems**, `31 + 28 + 19`, including `muSq_apply`; `271` constants including private theorems and definitions; `0 sorry`, `-DwarningAsError=true`, standard axioms `[propext, Classical.choice, Quot.sound]` only), verified alongside a gated 50-dps `mpmath` + `float64` certificate (`certificate_v9.json`, `schemaVersion: 2`). Revision 8 (`fe6e485`, 9 modules, 182 public theorems), V6–V7 (`144 + 85`), audited Rev 9 (`e4efeb3`), and `main` (`92aa70f`) remain completely untouched. The verified sum across V6–V9 is **489 public theorems** (`144 + 85 + 182 + 78`); no unverified total including V5 is claimed here.

> **Branch & Review Status:** The audited Rev 9 commit `e4efeb3` stays pinned on `research/rh-green-v9-hankel-countermodel`. This branch (`research/rh-green-v9-cert-fix`) repairs ONLY the numerical certificate gate defects documented in the independent Rev 9 audit addendum (`muSq_apply` added to `CheckV9.lean`, hard pass/fail gates in `verify_v9.py`, non-tautological Mellin/Hankel check, direct quadrature covering `[0.002, b_*]`, `V_P` asymptotics up to `X = 1e7`, pre-write hash check in `verify.sh`, verified against Mutants M1/M2/M3). Model second opinion remains `NOT_REVIEWED`. **Do not merge to `main` prior to independent re-verification.** No claim is made that this resolves `RiemannHypothesis`.

## Summary of Formalized Results

1. **Exact Mellin moments & removable singularity at `s = 1` (`HankelMoments.lean`):**
   - For the periodized derivative `SOf f v := ∑' k : ℕ, if k = 0 then 0 else f (k * v)` supported on `[aStarInf, bStarInf]` with `eB = 3/2`, `ell = log (5/4)`, `aStarInf = eB * exp(-ell/2)`, `bStarInf = eB * exp(ell/2)`:
     - `mellin_SOf_eq_pos`: `∫ v in Ioi 0, v^z * SOf f v = -z * ζ(1 + z) * eB^z * G(z)` for `z > 0` (using real-line Dirichlet series `realZeta_eq_riemannZeta_re` and `tendsto_real_zeta_sub_inv`).
     - `moment0_SOf_eq_neg_one`: `∫ v in 0..bStarInf, SOf f v = -1`.
     - `moment1_SOf_eq_neg_gamma_sub_log_B`: `∫ v in 0..bStarInf, SOf f v * log v = -γ - log eB`.
   - Instantiated unconditionally for **both** the finite cubic B-spline window (`moment0_SBspline_eq_neg_one`, `moment1_SBspline_eq_neg_gamma_sub_log_B`) and the realized `C_c^∞` window `ψ_∞` (`moment0_SInf_eq_neg_one`, `moment1_SInf_eq_neg_gamma_sub_log_B`).

2. **Exact continuous Hankel limit (`HankelMoments.lean`, `HankelCountermodel.lean`):**
   - `hankelLimit := γ - ell / 2` with `hankelLimit_pos : 0 < hankelLimit` (`≈ 0.4656438892444279827233645`).
   - `hankel_double_integral_eq`, `hankel_double_integral_SBspline`, and `hankel_double_integral_SInf`:
     `∫ x in 0..√bStarInf, ∫ y in 0..√bStarInf, S(x * y) = γ - (1/2) log (5/4) > 0`.

3. **Multiplicative countermodel `λ_P` (`MultiplicativeCountermodel.lean`):**
   - `lambdaP P n := μ(n)² (-1)^{#{p ∈ P : p ∣ n}}` for any finite set of primes `P`.
   - Proves multiplicativity (`lambdaP_isMultiplicative`), exact squarefreeness vanishing (`lambdaP_eq_zero_of_not_squarefree`), values in `{-1, 0, 1}` (`lambdaP_mem_neg_one_zero_one`), agreement with `μ` on primes in `P` (`lambdaP_prime_mem`) and on squarefree numbers with prime factors inside `P` (`lambdaP_eq_moebius_of_primeFactors_subset`), and `λ_P(p) = 1` outside `P` (`lambdaP_prime_not_mem`).
   - Exact Dirichlet convolution `λ_P = μ² * h_P` (`lambdaP_eq_muSq_mul_hP`) with `h_P(p^k) = 2(-1)^k` for `p ∈ P`, `k ≥ 1` and `0` outside `P`.
   - Elementary squarefree count `sqfree_sum_bound` (via `muSq_eq_sum_moebius_sq_dvd`, `moebius_div_sq_tsum`, and `tail_inv_sq_le`) and convolution bound `lambdaP_sum_bound`:
     `|∑_{1 ≤ n ≤ x} λ_P(n) - c_P x| ≤ 3 B_P √x`,
     with `c_P = (6/π²) ∏_{p ∈ P} (p-1)/(p+1)` and `B_P = ∏_{p ∈ P} (1 + 2/(√p - 1))`.

4. **`C²(ℝ)` regularity of `S_∞`, double partial summation & quantitative Hankel theorem (`HankelCountermodel.lean`):**
   - Constructs `phiInf(v) := phiOf psiInf v` and `fInf := deriv phiInf`, proving `phiInf_contDiff_top`, `fInf_contDiff_top`, `fInf_integral_zero`, `fourier_decay_of_Ck_compact`, and Poisson vanishing `periodized_decay_of_smooth_zero_int`.
   - `SInf_C2_regularity`: applies Poisson summation to `v^r f_∞^{(r)}(v)` (`r = 0, 1, 2`, each having zero integral) to prove `S_∞ ∈ C²(ℝ)` including at the origin `v = 0` with uniform bounds on `|S_∞|`, `|S_∞'|`, `|S_∞''|`.
   - Note: for the finite cubic B-spline, `S_B''` has finite knot jumps, so double partial summation is instantiated specifically for the realized `C^∞` window `S_∞`.
   - `abel_sum_eq_integral`, private helper `hankel_main_truncation`, and `general_hankel_double_summation`:
     `|V_λ(X) - c² · hankelLimit · X| ≤ C_S (c² √X + |c| √X · D + D²)` for `X ≥ 1`.
   - `hankel_VP_asymptotic`:
     `|V_P(X) - c_P² (γ - ell/2) X| ≤ K_S (c_P B_P X^{3/4} + B_P² X^{1/2} + c_P² X^{1/2})`.

5. **Dynamic countermodel `P(X) = {p prime : p ≤ ⌊log log X⌋₊}` (`MultiplicativeCountermodel.lean`, `HankelCountermodel.lean`):**
   - `lambdaP_dyn_eq_moebius_of_ge`: pointwise convergence `λ_{P(X)}(n) = μ(n)` for all `X ≥ exp(exp(n))`.
   - `cP_dyn_lower` and `BP_dyn_upper`: `c_{P(X)} ≥ (6/π²) (log X)^{-log 3}` and `B_{P(X)} ≤ (log X)^{log 6}` for `X ≥ e`.
   - `hankel_VP_dyn_lower_bound`: `V_{P(X)}(X) ≥ c₀ X / (log X)^{2 log 3}` for all sufficiently large `X`.
   - `hankel_VP_dyn_not_sqrt_plus_eps`: for every `0 < ε < 1/2` and `C : ℝ`, there exists `X ≥ 1` with `V_{P(X)}(X) > C X^{1/2 + ε}`.
   - **Not a counterexample to RH:** `λ_P` and `λ_{P(X)}` intentionally violate the global Möbius identity `μ * 1 = δ_1`.

6. **Exact Vaughan identity & pure fluctuation reduction (`HankelMoments.lean`, `HankelCountermodel.lean`):**
   - `vaughan_mu_eq_neg_Bf`: proves `V_μ(X) = -B_f(X)` unconditionally using `μ * 1 = δ_1`.
   - `hankel_Vmu_le_mertens_sq`: proves `|V_μ(X)| ≤ C_S (sup_{u ≤ H} |M(u)|)²` unconditionally without assuming any Mertens power bound.

## Modules

| Module | Namespace | Public Theorems | Content |
|---|---|---:|---|
| `MultiplicativeCountermodel.lean` | `GreenV9.MultCounter` | 30 | `muSq`, `lambdaP`, `hP`, `λ_P = μ² * h_P`, elementary squarefree bound, `c_P`/`B_P` bounds, `P_dyn`, pointwise convergence to `μ`, logarithmic density bounds. |
| `HankelMoments.lean` | `GreenV9.HankelMoments` | 28 | Support/positivity (`hankelLimit_pos`), real ζ pole (`tendsto_real_zeta_sub_inv`), `mellin_SOf_eq_pos`, exact moments `0` and `1`, continuous Hankel limit, `vaughan_mu_eq_neg_Bf`, cubic B-spline instantiation. |
| `HankelCountermodel.lean` | `GreenV9.HankelCounter` | 19 | `phiInf`/`fInf ∈ C_c^∞`, `C^k_c` Fourier decay, Poisson vanishing at `0`, `SInf_C2_regularity`, `S_∞` moments & Hankel limit, 1D/2D Abel summation, `hankel_VP_asymptotic`, dynamic lower bound & No-Go, `hankel_Vmu_le_mertens_sq`. |

(Plus `@[simp] theorem muSq_apply` in `MultiplicativeCountermodel.lean` and private helper `hankel_main_truncation` in `HankelCountermodel.lean`, not counted in the 77 audited public theorems in `CheckV9.lean`.)

## Strictly OPEN Mathematical Problems (Item 6)

- **`V_μ(X) ≤ C_ε X^{1/2+ε}`** (directed quantitative cancellation of the Möbius Hankel form)
- **Directed fluctuation correlation cancellation** (without assuming a Mertens power bound or statistical independence)
- **`BwC(X) / X ≥ -C_ε X^{-1/2+ε}`** (one-sided cubic B-spline producer)
- **Uniform Mertens power bounds** `M(x) = O_ε(x^{1/2+ε})`
- **`RiemannHypothesis`**

## Reproducibility

```bash
./docs/rh-green-v9/verify.sh
```

Note on verification layers: `leanchecker` replays compiled `.olean` files, but by itself does **not** reject `sorry` or extra `axiom` declarations. Exclusion of `sorry`, `admit`, `native_decide`, and non-standard axioms is enforced jointly by `-DwarningAsError=true`, `#print axioms` in `CheckV9.lean` → `lean.txt`, and the static grep check in `verify.sh`. `nanoda` is not installed locally.
