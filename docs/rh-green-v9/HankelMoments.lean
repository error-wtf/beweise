import Mathlib
import TruncatedMoebiusDivisorSeam
import SmoothTwoMomentProducer
import SmoothBSplineExactIBP

/-!
# HankelMoments — Revision 9: Exact Mellin Moments, Hankel Main Term & Symmetric Vaughan Identity

Formalizes Items 1 and 2 (and the exact symmetric Vaughan identity) of **Revision 9**:

1. **Exact constants & positivity:**
   - `aStarInf := eB * exp (-ell / 2)` (= `3 / √5`), `bStarInf := eB * exp (ell / 2)` (= `3√5 / 4`),
   - `hankelLimit := Real.eulerMascheroniConstant - ell / 2`,
   - `hankelLimit_pos : 0 < hankelLimit` (from `Real.one_half_lt_eulerMascheroniConstant` and `log (5/4) < 1/4`).
2. **Elementary real Laurent expansion of `ζ(1 + z)` at `z = 0⁺`:**
   - `tendsto_real_zeta_sub_inv`: `(∑_{n≥1} n^{-(1+z)}) - z⁻¹ → γ` as `z → 0⁺` (proved via dominated
     convergence on `a_n(z) = (n+1)^{-(1+z)} - ∫_{n+1}^{n+2} t^{-(1+z)} dt` and `Real.tendsto_harmonic_sub_log_add_one`).
   - `real_zeta_eq_riemannZeta_re`: exact match with `(riemannZeta (1 + z)).re` for `z > 0`.
3. **General Mellin moments & continuous Hankel limit (for any even, continuous, normalized `ψ` supported in `[-ℓ/2, ℓ/2]`):**
   - `mellin_SOf_eq_re_pos`: `∫_0^{b_*} S(v) v^z dv = -z ζ(1+z) B^z ∫_{-ℓ/2}^{ℓ/2} ψ(x) e^{zx} dx` (`z > 0`).
   - `moment0_SOf_eq_neg_one`: `∫_0^{b_*} S(v) dv = -1`.
   - `moment1_SOf_eq_neg_gamma_sub_log_B`: `∫_0^{b_*} S(v) log v dv = -γ - log B`.
   - `hankel_double_integral_eq`: `∫_0^{√b_*} ∫_0^{√b_*} S(xy) dx dy = γ - ell / 2`.
4. **Exact symmetric Vaughan identity (using `μ * 1 = δ₁`):**
   - `vaughan_mu_eq_neg_Bf`: for `f` supported in `(a_*, b_*)`, `X > b_* / a_*²`, `H = ⌊√(b_* X)⌋₊`,
     `∑_{a,d ≤ H} μ(a) μ(d) S(ad/X) = -∑' n, μ(n) f(n/X)`.
5. **Concrete cubic B-spline instantiation (`phiD1` from Revision 8):**
   - `moment0_SBspline_eq_neg_one`, `moment1_SBspline_eq_neg_gamma_sub_log_B`, `hankel_double_integral_SBspline`.

Zero `sorry`, standard axioms only.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Nat
open Finset MeasureTheory Set Real Filter

namespace GreenV9.HankelMoments

open GreenV7.A11Seam GreenV7.SmoothProducer GreenV8.SmoothMellin GreenV8.BSplineIBP

/-- Elementary integrability of `log` on `(0, b]` for any `b > 0` via `|log v| ≤ 2 v^(-1/2) + b`. -/
private theorem integrableOn_log_Ioc {b : ℝ} (hb : 0 < b) :
    IntegrableOn Real.log (Ioc (0 : ℝ) b) volume := by
  have hrp : IntegrableOn (fun v : ℝ => 2 * v ^ (-(1 / 2 : ℝ)) + b) (Ioc (0 : ℝ) b) volume := by
    have h1 : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / 2 : ℝ))) volume (0 : ℝ) b :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le] at h1
    exact (h1.const_mul 2).add (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  refine hrp.mono' Real.measurable_log.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  rw [Real.norm_eq_abs]
  have hrp_nn : 0 ≤ v ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hv.1.le _
  by_cases hv1 : v ≤ 1
  · rw [abs_of_nonpos (Real.log_nonpos hv.1.le hv1)]
    have hlog_eq : -Real.log v = 2 * Real.log (v ^ (-(1 / 2 : ℝ))) := by
      rw [Real.log_rpow hv.1]; ring
    have hle : Real.log (v ^ (-(1 / 2 : ℝ))) ≤ v ^ (-(1 / 2 : ℝ)) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv.1 _)
    linarith
  · push Not at hv1
    rw [abs_of_pos (Real.log_pos hv1)]
    have hle : Real.log v ≤ v - 1 := Real.log_le_sub_one_of_pos hv.1
    linarith [hv.2]

/-! ### 1. Support Endpoints & Positive Hankel Limit -/

noncomputable def aStarInf : ℝ := eB * Real.exp (-(ell / 2))
noncomputable def bStarInf : ℝ := eB * Real.exp (ell / 2)
noncomputable def hankelLimit : ℝ := Real.eulerMascheroniConstant - ell / 2

theorem aStarInf_eq_aStar : aStarInf = aStar := by
  unfold aStarInf aStar delta; congr 2; ring

theorem bStarInf_eq_knot4 : bStarInf = eB * Real.exp (4 * delta) := by
  unfold bStarInf delta; congr 2; ring

theorem aStarInf_pos : 0 < aStarInf := by unfold aStarInf eB; positivity
theorem bStarInf_pos : 0 < bStarInf := by unfold bStarInf eB; positivity

theorem aStarInf_lt_bStarInf : aStarInf < bStarInf := by
  unfold aStarInf bStarInf eB
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by norm_num)
  linarith [ell_pos]

theorem bStarInf_lt_two : bStarInf < 2 := by
  rw [bStarInf_eq_knot4]
  have h := support_strictly_inside_A11
  have hC : eC < 2 := by unfold eC; norm_num
  linarith [h.2.2]

theorem one_lt_aStarInf : 1 < aStarInf := by
  rw [aStarInf_eq_aStar]
  have h := support_strictly_inside_A11
  have hA : (1 : ℝ) < eA := by unfold eA; norm_num
  unfold aStar at h ⊢
  linarith [h.1]

/-- Exact positivity `γ - (1/2) log (5/4) > 0`. -/
theorem hankelLimit_pos : 0 < hankelLimit := by
  unfold hankelLimit ell
  have hγ : (1 / 2 : ℝ) < Real.eulerMascheroniConstant := Real.one_half_lt_eulerMascheroniConstant
  have hlog : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
    linarith
  linarith

/-! ### 2. Elementary Real Laurent Expansion of `ζ(1 + z)` at `z = 0⁺` -/

noncomputable def realZeta (s : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-s)

theorem realZeta_summable {z : ℝ} (hz : 0 < z) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(1 + z))) := by
  have hs : Summable (fun n : ℕ => ((n : ℝ) ^ (1 + z))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  refine hs.congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [Real.zero_rpow (by linarith : (1 + z : ℝ) ≠ 0)]
  · simp only [hn, ite_false]; rw [Real.rpow_neg (Nat.cast_nonneg n)]

theorem realZeta_eq_riemannZeta_re {z : ℝ} (hz : 0 < z) :
    realZeta (1 + z) = (riemannZeta (1 + (z : ℂ))).re := by
  have hre : 1 < (1 + (z : ℂ)).re := by simp; linarith
  rw [zeta_eq_tsum_one_div_nat_cpow hre, Complex.re_tsum (by
    have hs : Summable (fun n : ℕ => ‖(1 : ℂ) / (n : ℂ) ^ (1 + (z : ℂ))‖) := by
      refine (realZeta_summable hz).congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
      · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        simp only [hn, ite_false, one_div, norm_inv]
        have hre_eq : (1 + (z : ℂ)).re = 1 + z := by simp
        rw [Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre_eq, Real.rpow_neg hnp.le]
    exact hs.of_norm)]
  unfold realZeta
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [Complex.zero_cpow (by intro h; have := congrArg Complex.re h; simp at this; linarith)]
  · have hnp : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    simp only [hn, ite_false]
    have hpow : (n : ℂ) ^ (1 + (z : ℂ)) = (((n : ℝ) ^ (1 + z) : ℝ) : ℂ) := by
      rw [show (1 : ℂ) + (z : ℂ) = ((1 + z : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_natCast, Complex.ofReal_cpow hnp.le]
    rw [hpow, one_div, ← Complex.ofReal_inv, Complex.ofReal_re, Real.rpow_neg hnp.le]

/-- **Elementary Euler–Maclaurin limit at `s = 1⁺`:**
`realZeta (1 + z) - z⁻¹ → γ` as `z → 0⁺`. -/
theorem tendsto_real_zeta_sub_inv :
    Tendsto (fun z : ℝ => realZeta (1 + z) - z⁻¹) (nhdsWithin 0 (Ioi 0))
      (nhds Real.eulerMascheroniConstant) := by
  let a : ℕ → ℝ → ℝ := fun n z =>
    ((n + 1 : ℕ) : ℝ) ^ (-(1 + z)) - ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), t ^ (-(1 + z))
  -- Exact closed form for the integral on [n+1, n+2]
  have ha_eval : ∀ (n : ℕ) {z : ℝ}, 0 < z →
      a n z = ((n + 1 : ℕ) : ℝ) ^ (-(1 + z)) -
        (((n + 1 : ℕ) : ℝ) ^ (-z) - ((n + 2 : ℕ) : ℝ) ^ (-z)) / z := by
    intro n z hz
    dsimp [a]; congr 1
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2
      (f := fun t : ℝ => -(t ^ (-z)) / z)
      (f' := fun t : ℝ => t ^ (-(1 + z)))
      (fun t ht => ((Real.continuousAt_rpow_const t (-z) (Or.inl (by linarith [ht.1]))).neg.div_const z).continuousWithinAt)
      (fun t ht => by
        have htp : 0 < t := lt_trans h1 ht.1
        have hd := (Real.hasDerivAt_rpow_const (Or.inl htp.ne') (p := -z)).neg.div_const z
        exact hd.congr_deriv (by
          rw [show -z - 1 = -(1 + z) by ring]; field_simp [hz.ne']))
      ((ContinuousOn.intervalIntegrable (by
        intro t ht; rw [Set.uIcc_of_le h2] at ht
        exact (Real.continuousAt_rpow_const t (-(1 + z)) (Or.inl (by linarith [ht.1]))).continuousWithinAt)))
    rw [hftc]; ring
  -- For 0 < z ≤ 1, 0 ≤ a n z ≤ 2 / (n+1)^2
  have ha_nonneg : ∀ (n : ℕ) {z : ℝ}, 0 < z → 0 ≤ a n z := by
    intro n z hz; dsimp [a]
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    have hint_le : ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), t ^ (-(1 + z)) ≤
        ∫ _t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ) ^ (-(1 + z)) :=
      intervalIntegral.integral_mono_on h2
        (ContinuousOn.intervalIntegrable (by
          intro t ht; rw [Set.uIcc_of_le h2] at ht
          exact (Real.continuousAt_rpow_const t (-(1 + z)) (Or.inl (by linarith [ht.1]))).continuousWithinAt))
        intervalIntegrable_const
        fun t ht => Real.rpow_le_rpow_of_nonpos h1 ht.1 (by linarith)
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at hint_le
    linarith
  have ha_le : ∀ (n : ℕ) {z : ℝ}, 0 ≤ z → z ≤ 1 → |a n z| ≤ 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    intro n z hz0 hz1
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h1ge : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
    have h2 : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
    have hnn : 0 ≤ a n z := by
      dsimp [a]
      have hint_le : ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), t ^ (-(1 + z)) ≤
          ∫ _t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), ((n + 1 : ℕ) : ℝ) ^ (-(1 + z)) :=
        intervalIntegral.integral_mono_on h2
          (ContinuousOn.intervalIntegrable (by
            intro t ht; rw [Set.uIcc_of_le h2] at ht
            exact (Real.continuousAt_rpow_const t (-(1 + z)) (Or.inl (by linarith [ht.1]))).continuousWithinAt))
          intervalIntegrable_const
          fun t ht => Real.rpow_le_rpow_of_nonpos h1 ht.1 (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at hint_le
      linarith
    rw [abs_of_nonneg hnn]
    have hge_rhs : ((n + 2 : ℕ) : ℝ) ^ (-(1 + z)) ≤
        ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), t ^ (-(1 + z)) := by
      have := intervalIntegral.integral_mono_on h2
        (intervalIntegrable_const (μ := volume))
        (ContinuousOn.intervalIntegrable (by
          intro t ht; rw [Set.uIcc_of_le h2] at ht
          exact (Real.continuousAt_rpow_const t (-(1 + z)) (Or.inl (by linarith [ht.1]))).continuousWithinAt))
        fun t ht => Real.rpow_le_rpow_of_nonpos (by linarith [ht.1] : 0 < t) ht.2 (by linarith)
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at this
      exact this
    -- Bound (n+1)^(-(1+z)) - (n+2)^(-(1+z)) via FTC: = ∫ (1+z) t^(-(2+z)) dt ≤ 2 / (n+1)^2
    have hdiff_eq : ((n + 1 : ℕ) : ℝ) ^ (-(1 + z)) - ((n + 2 : ℕ) : ℝ) ^ (-(1 + z)) =
        ∫ t in ((n + 1 : ℕ) : ℝ)..((n + 2 : ℕ) : ℝ), (1 + z) * t ^ (-(2 + z)) := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h2
        (f := fun t : ℝ => -(t ^ (-(1 + z))))
        (f' := fun t : ℝ => (1 + z) * t ^ (-(2 + z)))
        (fun t ht => (Real.continuousAt_rpow_const t (-(1 + z)) (Or.inl (by linarith [ht.1]))).neg.continuousWithinAt)
        (fun t ht => by
          have hd := (Real.hasDerivAt_rpow_const (Or.inl (by linarith [ht.1] : t ≠ 0)) (p := -(1 + z))).neg
          exact hd.congr_deriv (by rw [show -(1 + z) - 1 = -(2 + z) by ring]; ring))
        (ContinuousOn.intervalIntegrable (by
          intro t ht; rw [Set.uIcc_of_le h2] at ht
          exact ((continuousAt_const (y := 1 + z)).mul (Real.continuousAt_rpow_const t (-(2 + z)) (Or.inl (by linarith [ht.1])))).continuousWithinAt))
      linarith
    have hdiff_le : ((n + 1 : ℕ) : ℝ) ^ (-(1 + z)) - ((n + 2 : ℕ) : ℝ) ^ (-(1 + z)) ≤
        2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
      rw [hdiff_eq]
      have hle_i := intervalIntegral.integral_mono_on h2
        (ContinuousOn.intervalIntegrable (by
          intro t ht; rw [Set.uIcc_of_le h2] at ht
          exact ((continuousAt_const (y := 1 + z)).mul (Real.continuousAt_rpow_const t (-(2 + z)) (Or.inl (by linarith [ht.1])))).continuousWithinAt))
        (intervalIntegrable_const (μ := volume))
        fun t ht => by
          calc (1 + z) * t ^ (-(2 + z))
              ≤ 2 * t ^ (-(2 : ℝ)) := by
                have ht1 : 1 ≤ t := h1ge.trans ht.1
                exact mul_le_mul (by linarith)
                  (Real.rpow_le_rpow_of_exponent_le ht1 (by linarith))
                  (Real.rpow_nonneg (by linarith) _) (by norm_num)
            _ ≤ 2 * ((n + 1 : ℕ) : ℝ) ^ (-(2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h1 ht.1 (by norm_num)) (by norm_num)
            _ = 2 / ((n + 1 : ℕ) : ℝ) ^ 2 := by
                rw [Real.rpow_neg h1.le]; norm_num; ring
      rw [intervalIntegral.integral_const, smul_eq_mul,
        show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring, one_mul] at hle_i
      exact hle_i
    dsimp [a] at hnn ⊢; linarith
  -- Rewrite realZeta (1+z) - z⁻¹ = ∑' n, a n z for z > 0
  have hsum_eq : ∀ {z : ℝ}, 0 < z → realZeta (1 + z) - z⁻¹ = ∑' n : ℕ, a n z := by
    intro z hz
    have h1 : realZeta (1 + z) = ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(1 + z)) := by
      unfold realZeta
      have hs := realZeta_summable hz
      rw [hs.tsum_eq_zero_add]; simp
    have h2 : HasSum (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-z) - ((n + 2 : ℕ) : ℝ) ^ (-z)) / z) z⁻¹ := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
        have h1' : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have h2' : ((n + 1 : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ n + 2)
        have := Real.rpow_le_rpow_of_nonpos h1' h2' (by linarith : -z ≤ 0)
        exact div_nonneg (by linarith) hz.le)]
      have htel : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ) ^ (-z) - ((n + 2 : ℕ) : ℝ) ^ (-z)) / z =
            (1 - ((N + 1 : ℕ) : ℝ) ^ (-z)) / z := by
        intro N; induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [htel]
      have ht0 : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-z)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hz).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa [one_div] using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht0).div_const z
    have hs1 : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + z))) := by
      have hs := (realZeta_summable hz).comp_injective Nat.succ_injective
      exact hs.congr fun n => by simp
    rw [h1, ← h2.tsum_eq, ← hs1.tsum_sub h2.summable]
    exact tsum_congr fun n => (ha_eval n hz).symm
  -- Dominated convergence as z → 0⁺
  have hbound_s : Summable (fun n : ℕ => 2 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    have hs := (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
    exact (hs.mul_left 2).congr fun n => by simp [div_eq_mul_inv]
  have hlim_n : ∀ n : ℕ, Tendsto (a n) (nhdsWithin 0 (Ioi 0))
      (nhds (1 / ((n + 1 : ℕ) : ℝ) - (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)))) := by
    intro n
    have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have h_ev : Tendsto (fun z : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + z)) -
        (((n + 1 : ℕ) : ℝ) ^ (-z) - ((n + 2 : ℕ) : ℝ) ^ (-z)) / z) (nhdsWithin 0 (Ioi 0))
        (nhds (1 / ((n + 1 : ℕ) : ℝ) - (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)))) := by
      have ht1 : Tendsto (fun z : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + z))) (nhdsWithin 0 (Ioi 0))
          (nhds (1 / ((n + 1 : ℕ) : ℝ))) := by
        have hc : Continuous (fun z : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-(1 + z))) :=
          continuous_const.rpow (continuous_const.add continuous_id).neg (fun _ => Or.inl h1.ne')
        have hval := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa [Real.rpow_neg_one, one_div] using hval
      have hd_f : HasDerivAt (fun z : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-z) - ((n + 2 : ℕ) : ℝ) ^ (-z))
          (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) 0 := by
        have d1 : HasDerivAt (fun z : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-z)) (-Real.log ((n + 1 : ℕ) : ℝ)) 0 := by
          have := (hasDerivAt_id (0 : ℝ)).neg.const_rpow h1
          simpa using this
        have d2 : HasDerivAt (fun z : ℝ => ((n + 2 : ℕ) : ℝ) ^ (-z)) (-Real.log ((n + 2 : ℕ) : ℝ)) 0 := by
          have := (hasDerivAt_id (0 : ℝ)).neg.const_rpow h2
          simpa using this
        exact (d1.sub d2).congr_deriv (by ring)
      have ht2 : Tendsto (fun z : ℝ => (((n + 1 : ℕ) : ℝ) ^ (-z) - ((n + 2 : ℕ) : ℝ) ^ (-z)) / z)
          (nhdsWithin 0 (Ioi 0)) (nhds (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))) := by
        have hslope := hd_f.tendsto_slope_zero_right
        refine hslope.congr fun z => by simp [smul_eq_mul, div_eq_inv_mul]
      exact ht1.sub ht2
    exact h_ev.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (ha_eval n hz).symm)
  have htsum_lim : Tendsto (fun z : ℝ => ∑' n : ℕ, a n z) (nhdsWithin 0 (Ioi 0))
      (nhds (∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ) - (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))))) :=
    tendsto_tsum_of_dominated_convergence hbound_s hlim_n (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz n
      exact by simpa [Real.norm_eq_abs] using ha_le n hz.1.le hz.2.le)
  have hsum_zero : (∑' n : ℕ, (1 / ((n + 1 : ℕ) : ℝ) - (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)))) =
      Real.eulerMascheroniConstant := by
    have hhas : HasSum (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) - (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)))
        Real.eulerMascheroniConstant := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by
        have h1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
        have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
        have := Real.log_le_sub_one_of_pos (div_pos h2 h1)
        rw [Real.log_div h2.ne' h1.ne'] at this
        have hsub : ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = 1 / ((n + 1 : ℕ) : ℝ) := by
          field_simp [h1.ne']; push_cast; ring
        linarith)]
      have hpart : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, (1 / ((n + 1 : ℕ) : ℝ) - (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))) =
            (harmonic N : ℝ) - Real.log ((N : ℝ) + 1) := by
        intro N; induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih, harmonic_succ]
          push_cast; ring
      simp_rw [hpart]
      exact Real.tendsto_harmonic_sub_log_add_one
    exact hhas.tsum_eq
  rw [hsum_zero] at htsum_lim
  exact htsum_lim.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; exact (hsum_eq hz).symm)

/-! ### 3. Periodized Kernel `SOf`, Exact Mellin Moments & Continuous Hankel Limit -/

/-- Logarithmic window lift `φ(v) = ψ(log(v / B))` for `v > 0`, `0` for `v ≤ 0`. -/
noncomputable def phiOf (ψ : ℝ → ℝ) (v : ℝ) : ℝ :=
  if 0 < v then ψ (Real.log (v / eB)) else 0

/-- Periodized kernel `S(v) = ∑_{k ≥ 1} f(k v)` for `v > 0`, `0` for `v ≤ 0`. -/
noncomputable def SOf (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  if 0 < v then ∑' k : ℕ, if k = 0 then (0 : ℝ) else f ((k : ℝ) * v) else 0

theorem SOf_eq_zero_of_le_zero (f : ℝ → ℝ) {v : ℝ} (hv : v ≤ 0) : SOf f v = 0 := by
  unfold SOf; rw [ite_eq_right (not_lt.mpr hv)]

theorem SOf_eq_zero_of_ge_bStar (f : ℝ → ℝ) (hsupp : ∀ u : ℝ, (u ≤ aStarInf ∨ bStarInf ≤ u) → f u = 0)
    {v : ℝ} (hv : bStarInf ≤ v) : SOf f v = 0 := by
  unfold SOf
  split_ifs with hv0
  · refine (tsum_congr fun k => ?_).trans tsum_zero
    split_ifs with hk0
    · rfl
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      exact hsupp _ (Or.inr (by nlinarith))
  · rfl

theorem SOf_eq_sum_pos (f : ℝ → ℝ) (hsupp : ∀ u : ℝ, (u ≤ aStarInf ∨ bStarInf ≤ u) → f u = 0)
    {v : ℝ} (hv : 0 < v) :
    SOf f v = ∑ k ∈ Finset.Icc 1 ⌊bStarInf / v⌋₊, f ((k : ℝ) * v) := by
  unfold SOf; rw [ite_eq_left hv]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊bStarInf / v⌋₊)]
  · exact Finset.sum_congr rfl fun k hk => by
      have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
      simp [hk0]
  · intro k hk
    by_cases hk0 : k = 0
    · simp [hk0]
    · simp only [hk0, ite_false]
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have hgt : ⌊bStarInf / v⌋₊ < k := by
        by_contra hle; push Not at hle; exact hk (Finset.mem_Icc.mpr ⟨hk1, hle⟩)
      have hkv : bStarInf ≤ (k : ℝ) * v := by
        have h1 : bStarInf / v < (k : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
        exact ((div_lt_iff₀ hv).mp h1).le
      exact hsupp _ (Or.inr hkv)

/-- **Exact Mellin transform of `S(v)` for real `z > 0` (i.e., `s = 1 + z > 1`):**
`∫_0^{b_*} S(v) v^z dv = -z · realZeta (1 + z) · B^z · ∫_{-ℓ/2}^{ℓ/2} ψ(x) e^{zx} dx`. -/
theorem mellin_SOf_eq_pos {ψ f : ℝ → ℝ}
    (_hψ_cont : Continuous ψ)
    (hψ_supp : ∀ x : ℝ, ell / 2 ≤ |x| → ψ x = 0)
    (hder : ∀ v : ℝ, HasDerivAt (phiOf ψ) (f v) v)
    (hf_cont : Continuous f)
    {z : ℝ} (hz : 0 < z) :
    ∫ v in Ioc (0 : ℝ) bStarInf, SOf f v * v ^ z =
      -(z * realZeta (1 + z)) * eB ^ z * ∫ x in (-(ell / 2))..(ell / 2), ψ x * Real.exp (z * x) := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  have hphi_supp : ∀ v : ℝ, (v ≤ aStarInf ∨ bStarInf ≤ v) → phiOf ψ v = 0 := by
    intro v hv; unfold phiOf; split_ifs with hv0
    · refine hψ_supp _ ?_
      rcases hv with hlo | hhi
      · have : v / eB ≤ Real.exp (-(ell / 2)) := (div_le_iff₀ hB0).mpr (by unfold aStarInf at hlo; linarith)
        have hlog := Real.log_le_log (div_pos hv0 hB0) this; rw [Real.log_exp] at hlog
        rw [abs_of_nonpos (by linarith [ell_pos])]; linarith
      · have : Real.exp (ell / 2) ≤ v / eB := (le_div_iff₀ hB0).mpr (by unfold bStarInf at hhi; linarith)
        have hlog := Real.log_le_log (Real.exp_pos _) this; rw [Real.log_exp] at hlog
        rw [abs_of_nonneg (by linarith [ell_pos])]; exact hlog
    · rfl
  have hf_supp : ∀ v : ℝ, (v ≤ aStarInf ∨ bStarInf ≤ v) → f v = 0 := by
    intro v hv
    by_cases hlt : v < aStarInf
    · have hloc : phiOf ψ =ᶠ[nhds v] fun _ => 0 :=
        Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun w hw => hphi_supp w (Or.inl hw.le)
      exact (hder v).unique ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hloc)
    · by_cases hgt : bStarInf < v
      · have hloc : phiOf ψ =ᶠ[nhds v] fun _ => 0 :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hgt) fun w hw => hphi_supp w (Or.inr hw.le)
        exact (hder v).unique ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hloc)
      · have heq : v = aStarInf ∨ v = bStarInf := by
          rcases hv with h1 | h2
          · exact Or.inl (le_antisymm h1 (le_of_not_gt hlt))
          · exact Or.inr (le_antisymm (le_of_not_gt hgt) h2)
        have hzero_on : ∀ w : ℝ, (w < aStarInf ∨ bStarInf < w) → f w = 0 := fun w hw => by
          rcases hw with hl | hr
          · exact (hder w).unique ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hl) fun u hu => hphi_supp u (Or.inl hu.le)))
          · exact (hder w).unique ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun u hu => hphi_supp u (Or.inr hu.le)))
        rcases heq with rfl | rfl
        · have ht1 : Tendsto (fun n : ℕ => aStarInf - 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds aStarInf) := by
            have := (tendsto_const_nhds (x := aStarInf)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
            simpa [one_div] using this
          exact tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp ht1)
            (tendsto_const_nhds.congr fun n => (hzero_on _ (Or.inl (by
              dsimp only; have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
              linarith))).symm)
        · have ht2 : Tendsto (fun n : ℕ => bStarInf + 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds bStarInf) := by
            have := (tendsto_const_nhds (x := bStarInf)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
            simpa [one_div] using this
          exact tendsto_nhds_unique (hf_cont.continuousAt.tendsto.comp ht2)
            (tendsto_const_nhds.congr fun n => (hzero_on _ (Or.inr (by
              dsimp only; have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
              linarith))).symm)
  -- Swap sum and integral using integral_tsum
  let g : ℕ → ℝ → ℝ := fun k v => if k = 0 then 0 else f ((k : ℝ) * v) * v ^ z
  have hmeas : ∀ k : ℕ, AEStronglyMeasurable (g k) (volume.restrict (Ioc (0 : ℝ) bStarInf)) := fun k => by
    dsimp [g]; split_ifs
    · exact aestronglyMeasurable_const
    · exact ((hf_cont.comp (continuous_const.mul continuous_id)).continuousOn.mul fun v hv =>
        (Real.continuousAt_rpow_const v z (Or.inl (ne_of_gt hv.1))).continuousWithinAt).aestronglyMeasurable measurableSet_Ioc
  have hterm_int : ∀ k : ℕ, k ≠ 0 →
      ∫ v in Ioc (0 : ℝ) bStarInf, f ((k : ℝ) * v) * v ^ z =
        (k : ℝ) ^ (-(1 + z)) * ∫ u in aStarInf..bStarInf, f u * u ^ z := by
    intro k hk0
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    have himg : (fun v : ℝ => (k : ℝ) * v) '' Ioc (0 : ℝ) bStarInf = Ioc (0 : ℝ) ((k : ℝ) * bStarInf) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioc]; constructor
      · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨mul_pos hk_pos h1, mul_le_mul_of_nonneg_left h2 hk_pos.le⟩
      · rintro ⟨h1, h2⟩; exact ⟨u / k, ⟨div_pos h1 hk_pos, (div_le_iff₀ hk_pos).mpr (by linarith)⟩, by field_simp [hk_pos.ne']⟩
    have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioc (0 : ℝ) bStarInf) measurableSet_Ioc
      (f := fun v : ℝ => (k : ℝ) * v) (f' := fun _ => (k : ℝ))
      (fun v _ => ((hasDerivAt_id v).const_mul (k : ℝ)).congr_deriv (by ring) |>.hasDerivWithinAt)
      (fun _ _ _ _ h => mul_left_cancel₀ hk_pos.ne' h)
      (fun u : ℝ => f u * u ^ z)
    rw [himg] at hcv
    have hfull : ∫ u in Ioc (0 : ℝ) ((k : ℝ) * bStarInf), f u * u ^ z = ∫ u in aStarInf..bStarInf, f u * u ^ z := by
      rw [intervalIntegral.integral_of_le aStarInf_lt_bStarInf.le]
      have hsub : Ioc aStarInf bStarInf ⊆ Ioc (0 : ℝ) ((k : ℝ) * bStarInf) := fun u hu =>
        ⟨lt_trans aStarInf_pos hu.1, hu.2.trans (le_mul_of_one_le_left bStarInf_pos.le hk1)⟩
      exact (MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet hsub
        (Filter.Eventually.of_forall fun u ⟨_, hnot⟩ => by
          simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
          rw [hf_supp u (by rcases hnot with h | h; exact Or.inl h; exact Or.inr h.le), zero_mul]))
    rw [hfull] at hcv
    have hrew : ∫ v in Ioc (0 : ℝ) bStarInf, f ((k : ℝ) * v) * v ^ z =
        (k : ℝ) ^ (-(1 + z)) * ∫ v in Ioc (0 : ℝ) bStarInf, |(k : ℝ)| • (f ((k : ℝ) * v) * ((k : ℝ) * v) ^ z) := by
      rw [← MeasureTheory.integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
      rw [abs_of_pos hk_pos, smul_eq_mul, Real.mul_rpow hk_pos.le hv.1.le]
      have hk_pow : (k : ℝ) ^ (-(1 + z)) * (k : ℝ) * (k : ℝ) ^ z = 1 := by
        rw [show (k : ℝ) ^ (-(1 + z)) * (k : ℝ) * (k : ℝ) ^ z =
            (k : ℝ) ^ (-(1 + z)) * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ z) by rw [Real.rpow_one]; ring,
          ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]
        simp
      calc f ((k : ℝ) * v) * v ^ z
          = 1 * (f ((k : ℝ) * v) * v ^ z) := (one_mul _).symm
        _ = ((k : ℝ) ^ (-(1 + z)) * (k : ℝ) * (k : ℝ) ^ z) * (f ((k : ℝ) * v) * v ^ z) := by rw [hk_pow]
        _ = (k : ℝ) ^ (-(1 + z)) * ((k : ℝ) * (f ((k : ℝ) * v) * ((k : ℝ) ^ z * v ^ z))) := by ring
    rw [hrew, ← hcv]
  have hnorm_sum_lt : ∑' k : ℕ, ∫⁻ v in Ioc (0 : ℝ) bStarInf, ‖g k v‖ₑ ≠ ⊤ := by
    have hC : ∃ M : ℝ, 0 ≤ M ∧ ∀ u ∈ Icc aStarInf bStarInf, |f u| ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn (s := Icc aStarInf bStarInf)
      exact ⟨max M 0, le_max_right _ _, fun u hu => (by simpa [Real.norm_eq_abs] using hM u hu : |f u| ≤ M).trans (le_max_left _ _)⟩
    obtain ⟨M, hM0, hM⟩ := hC
    have hbd_k : ∀ k : ℕ, k ≠ 0 →
        ∫⁻ v in Ioc (0 : ℝ) bStarInf, ‖g k v‖ₑ ≤
          ENNReal.ofReal ((k : ℝ) ^ (-(1 + z)) * (M * bStarInf ^ z * bStarInf)) := by
      intro k hk0
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      have hle_int : ∫ v in Ioc (0 : ℝ) bStarInf, |g k v| ≤
          (k : ℝ) ^ (-(1 + z)) * (M * bStarInf ^ z * bStarInf) := by
        have hcv_abs := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
          (s := Ioc (0 : ℝ) bStarInf) measurableSet_Ioc
          (f := fun v : ℝ => (k : ℝ) * v) (f' := fun _ => (k : ℝ))
          (fun v _ => ((hasDerivAt_id v).const_mul (k : ℝ)).congr_deriv (by ring) |>.hasDerivWithinAt)
          (fun _ _ _ _ h => mul_left_cancel₀ hk_pos.ne' h)
          (fun u : ℝ => |f u| * u ^ z)
        have himg : (fun v : ℝ => (k : ℝ) * v) '' Ioc (0 : ℝ) bStarInf = Ioc (0 : ℝ) ((k : ℝ) * bStarInf) := by
          ext u; simp only [Set.mem_image, Set.mem_Ioc]; constructor
          · rintro ⟨v, ⟨h1, h2⟩, rfl⟩; exact ⟨mul_pos hk_pos h1, mul_le_mul_of_nonneg_left h2 hk_pos.le⟩
          · rintro ⟨h1, h2⟩; exact ⟨u / k, ⟨div_pos h1 hk_pos, (div_le_iff₀ hk_pos).mpr (by linarith)⟩, by field_simp [hk_pos.ne']⟩
        rw [himg] at hcv_abs
        have hfull : ∫ u in Ioc (0 : ℝ) ((k : ℝ) * bStarInf), |f u| * u ^ z = ∫ u in Ioc aStarInf bStarInf, |f u| * u ^ z := by
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
          exact MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
            (fun u hu => ⟨lt_trans aStarInf_pos hu.1, hu.2.trans (le_mul_of_one_le_left bStarInf_pos.le hk1)⟩)
            (Filter.Eventually.of_forall fun u ⟨_, hnot⟩ => by
              simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
              rw [hf_supp u (by rcases hnot with h | h; exact Or.inl h; exact Or.inr h.le), abs_zero, zero_mul])
        rw [hfull] at hcv_abs
        have hrew : ∫ v in Ioc (0 : ℝ) bStarInf, |g k v| =
            (k : ℝ) ^ (-(1 + z)) * ∫ u in Ioc aStarInf bStarInf, |f u| * u ^ z := by
          rw [hcv_abs, ← MeasureTheory.integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
          dsimp [g]; rw [ite_eq_right hk0, abs_mul, abs_of_nonneg (Real.rpow_nonneg hv.1.le _),
            abs_of_pos hk_pos, Real.mul_rpow hk_pos.le hv.1.le]
          have hk_pow : (k : ℝ) ^ (-(1 + z)) * (k : ℝ) * (k : ℝ) ^ z = 1 := by
            rw [show (k : ℝ) ^ (-(1 + z)) * (k : ℝ) * (k : ℝ) ^ z =
                (k : ℝ) ^ (-(1 + z)) * ((k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ z) by rw [Real.rpow_one]; ring,
              ← Real.rpow_add hk_pos, ← Real.rpow_add hk_pos]; simp
          calc |f ((k : ℝ) * v)| * v ^ z = 1 * (|f ((k : ℝ) * v)| * v ^ z) := (one_mul _).symm
            _ = ((k : ℝ) ^ (-(1 + z)) * (k : ℝ) * (k : ℝ) ^ z) * (|f ((k : ℝ) * v)| * v ^ z) := by rw [hk_pow]
            _ = (k : ℝ) ^ (-(1 + z)) * ((k : ℝ) * (|f ((k : ℝ) * v)| * ((k : ℝ) ^ z * v ^ z))) := by ring
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hk_pos.le _)
        have hbound_int : ∫ u in Ioc aStarInf bStarInf, |f u| * u ^ z ≤
            ∫ _u in Ioc aStarInf bStarInf, M * bStarInf ^ z :=
          setIntegral_mono_on
            ((ContinuousOn.integrableOn_compact isCompact_Icc (by
              intro u hu
              exact (hf_cont.abs.continuousAt.mul (Real.continuousAt_rpow_const u z
                (Or.inl (lt_of_lt_of_le aStarInf_pos hu.1).ne'))).continuousWithinAt)).mono_set Ioc_subset_Icc_self)
            (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc
            fun u hu => mul_le_mul (hM u ⟨hu.1.le, hu.2⟩)
              (Real.rpow_le_rpow (lt_trans aStarInf_pos hu.1).le hu.2 hz.le)
              (Real.rpow_nonneg (lt_trans aStarInf_pos hu.1).le _) hM0
        rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr aStarInf_lt_bStarInf.le)] at hbound_int
        have hMbz : 0 ≤ M * bStarInf ^ z := mul_nonneg hM0 (Real.rpow_nonneg bStarInf_pos.le z)
        have hsub_le : bStarInf - aStarInf ≤ bStarInf := by linarith [aStarInf_pos]
        exact hbound_int.trans (by nlinarith)
      have hgi : Integrable (g k) (volume.restrict (Ioc (0 : ℝ) bStarInf)) :=
        (ContinuousOn.integrableOn_compact isCompact_Icc (by
          intro v hv
          have heq_g : g k = fun w => f ((k : ℝ) * w) * w ^ z := by ext w; dsimp [g]; rw [ite_eq_right hk0]
          rw [heq_g]
          exact ((hf_cont.comp (continuous_const.mul continuous_id)).continuousAt.mul
            (Real.continuousAt_rpow_const v z (by
              by_cases h0 : v = 0
              · right; linarith
              · left; exact h0))).continuousWithinAt)).mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_norm_eq_lintegral_enorm hgi]
      exact ENNReal.ofReal_le_ofReal (by simpa [Real.norm_eq_abs] using hle_int)
    have hsum_top : ∑' k : ℕ, ∫⁻ v in Ioc (0 : ℝ) bStarInf, ‖g k v‖ₑ ≤
        ENNReal.ofReal (realZeta (1 + z) * (M * bStarInf ^ z * bStarInf)) := by
      have hnn_term : ∀ k : ℕ, 0 ≤ (if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(1 + z))) * (M * bStarInf ^ z * bStarInf) :=
        fun k => mul_nonneg (by split_ifs; exact le_rfl; exact Real.rpow_nonneg (Nat.cast_nonneg k) _)
          (mul_nonneg (mul_nonneg hM0 (Real.rpow_nonneg bStarInf_pos.le z)) bStarInf_pos.le)
      rw [show ENNReal.ofReal (realZeta (1 + z) * (M * bStarInf ^ z * bStarInf)) =
          ∑' k : ℕ, ENNReal.ofReal ((if k = 0 then (0 : ℝ) else (k : ℝ) ^ (-(1 + z))) * (M * bStarInf ^ z * bStarInf)) by
        rw [← ENNReal.ofReal_tsum_of_nonneg hnn_term ((realZeta_summable hz).mul_right _), tsum_mul_right]; rfl]
      exact ENNReal.tsum_le_tsum fun k => by
        by_cases hk0 : k = 0
        · subst hk0; simp [g]
        · simp only [hk0, ite_false]; exact hbd_k k hk0
    exact (lt_of_le_of_lt hsum_top ENNReal.ofReal_lt_top).ne
  have hrewrite : ∫ v in Ioc (0 : ℝ) bStarInf, SOf f v * v ^ z =
      ∫ v in Ioc (0 : ℝ) bStarInf, ∑' k : ℕ, g k v := by
    refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
    unfold SOf; rw [ite_eq_left hv.1, ← tsum_mul_right]
    exact tsum_congr fun k => by dsimp [g]; split_ifs <;> ring
  rw [hrewrite, MeasureTheory.integral_tsum hmeas hnorm_sum_lt]
  have hsum_eval : ∑' k : ℕ, ∫ v in Ioc (0 : ℝ) bStarInf, g k v =
      realZeta (1 + z) * ∫ u in aStarInf..bStarInf, f u * u ^ z := by
    unfold realZeta; rw [← tsum_mul_right]
    refine tsum_congr fun k => ?_
    by_cases hk0 : k = 0
    · subst hk0; simp [g]
    · simp only [g, hk0, ite_false]; exact hterm_int k hk0
  rw [hsum_eval]
  -- Evaluate ∫_{a_*}^{b_*} f(u) u^z du = -z * eB^z * ∫_{-ℓ/2}^{ℓ/2} ψ(x) e^{zx} dx
  have hibp : ∫ u in aStarInf..bStarInf, f u * u ^ z =
      -z * ∫ u in aStarInf..bStarInf, phiOf ψ u * u ^ (z - 1) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le aStarInf_lt_bStarInf.le
      (f := fun u : ℝ => phiOf ψ u * u ^ z)
      (f' := fun u : ℝ => f u * u ^ z + z * (phiOf ψ u * u ^ (z - 1)))
      (fun u hu => (((hder u).continuousAt).mul (Real.continuousAt_rpow_const u z (Or.inl (lt_of_lt_of_le aStarInf_pos hu.1).ne'))).continuousWithinAt)
      (fun u hu => by
        have hup : 0 < u := lt_trans aStarInf_pos hu.1
        exact ((hder u).mul (Real.hasDerivAt_rpow_const (Or.inl hup.ne') (p := z))).congr_deriv (by ring))
      ((ContinuousOn.intervalIntegrable (by
        intro u hu; rw [Set.uIcc_of_le aStarInf_lt_bStarInf.le] at hu
        exact ((hf_cont.continuousAt.mul (Real.continuousAt_rpow_const u z (Or.inl (lt_of_lt_of_le aStarInf_pos hu.1).ne'))).add
          (continuousAt_const.mul ((hder u).continuousAt.mul
            (Real.continuousAt_rpow_const u (z - 1) (Or.inl (lt_of_lt_of_le aStarInf_pos hu.1).ne'))))).continuousWithinAt)))
    have hi1 : IntervalIntegrable (fun u : ℝ => f u * u ^ z) volume aStarInf bStarInf :=
      ContinuousOn.intervalIntegrable (by
        intro u hu; rw [Set.uIcc_of_le aStarInf_lt_bStarInf.le] at hu
        exact (hf_cont.continuousAt.mul (Real.continuousAt_rpow_const u z (Or.inl (lt_of_lt_of_le aStarInf_pos hu.1).ne'))).continuousWithinAt)
    have hi2 : IntervalIntegrable (fun u : ℝ => phiOf ψ u * u ^ (z - 1)) volume aStarInf bStarInf :=
      ContinuousOn.intervalIntegrable (by
        intro u hu; rw [Set.uIcc_of_le aStarInf_lt_bStarInf.le] at hu
        exact ((hder u).continuousAt.mul (Real.continuousAt_rpow_const u (z - 1) (Or.inl (lt_of_lt_of_le aStarInf_pos hu.1).ne'))).continuousWithinAt)
    rw [intervalIntegral.integral_add hi1 (hi2.const_mul z), intervalIntegral.integral_const_mul,
      hphi_supp aStarInf (Or.inl le_rfl), hphi_supp bStarInf (Or.inr le_rfl)] at hftc
    simp only [zero_mul, sub_self] at hftc
    linarith
  have hsub : ∫ u in aStarInf..bStarInf, phiOf ψ u * u ^ (z - 1) =
      eB ^ z * ∫ x in (-(ell / 2))..(ell / 2), ψ x * Real.exp (z * x) := by
    let φe : ℝ → ℝ := fun x => eB * Real.exp x
    have hmono : StrictMono φe := fun _ _ h => mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hB0
    have himg : φe '' Ioc (-(ell / 2)) (ell / 2) = Ioc aStarInf bStarInf := by
      ext u; simp only [Set.mem_image, Set.mem_Ioc]; constructor
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
        exact ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h1) hB0,
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h2) hB0.le⟩
      · rintro ⟨h1, h2⟩
        have hu0 : 0 < u := lt_trans aStarInf_pos h1
        refine ⟨Real.log (u / eB), ⟨?_, ?_⟩, by dsimp [φe]; rw [Real.exp_log (div_pos hu0 hB0), mul_div_cancel₀ _ hB0.ne']⟩
        · have := Real.log_lt_log (Real.exp_pos _) ((lt_div_iff₀ hB0).mpr (by unfold aStarInf at h1; rw [mul_comm] at h1; exact h1))
          rwa [Real.log_exp] at this
        · have := Real.log_le_log (div_pos hu0 hB0) ((div_le_iff₀ hB0).mpr (by unfold bStarInf at h2; rw [mul_comm] at h2; exact h2))
          rwa [Real.log_exp] at this
    rw [intervalIntegral.integral_of_le aStarInf_lt_bStarInf.le,
      intervalIntegral.integral_of_le (by linarith [ell_pos] : -(ell / 2) ≤ ell / 2), ← himg]
    have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioc (-(ell / 2)) (ell / 2)) measurableSet_Ioc
      (f := φe) (f' := φe)
      (fun x _ => ((Real.hasDerivAt_exp x).const_mul eB).hasDerivWithinAt)
      (fun _ _ _ _ h => hmono.injective h)
      (fun u : ℝ => phiOf ψ u * u ^ (z - 1))
    rw [hcv, ← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
    have hφp : 0 < φe x := by dsimp [φe]; positivity
    rw [abs_of_pos hφp, smul_eq_mul, show phiOf ψ (φe x) = ψ x by
      unfold phiOf; rw [ite_eq_left hφp]; dsimp [φe]; rw [mul_div_cancel_left₀ _ hB0.ne', Real.log_exp]]
    have hpow : φe x * (φe x) ^ (z - 1) = eB ^ z * Real.exp (z * x) := by
      have h1 : φe x * (φe x) ^ (z - 1) = (φe x) ^ z := by
        rw [show φe x * (φe x) ^ (z - 1) = (φe x) ^ (1 : ℝ) * (φe x) ^ (z - 1) by rw [Real.rpow_one],
          ← Real.rpow_add hφp]; congr 1; ring
      rw [h1]; dsimp [φe]
      rw [Real.mul_rpow hB0.le (Real.exp_nonneg x), ← Real.exp_mul, mul_comm x z]
    calc φe x * (ψ x * (φe x) ^ (z - 1)) = ψ x * (φe x * (φe x) ^ (z - 1)) := by ring
      _ = eB ^ z * (ψ x * Real.exp (z * x)) := by rw [hpow]; ring
  rw [hibp, hsub]; ring

/-- **Revision 9, Item 1a — First exact moment:** `∫_0^{b_*} S(v) dv = -1`. -/
theorem moment0_SOf_eq_neg_one {ψ f : ℝ → ℝ}
    (hψ_cont : Continuous ψ)
    (hψ_supp : ∀ x : ℝ, ell / 2 ≤ |x| → ψ x = 0)
    (hψ_int : ∫ x in (-(ell / 2))..(ell / 2), ψ x = 1)
    (hder : ∀ v : ℝ, HasDerivAt (phiOf ψ) (f v) v)
    (hf_cont : Continuous f)
    (hS_cont : ContinuousOn (SOf f) (Ioc 0 bStarInf))
    {M : ℝ} (hM0 : 0 ≤ M) (hS_bd : ∀ v ∈ Ioc (0 : ℝ) bStarInf, |SOf f v| ≤ M) :
    ∫ v in (0 : ℝ)..bStarInf, SOf f v = -1 := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  have hlhs : Tendsto (fun z : ℝ => ∫ v in Ioc (0 : ℝ) bStarInf, SOf f v * v ^ z)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ v in Ioc (0 : ℝ) bStarInf, SOf f v)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M * max 1 bStarInf) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z _
      exact (hS_cont.mul fun v hv =>
        (Real.continuousAt_rpow_const v z (Or.inl hv.1.ne')).continuousWithinAt).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hv.1.le _)]
      refine mul_le_mul (hS_bd v hv) ?_ (Real.rpow_nonneg hv.1.le _) hM0
      by_cases hv1 : v ≤ 1
      · exact (Real.rpow_le_one hv.1.le hv1 hz.1.le).trans (le_max_left _ _)
      · push Not at hv1
        calc v ^ z ≤ v ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hv1.le hz.2.le
          _ = v := Real.rpow_one v
          _ ≤ bStarInf := hv.2
          _ ≤ max 1 bStarInf := le_max_right _ _
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hc : Continuous (fun z : ℝ => SOf f v * v ^ z) :=
        continuous_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl hv.1.ne'))
      have hval := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using hval
  have hzz : Tendsto (fun z : ℝ => z * realZeta (1 + z)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h1 := (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_real_zeta_sub_inv
    simp only [zero_mul] at h1
    have h2 : Tendsto (fun z : ℝ => 1 + z * (realZeta (1 + z) - z⁻¹)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa using tendsto_const_nhds.add h1
    exact h2.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; have hz0 : z ≠ 0 := (Set.mem_Ioi.mp hz).ne'; field_simp [hz0]; ring)
  have hB : Tendsto (fun z : ℝ => eB ^ z) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hc : Continuous (fun z : ℝ => eB ^ z) := continuous_const.rpow continuous_id (fun _ => Or.inl hB0.ne')
    have hval := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using hval
  have hG : Tendsto (fun z : ℝ => ∫ x in (-(ell / 2))..(ell / 2), ψ x * Real.exp (z * x))
      (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont.continuousOn (s := Icc (-(ell / 2)) (ell / 2))
    have hle_eq : ∀ z : ℝ, (∫ x in (-(ell / 2))..(ell / 2), ψ x * Real.exp (z * x)) =
        ∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x * Real.exp (z * x) := fun z =>
      intervalIntegral.integral_of_le (by linarith [ell_pos])
    simp_rw [hle_eq]
    rw [show (1 : ℝ) = ∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x by
      rw [← intervalIntegral.integral_of_le (by linarith [ell_pos])]; exact hψ_int.symm]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => max Mψ 0 * Real.exp (ell / 2)) ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z _
      exact (hψ_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
      have hψb : |ψ x| ≤ max Mψ 0 :=
        (by simpa [Real.norm_eq_abs] using hMψ x ⟨hx.1.le, hx.2⟩ : |ψ x| ≤ Mψ).trans (le_max_left _ _)
      have heb : Real.exp (z * x) ≤ Real.exp (ell / 2) :=
        Real.exp_le_exp.mpr (by nlinarith [hz.1, hz.2, hx.1, hx.2, ell_pos])
      exact mul_le_mul hψb heb (Real.exp_nonneg _) (le_max_right _ _)
    · exact integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
      have hc : Continuous (fun z : ℝ => ψ x * Real.exp (z * x)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const))
      have hval := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using hval
  have hrhs : Tendsto (fun z : ℝ => -(z * realZeta (1 + z)) * eB ^ z *
      ∫ x in (-(ell / 2))..(ell / 2), ψ x * Real.exp (z * x)) (nhdsWithin 0 (Ioi 0)) (nhds (-1)) := by
    simpa using ((hzz.neg).mul hB).mul hG
  have heq : Tendsto (fun z : ℝ => ∫ v in Ioc (0 : ℝ) bStarInf, SOf f v * v ^ z)
      (nhdsWithin 0 (Ioi 0)) (nhds (-1)) :=
    hrhs.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact (mellin_SOf_eq_pos hψ_cont hψ_supp hder hf_cont hz).symm)
  rw [intervalIntegral.integral_of_le bStarInf_pos.le]
  exact tendsto_nhds_unique hlhs heq

/-- **Revision 9, Item 1b — Second exact moment:** `∫_0^{b_*} S(v) log v dv = -γ - log B`. -/
theorem moment1_SOf_eq_neg_gamma_sub_log_B {ψ f : ℝ → ℝ}
    (hψ_cont : Continuous ψ)
    (hψ_even : ∀ x : ℝ, ψ (-x) = ψ x)
    (hψ_supp : ∀ x : ℝ, ell / 2 ≤ |x| → ψ x = 0)
    (hψ_int : ∫ x in (-(ell / 2))..(ell / 2), ψ x = 1)
    (hder : ∀ v : ℝ, HasDerivAt (phiOf ψ) (f v) v)
    (hf_cont : Continuous f)
    (hS_cont : ContinuousOn (SOf f) (Ioc 0 bStarInf))
    {M : ℝ} (hM0 : 0 ≤ M) (hS_bd : ∀ v ∈ Ioc (0 : ℝ) bStarInf, |SOf f v| ≤ M) :
    ∫ v in (0 : ℝ)..bStarInf, SOf f v * Real.log v = -Real.eulerMascheroniConstant - Real.log eB := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  have hm0 : ∫ v in Ioc (0 : ℝ) bStarInf, SOf f v = -1 := by
    rw [← intervalIntegral.integral_of_le bStarInf_pos.le]
    exact moment0_SOf_eq_neg_one hψ_cont hψ_supp hψ_int hder hf_cont hS_cont hM0 hS_bd
  have hSi : IntegrableOn (SOf f) (Ioc (0 : ℝ) bStarInf) :=
    (integrableOn_const (C := M) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      (hS_cont.aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          simpa [Real.norm_eq_abs] using hS_bd v hv)
  -- LHS difference quotient → ∫_0^{b_*} S(v) log v dv
  have hlhs : Tendsto (fun z : ℝ => ((∫ v in Ioc (0 : ℝ) bStarInf, SOf f v * v ^ z) - (-1)) / z)
      (nhdsWithin 0 (Ioi 0)) (nhds (∫ v in Ioc (0 : ℝ) bStarInf, SOf f v * Real.log v)) := by
    have hlog_int : IntegrableOn (fun v : ℝ => M * max 1 bStarInf * |Real.log v|) (Ioc (0 : ℝ) bStarInf) :=
      (integrableOn_log_Ioc bStarInf_pos).abs.const_mul _
    refine (tendsto_integral_filter_of_dominated_convergence
      (F := fun (z : ℝ) (v : ℝ) => SOf f v * ((v ^ z - 1) / z))
      (fun v => M * max 1 bStarInf * |Real.log v|) ?_ ?_ hlog_int ?_).congr' (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
        rw [← hm0]
        have hvi : IntegrableOn (fun v : ℝ => SOf f v * v ^ z) (Ioc (0 : ℝ) bStarInf) :=
          (integrableOn_const (C := M * max 1 bStarInf) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
            ((hS_cont.mul fun v hv =>
              (Real.continuousAt_rpow_const v z (Or.inl hv.1.ne')).continuousWithinAt).aestronglyMeasurable measurableSet_Ioc)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hv.1.le _)]
                refine mul_le_mul (hS_bd v hv) ?_ (Real.rpow_nonneg hv.1.le _) hM0
                by_cases hv1 : v ≤ 1
                · exact (Real.rpow_le_one hv.1.le hv1 hz.1.le).trans (le_max_left _ _)
                · push Not at hv1
                  exact ((Real.rpow_le_rpow_of_exponent_le hv1.le hz.2.le).trans (by rw [Real.rpow_one]; exact hv.2)).trans (le_max_right _ _))
        change (∫ v in Ioc (0 : ℝ) bStarInf, SOf f v * ((v ^ z - 1) / z)) =
          ((∫ v in Ioc (0 : ℝ) bStarInf, SOf f v * v ^ z) - ∫ v in Ioc (0 : ℝ) bStarInf, SOf f v) / z
        rw [← integral_sub hvi hSi, ← integral_div]
        exact setIntegral_congr_fun measurableSet_Ioc fun v _ => by ring)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z _
      exact (hS_cont.mul fun v hv =>
        (((Real.continuousAt_rpow_const v z (Or.inl hv.1.ne')).sub continuousAt_const).div_const z).continuousWithinAt).aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [Real.norm_eq_abs, abs_mul]
      -- Bound |(v^z - 1)/z| = |(exp(z log v) - 1)/z| ≤ |log v| * max 1 bStarInf via FTC
      have hqv : |(v ^ z - 1) / z| ≤ max 1 bStarInf * |Real.log v| := by
        have hftc : v ^ z - 1 = ∫ t in (0 : ℝ)..z, Real.log v * v ^ t := by
          have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1.le
            (f := fun t : ℝ => v ^ t) (f' := fun t : ℝ => Real.log v * v ^ t)
            (fun t _ => (continuous_const.rpow continuous_id (fun _ => Or.inl hv.1.ne')).continuousAt.continuousWithinAt)
            (fun t _ => ((hasDerivAt_id t).const_rpow hv.1).congr_deriv (by dsimp only [id]; ring))
            ((continuous_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl hv.1.ne'))).intervalIntegrable 0 z)
          simpa using this.symm
        rw [hftc, abs_div, abs_of_pos hz.1, div_le_iff₀ hz.1]
        calc |∫ t in (0 : ℝ)..z, Real.log v * v ^ t|
            ≤ ∫ t in (0 : ℝ)..z, |Real.log v * v ^ t| := intervalIntegral.abs_integral_le_integral_abs hz.1.le
          _ ≤ ∫ _t in (0 : ℝ)..z, max 1 bStarInf * |Real.log v| :=
              intervalIntegral.integral_mono_on hz.1.le
                ((continuous_const.mul (continuous_const.rpow continuous_id (fun _ => Or.inl hv.1.ne'))).abs.intervalIntegrable 0 z)
                intervalIntegrable_const
                fun t ht => by
                  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hv.1.le _), mul_comm]
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  by_cases hv1 : v ≤ 1
                  · exact (Real.rpow_le_one hv.1.le hv1 ht.1).trans (le_max_left _ _)
                  · push Not at hv1
                    exact ((Real.rpow_le_rpow_of_exponent_le hv1.le (ht.2.trans hz.2.le)).trans
                      (by rw [Real.rpow_one]; exact hv.2)).trans (le_max_right _ _)
          _ = max 1 bStarInf * |Real.log v| * z := by
              rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      calc |SOf f v| * |(v ^ z - 1) / z|
          ≤ M * (max 1 bStarInf * |Real.log v|) := mul_le_mul (hS_bd v hv) hqv (abs_nonneg _) hM0
        _ = M * max 1 bStarInf * |Real.log v| := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hd : HasDerivAt (fun z : ℝ => v ^ z) (Real.log v) 0 := by
        simpa [mul_comm] using (hasDerivAt_id (0 : ℝ)).const_rpow hv.1
      have hslope := hd.tendsto_slope_zero_right
      have ht : Tendsto (fun z : ℝ => (v ^ z - 1) / z) (nhdsWithin 0 (Ioi 0)) (nhds (Real.log v)) :=
        hslope.congr fun z => by simp [smul_eq_mul, div_eq_inv_mul]
      exact tendsto_const_nhds.mul ht
  -- RHS difference quotient → -(γ + log B) using product rule and G'(0) = 0 (by evenness)
  let G : ℝ → ℝ := fun z => ∫ x in (-(ell / 2))..(ell / 2), ψ x * Real.exp (z * x)
  have hG0 : G 0 = 1 := by simp [G, hψ_int]
  have hG_deriv : Tendsto (fun z : ℝ => (G z - 1) / z) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
    obtain ⟨Mψ, hMψ⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ_cont.continuousOn (s := Icc (-(ell / 2)) (ell / 2))
    have hG_eq : ∀ z : ℝ, G z = ∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x * Real.exp (z * x) :=
      fun z => intervalIntegral.integral_of_le (by linarith [ell_pos])
    have hodd : ∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x * x = 0 := by
      rw [← intervalIntegral.integral_of_le (by linarith [ell_pos])]
      have hneg := intervalIntegral.integral_comp_neg (a := -(ell / 2)) (b := ell / 2)
        (f := fun x : ℝ => ψ x * x)
      simp only [neg_neg, hψ_even, mul_neg, intervalIntegral.integral_neg] at hneg
      linarith
    have htend : Tendsto (fun z : ℝ => ∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x * ((Real.exp (z * x) - 1) / z))
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x * x)) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun _ => max Mψ 0 * (ell / 2) * Real.exp (ell / 2)) ?_ ?_
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z _
        exact (hψ_cont.mul (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).div_const z)).aestronglyMeasurable
      · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z hz
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        have hψb : |ψ x| ≤ max Mψ 0 :=
          (by simpa [Real.norm_eq_abs] using hMψ x ⟨hx.1.le, hx.2⟩ : |ψ x| ≤ Mψ).trans (le_max_left _ _)
        have hax : |x| ≤ ell / 2 := abs_le.mpr ⟨hx.1.le, hx.2⟩
        have hqe : |(Real.exp (z * x) - 1) / z| ≤ (ell / 2) * Real.exp (ell / 2) := by
          have hftc : Real.exp (z * x) - 1 = ∫ t in (0 : ℝ)..z, x * Real.exp (t * x) := by
            have := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1.le
              (f := fun t : ℝ => Real.exp (t * x)) (f' := fun t : ℝ => x * Real.exp (t * x))
              (by fun_prop)
              (fun t _ => ((hasDerivAt_id t).mul_const x).exp.congr_deriv (by dsimp only [id]; ring))
              (Continuous.intervalIntegrable (by fun_prop) 0 z)
            simp
          rw [hftc, abs_div, abs_of_pos hz.1, div_le_iff₀ hz.1]
          calc |∫ t in (0 : ℝ)..z, x * Real.exp (t * x)|
              ≤ ∫ t in (0 : ℝ)..z, |x * Real.exp (t * x)| := intervalIntegral.abs_integral_le_integral_abs hz.1.le
            _ ≤ ∫ _t in (0 : ℝ)..z, (ell / 2) * Real.exp (ell / 2) :=
                intervalIntegral.integral_mono_on hz.1.le
                  (Continuous.intervalIntegrable (by fun_prop) 0 z) intervalIntegrable_const
                  fun t ht => by
                    rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
                    refine mul_le_mul hax (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _) (by linarith [ell_pos])
                    nlinarith [ht.1, ht.2, hz.2, hx.1, hx.2, ell_pos]
            _ = (ell / 2) * Real.exp (ell / 2) * z := by
                rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
        calc |ψ x| * |(Real.exp (z * x) - 1) / z|
            ≤ max Mψ 0 * ((ell / 2) * Real.exp (ell / 2)) := mul_le_mul hψb hqe (abs_nonneg _) (le_max_right _ _)
          _ = max Mψ 0 * (ell / 2) * Real.exp (ell / 2) := by ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x _
        have hd : HasDerivAt (fun z : ℝ => Real.exp (z * x)) x 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).exp
        have ht : Tendsto (fun z : ℝ => (Real.exp (z * x) - 1) / z) (nhdsWithin 0 (Ioi 0)) (nhds x) :=
          hd.tendsto_slope_zero_right.congr fun z => by simp [smul_eq_mul, div_eq_inv_mul]
        exact tendsto_const_nhds.mul ht
    rw [hodd] at htend
    exact htend.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with z _
      rw [hG_eq z]
      have hi1 : IntegrableOn (fun x : ℝ => ψ x * Real.exp (z * x)) (Ioc (-(ell / 2)) (ell / 2)) :=
        (ContinuousOn.integrableOn_compact isCompact_Icc
          (hψ_cont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn).mono_set Ioc_subset_Icc_self
      have hi0 : IntegrableOn ψ (Ioc (-(ell / 2)) (ell / 2)) :=
        (ContinuousOn.integrableOn_compact isCompact_Icc hψ_cont.continuousOn).mono_set Ioc_subset_Icc_self
      have h1_eq : ∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x = 1 := by
        rw [← intervalIntegral.integral_of_le (by linarith [ell_pos])]; exact hψ_int
      calc (∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x * ((Real.exp (z * x) - 1) / z))
          = ((∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x * Real.exp (z * x)) -
              ∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x) / z := by
            rw [← integral_sub hi1 hi0, ← integral_div]
            exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
        _ = ((∫ x in Ioc (-(ell / 2)) (ell / 2), ψ x * Real.exp (z * x)) - 1) / z := by rw [h1_eq])
  have hB_deriv : Tendsto (fun z : ℝ => (eB ^ z - 1) / z) (nhdsWithin 0 (Ioi 0)) (nhds (Real.log eB)) := by
    have hd : HasDerivAt (fun z : ℝ => eB ^ z) (Real.log eB) 0 := by
      simpa [mul_comm] using (hasDerivAt_id (0 : ℝ)).const_rpow hB0
    exact hd.tendsto_slope_zero_right.congr fun z => by simp [smul_eq_mul, div_eq_inv_mul]
  have hB_lim : Tendsto (fun z : ℝ => eB ^ z) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have hval := (continuous_const.rpow continuous_id (fun _ => Or.inl hB0.ne')).continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa using hval
  have hG_lim : Tendsto G (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h1 := (tendsto_id.mono_left nhdsWithin_le_nhds).mul hG_deriv
    simp only [zero_mul] at h1
    have h2 : Tendsto (fun z : ℝ => 1 + z * ((G z - 1) / z)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa using tendsto_const_nhds.add h1
    exact h2.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; have hz0 : z ≠ 0 := (Set.mem_Ioi.mp hz).ne'; field_simp [hz0]; ring)
  have hzz_lim : Tendsto (fun z : ℝ => z * realZeta (1 + z)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
    have h1 := (tendsto_id.mono_left nhdsWithin_le_nhds).mul tendsto_real_zeta_sub_inv
    simp only [zero_mul] at h1
    have h2 : Tendsto (fun z : ℝ => 1 + z * (realZeta (1 + z) - z⁻¹)) (nhdsWithin 0 (Ioi 0)) (nhds 1) := by
      simpa using tendsto_const_nhds.add h1
    exact h2.congr' (by filter_upwards [self_mem_nhdsWithin] with z hz; have hz0 : z ≠ 0 := (Set.mem_Ioi.mp hz).ne'; field_simp [hz0]; ring)
  have hrhs : Tendsto (fun z : ℝ => (-(z * realZeta (1 + z)) * eB ^ z * G z - (-1)) / z)
      (nhdsWithin 0 (Ioi 0)) (nhds (-Real.eulerMascheroniConstant - Real.log eB)) := by
    have hcomb : Tendsto (fun z : ℝ =>
        -((realZeta (1 + z) - z⁻¹) * (eB ^ z * G z) +
          ((eB ^ z - 1) / z) * G z +
          (G z - 1) / z))
        (nhdsWithin 0 (Ioi 0)) (nhds (-Real.eulerMascheroniConstant - Real.log eB)) := by
      have ht := (((tendsto_real_zeta_sub_inv.mul (hB_lim.mul hG_lim)).add (hB_deriv.mul hG_lim)).add hG_deriv).neg
      convert ht using 1; ring
    exact hcomb.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz0 : z ≠ 0 := (Set.mem_Ioi.mp hz).ne'
      field_simp [hz0]; ring)
  have heq : Tendsto (fun z : ℝ => ((∫ v in Ioc (0 : ℝ) bStarInf, SOf f v * v ^ z) - (-1)) / z)
      (nhdsWithin 0 (Ioi 0)) (nhds (-Real.eulerMascheroniConstant - Real.log eB)) :=
    hrhs.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact congrArg (fun t => (t - (-1)) / z) (mellin_SOf_eq_pos hψ_cont hψ_supp hder hf_cont hz).symm)
  rw [intervalIntegral.integral_of_le bStarInf_pos.le]
  exact tendsto_nhds_unique hlhs heq

/-- **Revision 9, Item 2 — Exact continuous Hankel limit:**
`∫_0^{√b_*} ∫_0^{√b_*} S(xy) dx dy = γ - ell / 2` (> 0). -/
theorem hankel_double_integral_eq {f : ℝ → ℝ}
    (_hsupp : ∀ u : ℝ, (u ≤ aStarInf ∨ bStarInf ≤ u) → f u = 0)
    (hS_cont : ContinuousOn (SOf f) (Ioc 0 bStarInf))
    {M : ℝ} (hM0 : 0 ≤ M) (hS_bd : ∀ v ∈ Ioc (0 : ℝ) bStarInf, |SOf f v| ≤ M)
    (hm0 : ∫ v in (0 : ℝ)..bStarInf, SOf f v = -1)
    (hm1 : ∫ v in (0 : ℝ)..bStarInf, SOf f v * Real.log v = -Real.eulerMascheroniConstant - Real.log eB) :
    ∫ x in (0 : ℝ)..√bStarInf, ∫ y in (0 : ℝ)..√bStarInf, SOf f (x * y) = hankelLimit := by
  set R : ℝ := √bStarInf
  have hR : 0 < R := Real.sqrt_pos.mpr bStarInf_pos
  have hR2 : R * R = bStarInf := Real.mul_self_sqrt bStarInf_pos.le
  -- Change of variables y ↦ v = x * y for each x ∈ (0, R]
  have hinner : ∀ x ∈ Ioc (0 : ℝ) R,
      ∫ y in Ioc (0 : ℝ) R, SOf f (x * y) = x⁻¹ * ∫ v in Ioc (0 : ℝ) bStarInf,
        if v ≤ x * R then SOf f v else 0 := by
    intro x hx
    have himg : (fun y : ℝ => x * y) '' Ioc (0 : ℝ) R = Ioc (0 : ℝ) (x * R) := by
      ext v; simp only [Set.mem_image, Set.mem_Ioc]; constructor
      · rintro ⟨y, ⟨h1, h2⟩, rfl⟩; exact ⟨mul_pos hx.1 h1, mul_le_mul_of_nonneg_left h2 hx.1.le⟩
      · rintro ⟨h1, h2⟩; exact ⟨v / x, ⟨div_pos h1 hx.1, (div_le_iff₀ hx.1).mpr (by linarith)⟩, by field_simp [hx.1.ne']⟩
    have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioc (0 : ℝ) R) measurableSet_Ioc
      (f := fun y : ℝ => x * y) (f' := fun _ => x)
      (fun y _ => ((hasDerivAt_id y).const_mul x).congr_deriv (by ring) |>.hasDerivWithinAt)
      (fun _ _ _ _ h => mul_left_cancel₀ hx.1.ne' h)
      (SOf f)
    rw [himg, show (∫ y in Ioc (0 : ℝ) R, |x| • SOf f (x * y)) =
        x * ∫ y in Ioc (0 : ℝ) R, SOf f (x * y) by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioc fun y _ => by
        rw [abs_of_pos hx.1, smul_eq_mul]] at hcv
    have hsub : ∫ v in Ioc (0 : ℝ) (x * R), SOf f v =
        ∫ v in Ioc (0 : ℝ) bStarInf, if v ≤ x * R then SOf f v else 0 := by
      have hle : x * R ≤ bStarInf := by rw [← hR2]; exact mul_le_mul_of_nonneg_right hx.2 hR.le
      have heq_i : (fun v : ℝ => if v ≤ x * R then SOf f v else 0) =
          Set.indicator (Iic (x * R)) (SOf f) := by ext v; simp [Set.indicator]
      rw [heq_i, setIntegral_indicator measurableSet_Iic,
        show Ioc (0 : ℝ) bStarInf ∩ Iic (x * R) = Ioc (0 : ℝ) (x * R) by
          ext v; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iic]; constructor
          · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hle⟩, h2⟩]
    rw [← hsub, hcv]; field_simp [hx.1.ne']
  rw [intervalIntegral.integral_of_le hR.le]
  simp_rw [intervalIntegral.integral_of_le hR.le]
  rw [setIntegral_congr_fun measurableSet_Ioc hinner]
  have hpull : (∫ x in Ioc (0 : ℝ) R, x⁻¹ * ∫ v in Ioc (0 : ℝ) bStarInf,
      if v ≤ x * R then SOf f v else 0) =
      ∫ x in Ioc (0 : ℝ) R, ∫ v in Ioc (0 : ℝ) bStarInf,
        if v ≤ x * R then x⁻¹ * SOf f v else 0 :=
    setIntegral_congr_fun measurableSet_Ioc fun x _ => by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioc fun v _ => by split_ifs <;> ring
  rw [hpull]
  -- Fubini swap: integrability of |x⁻¹ * SOf f v| * 1_{v ≤ x R} on (0, R] × (0, b_*]
  have hprod_int : Integrable (Function.uncurry fun x v : ℝ =>
      if v ≤ x * R then x⁻¹ * SOf f v else 0)
      ((volume.restrict (Ioc (0 : ℝ) R)).prod (volume.restrict (Ioc (0 : ℝ) bStarInf))) := by
    have hmeas_p : AEStronglyMeasurable (Function.uncurry fun x v : ℝ =>
        if v ≤ x * R then x⁻¹ * SOf f v else 0)
        ((volume.restrict (Ioc (0 : ℝ) R)).prod (volume.restrict (Ioc (0 : ℝ) bStarInf))) := by
      have hmS : AEStronglyMeasurable (fun p : ℝ × ℝ => p.1⁻¹ * SOf f p.2)
          ((volume.restrict (Ioc (0 : ℝ) R)).prod (volume.restrict (Ioc (0 : ℝ) bStarInf))) :=
        (measurable_inv.comp measurable_fst).aestronglyMeasurable.mul
          ((hS_cont.aestronglyMeasurable measurableSet_Ioc).comp_snd)
      have hmSet : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1 * R} :=
        measurableSet_le measurable_snd (measurable_fst.mul_const R)
      exact (hmS.indicator hmSet).congr (Filter.Eventually.of_forall fun p => by
        simp [Function.uncurry, Set.indicator])
    rw [integrable_prod_iff' hmeas_p]
    have hnorm_v : ∀ v ∈ Ioc (0 : ℝ) bStarInf,
        ∫ x in Ioc (0 : ℝ) R, ‖if v ≤ x * R then x⁻¹ * SOf f v else 0‖ =
          |SOf f v| * Real.log (bStarInf / v) := by
      intro v hv
      have hlo : v / R ≤ R := (div_le_iff₀ hR).mpr (by linarith [hR2, hv.2])
      have heq_x : (fun x : ℝ => ‖if v ≤ x * R then x⁻¹ * SOf f v else 0‖) =
          Set.indicator (Ici (v / R)) (fun x => x⁻¹ * |SOf f v|) := by
        ext x; by_cases hx : x ∈ Ici (v / R)
        · have hvx : v ≤ x * R := (div_le_iff₀ hR).mp hx
          have hx0 : 0 < x := lt_of_lt_of_le (div_pos hv.1 hR) hx
          simp [Set.indicator_of_mem hx, hvx, Real.norm_eq_abs, abs_of_pos hx0]
        · have hvx : ¬ v ≤ x * R := fun h => hx ((div_le_iff₀ hR).mpr h)
          simp [Set.indicator_of_notMem hx, hvx]
      rw [heq_x, setIntegral_indicator measurableSet_Ici,
        show Ioc (0 : ℝ) R ∩ Ici (v / R) = Icc (v / R) R by
          ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]; constructor
          · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
          · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le (div_pos hv.1 hR) h1, h2⟩, h1⟩,
        MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
        ← intervalIntegral.integral_of_le hlo, intervalIntegral.integral_mul_const]
      have hlog_eq : ∫ x in (v / R)..R, x⁻¹ = Real.log (bStarInf / v) := by
        rw [integral_inv_of_pos (div_pos hv.1 hR) hR]
        congr 1; field_simp [hR.ne', hv.1.ne']; rw [← hR2]; ring
      rw [hlog_eq, mul_comm]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      have hbd_i : IntegrableOn (Set.indicator (Ici (v / R)) (fun x : ℝ => M * x⁻¹)) (Ioc (0 : ℝ) R) := by
        rw [IntegrableOn, MeasureTheory.integrable_indicator_iff measurableSet_Ici,
          IntegrableOn, Measure.restrict_restrict measurableSet_Ici,
          show Ici (v / R) ∩ Ioc (0 : ℝ) R = Icc (v / R) R by
            ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]; constructor
            · rintro ⟨h3, ⟨_, h2⟩⟩; exact ⟨h3, h2⟩
            · rintro ⟨h1, h2⟩; exact ⟨h1, ⟨lt_of_lt_of_le (div_pos hv.1 hR) h1, h2⟩⟩]
        exact ContinuousOn.integrableOn_compact isCompact_Icc fun x hx =>
          (continuousAt_const.mul (continuousAt_inv₀ (lt_of_lt_of_le (div_pos hv.1 hR) hx.1).ne')).continuousWithinAt
      have hmeas_x : AEStronglyMeasurable (fun x : ℝ => if v ≤ x * R then x⁻¹ * SOf f v else 0)
          (volume.restrict (Ioc (0 : ℝ) R)) :=
        (((measurable_inv.mul_const (SOf f v)).aestronglyMeasurable).indicator
          (measurableSet_le (measurable_const (a := v)) (measurable_id.mul_const R))).congr
          (Filter.Eventually.of_forall fun x => by simp [Set.indicator])
      exact hbd_i.mono' hmeas_x
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            by_cases hix : x ∈ Ici (v / R)
            · have hvx : v ≤ x * R := (div_le_iff₀ hR).mp hix
              simp only [Function.uncurry, hvx, ite_true, Set.indicator_of_mem hix,
                Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hx.1)]
              have := mul_le_mul_of_nonneg_left (hS_bd v hv) (inv_pos.mpr hx.1).le
              linarith
            · have hvx : ¬ v ≤ x * R := fun h => hix ((div_le_iff₀ hR).mpr h)
              simp [Function.uncurry, hvx, Set.indicator_of_notMem hix])
    · have hl_int : IntegrableOn (fun v : ℝ => M * (|Real.log bStarInf| + |Real.log v|)) (Ioc (0 : ℝ) bStarInf) :=
        ((integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).add
          (integrableOn_log_Ioc bStarInf_pos).abs).const_mul M
      refine hl_int.mono' ?_ ?_
      · exact (AEStronglyMeasurable.congr
          ((hS_cont.abs.mul fun v hv =>
            (Real.continuousAt_log (div_pos bStarInf_pos hv.1).ne' |>.comp
              (continuousAt_const.div continuousAt_id hv.1.ne')).continuousWithinAt).aestronglyMeasurable measurableSet_Ioc)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv; exact (hnorm_v v hv).symm))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
        change ‖∫ x in Ioc (0 : ℝ) R, ‖if v ≤ x * R then x⁻¹ * SOf f v else 0‖‖ ≤ _
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_v v hv,
          Real.log_div bStarInf_pos.ne' hv.1.ne']
        refine mul_le_mul (hS_bd v hv) ?_ (Real.log_nonneg ((one_le_div hv.1).mpr hv.2) |> fun h => by
          rwa [Real.log_div bStarInf_pos.ne' hv.1.ne'] at h) hM0
        have := abs_sub (Real.log bStarInf) (Real.log v)
        linarith [le_abs_self (Real.log bStarInf - Real.log v)]
  rw [MeasureTheory.integral_integral_swap hprod_int]
  have houter : ∀ v ∈ Ioc (0 : ℝ) bStarInf,
      ∫ x in Ioc (0 : ℝ) R, (if v ≤ x * R then x⁻¹ * SOf f v else 0) =
        SOf f v * (Real.log bStarInf - Real.log v) := by
    intro v hv
    have hlo : v / R ≤ R := (div_le_iff₀ hR).mpr (by linarith [hR2, hv.2])
    have heq_x : (fun x : ℝ => if v ≤ x * R then x⁻¹ * SOf f v else 0) =
        Set.indicator (Ici (v / R)) (fun x => x⁻¹ * SOf f v) := by
      ext x; by_cases hx : x ∈ Ici (v / R)
      · have hvx : v ≤ x * R := (div_le_iff₀ hR).mp hx
        simp [Set.indicator_of_mem hx, hvx]
      · have hvx : ¬ v ≤ x * R := fun h => hx ((div_le_iff₀ hR).mpr h)
        simp [Set.indicator_of_notMem hx, hvx]
    rw [heq_x, setIntegral_indicator measurableSet_Ici,
      show Ioc (0 : ℝ) R ∩ Ici (v / R) = Icc (v / R) R by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]; constructor
        · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨⟨lt_of_lt_of_le (div_pos hv.1 hR) h1, h2⟩, h1⟩,
      MeasureTheory.setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le hlo, intervalIntegral.integral_mul_const]
    have hlog_eq : ∫ x in (v / R)..R, x⁻¹ = Real.log bStarInf - Real.log v := by
      rw [integral_inv_of_pos (div_pos hv.1 hR) hR,
        show R / (v / R) = bStarInf / v by field_simp [hR.ne', hv.1.ne']; rw [← hR2]; ring,
        Real.log_div bStarInf_pos.ne' hv.1.ne']
    rw [hlog_eq, mul_comm]
  rw [setIntegral_congr_fun measurableSet_Ioc houter]
  have hi0 : IntegrableOn (fun v : ℝ => SOf f v * Real.log bStarInf) (Ioc (0 : ℝ) bStarInf) :=
    ((integrableOn_const (C := M) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      (hS_cont.aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          simpa [Real.norm_eq_abs] using hS_bd v hv)).mul_const _
  have hi1 : IntegrableOn (fun v : ℝ => SOf f v * Real.log v) (Ioc (0 : ℝ) bStarInf) :=
    ((integrableOn_log_Ioc bStarInf_pos).abs.const_mul M).mono'
      ((hS_cont.mul fun v hv => (Real.continuousAt_log hv.1.ne').continuousWithinAt).aestronglyMeasurable measurableSet_Ioc)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hS_bd v hv) (abs_nonneg _))
  rw [show (fun v : ℝ => SOf f v * (Real.log bStarInf - Real.log v)) =
      fun v => SOf f v * Real.log bStarInf - SOf f v * Real.log v by ext v; ring,
    integral_sub hi0 hi1, integral_mul_const,
    ← intervalIntegral.integral_of_le bStarInf_pos.le,
    ← intervalIntegral.integral_of_le bStarInf_pos.le, hm0, hm1]
  have hlog_b : Real.log bStarInf = Real.log eB + ell / 2 := by
    unfold bStarInf; rw [Real.log_mul (by unfold eB; norm_num) (Real.exp_pos _).ne', Real.log_exp]
  rw [hlog_b]; unfold hankelLimit; ring

/-! ### 4. Exact Symmetric Vaughan Identity (Using `μ * 1 = δ₁`) -/

/-- **Exact symmetric Vaughan identity:**
For ANY `f : ℝ → ℝ` supported in `(aStarInf, bStarInf)`, ANY `X > bStarInf / aStarInf ^ 2`,
and `H = ⌊√(bStarInf * X)⌋₊`:
`∑_{a,d ≤ H} μ(a) μ(d) S(ad / X) = -∑' n, μ(n) f(n / X)`. -/
theorem vaughan_mu_eq_neg_Bf {f : ℝ → ℝ}
    (hsupp : ∀ u : ℝ, (u ≤ aStarInf ∨ bStarInf ≤ u) → f u = 0)
    {X : ℝ} (hX : bStarInf / aStarInf ^ 2 < X) :
    let H := ⌊√(bStarInf * X)⌋₊
    ∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
      (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) *
        SOf f ((a : ℝ) * (d : ℝ) / X) =
      -∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * f ((n : ℝ) / X) := by
  intro H
  have hX0 : 0 < X := lt_trans (div_pos bStarInf_pos (pow_pos aStarInf_pos 2)) hX
  have hH_lt_aX : (H : ℝ) < aStarInf * X := by
    have hsq : √(bStarInf * X) < aStarInf * X := by
      have := (div_lt_iff₀ (pow_pos aStarInf_pos 2)).mp hX
      rw [← Real.sqrt_sq (mul_pos aStarInf_pos hX0).le]
      exact Real.sqrt_lt_sqrt (mul_pos bStarInf_pos hX0).le (by nlinarith)
    exact (Nat.floor_le (Real.sqrt_nonneg _)).trans_lt hsq
  set N : ℕ := ⌊bStarInf * X⌋₊
  -- Rewrite RHS as finite sum over Icc 1 N
  have hRHS : (∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * f ((n : ℝ) / X)) =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.moebius n : ℝ) * f ((n : ℝ) / X) := by
    refine tsum_eq_sum fun n hn => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp
    · have hgt : N < n := by by_contra hle; push Not at hle; exact hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, hle⟩)
      have hb : bStarInf ≤ (n : ℝ) / X := by
        rw [le_div_iff₀ hX0]
        exact ((Nat.lt_floor_add_one (bStarInf * X)).trans_le (by exact_mod_cast hgt)).le
      rw [hsupp _ (Or.inr hb), mul_zero]
  -- Expand LHS by k and swap to outer sum over n = a * d * k ∈ Icc 1 N
  have hLHS : ∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
        (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) *
          SOf f ((a : ℝ) * (d : ℝ) / X) =
      ∑ n ∈ Finset.Icc 1 N, f ((n : ℝ) / X) *
        ((∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
          if a * d ∣ n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius d else 0 : ℤ) : ℝ) := by
    have hstep1 : ∀ a ∈ Finset.Icc 1 H, ∀ d ∈ Finset.Icc 1 H,
        (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) *
          SOf f ((a : ℝ) * (d : ℝ) / X) =
        ∑ n ∈ Finset.Icc 1 N, f ((n : ℝ) / X) *
          (if a * d ∣ n then (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0) := by
      intro a ha d hd
      have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have had_pos : 0 < a * d := Nat.mul_pos ha1 hd1
      have hv_pos : 0 < (a : ℝ) * (d : ℝ) / X := by positivity
      rw [SOf_eq_sum_pos f hsupp hv_pos, Finset.mul_sum]
      have hdiv_eq : N / (a * d) = ⌊bStarInf / ((a : ℝ) * (d : ℝ) / X)⌋₊ := by
        have hq_eq : bStarInf / ((a : ℝ) * (d : ℝ) / X) = (bStarInf * X) / ((a * d : ℕ) : ℝ) := by
          push_cast; field_simp [hX0.ne']
        rw [hq_eq]
        apply le_antisymm
        · exact Nat.le_floor ((le_div_iff₀ (by positivity : (0 : ℝ) < ((a * d : ℕ) : ℝ))).mpr
            ((by exact_mod_cast Nat.div_mul_le_self N (a * d) : ((N / (a * d) : ℕ) : ℝ) * ((a * d : ℕ) : ℝ) ≤ (N : ℝ)).trans
              (Nat.floor_le (mul_pos bStarInf_pos hX0).le)))
        · refine (Nat.le_div_iff_mul_le had_pos).mpr (Nat.le_floor ?_)
          exact_mod_cast (le_div_iff₀ (by positivity : (0 : ℝ) < ((a * d : ℕ) : ℝ))).mp
            (Nat.floor_le (div_nonneg (mul_pos bStarInf_pos hX0).le (Nat.cast_nonneg _)))
      rw [show (∑ n ∈ Finset.Icc 1 N, f ((n : ℝ) / X) *
            (if a * d ∣ n then (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0)) =
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n => a * d ∣ n),
            f ((n : ℝ) / X) * ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ)) by
          rw [Finset.sum_filter]
          exact Finset.sum_congr rfl fun n _ => by split_ifs <;> ring,
        show (Finset.Icc 1 N).filter (fun n => a * d ∣ n) =
          (Finset.Icc 1 (N / (a * d))).image (fun k => k * (a * d)) by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]; constructor
        · rintro ⟨⟨hn1, hnN⟩, ⟨k, rfl⟩⟩
          refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le had_pos).mpr (by linarith)⟩, by ring⟩
          by_contra h0; push Not at h0
          have hk0 : k = 0 := Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp h0).le
          subst hk0; simp at hn1
        · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hk1 had_pos, (Nat.le_div_iff_mul_le had_pos).mp hkN |> fun h => by linarith⟩,
            dvd_mul_left _ _⟩,
        Finset.sum_image (fun _ _ _ _ h => mul_right_cancel₀ had_pos.ne' h), hdiv_eq]
      exact Finset.sum_congr rfl fun k _ => by
        rw [show ((k * (a * d) : ℕ) : ℝ) / X = (k : ℝ) * ((a : ℝ) * (d : ℝ) / X) by push_cast; ring]; ring
    calc ∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H, _
        = ∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Icc 1 N,
            f ((n : ℝ) / X) * (if a * d ∣ n then (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0) :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun d hd => hstep1 a ha d hd
      _ = ∑ n ∈ Finset.Icc 1 N, ∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
            f ((n : ℝ) / X) * (if a * d ∣ n then (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0) := by
          calc _ = ∑ a ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 H,
                    f ((n : ℝ) / X) * (if a * d ∣ n then (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0) :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun n _ => by
          have h1 : ∀ a ∈ Finset.Icc 1 H,
              ∑ d ∈ Finset.Icc 1 H,
                f ((n : ℝ) / X) * (if a * d ∣ n then (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0) =
              f ((n : ℝ) / X) * ∑ d ∈ Finset.Icc 1 H,
                (if a * d ∣ n then (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius d : ℝ) else 0) :=
            fun _ _ => (Finset.mul_sum _ _ _).symm
          rw [Finset.sum_congr rfl h1, ← Finset.mul_sum]; congr 1
          rw [Int.cast_sum]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [Int.cast_sum]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  -- Core Möbius convolution identity for every n ∈ (H, b_* X]:
  -- ∑_{a,d ≤ H, ad ∣ n} μ(a) μ(d) = -μ(n)
  have hinner_mu : ∀ n : ℕ, H < n → n ≤ N →
      (∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
        if a * d ∣ n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius d else 0) =
      -ArithmeticFunction.moebius n := by
    intro n hHn hnN
    have hn_pos : 0 < n := by omega
    have hmu_sum : ∀ m : ℕ, m ≠ 0 →
        ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = if m = 1 then (1 : ℤ) else 0 := fun m hm => by
      have h := congrArg (fun g : ArithmeticFunction ℤ => g m) ArithmeticFunction.moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
      rw [show (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) =
          ∑ x ∈ m.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 * (ArithmeticFunction.zeta x.2 : ℤ) from by
        rw [Nat.sum_divisorsAntidiagonal (f := fun d q => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta q : ℤ))]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hq0 : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.mem_divisors.mp hd).1)
          (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm))).ne'
        simp [ArithmeticFunction.zeta_apply, hq0]]
      exact h
    -- Complete sum over all a, d with a*d ∣ n equals μ(n)
    have hfull : ∑ a ∈ n.divisors, ∑ d ∈ (n / a).divisors,
        ArithmeticFunction.moebius a * ArithmeticFunction.moebius d = ArithmeticFunction.moebius n := by
      have : ∀ a ∈ n.divisors, ∑ d ∈ (n / a).divisors,
          ArithmeticFunction.moebius a * ArithmeticFunction.moebius d =
          if a = n then ArithmeticFunction.moebius n else 0 := fun a ha => by
        rw [← Finset.mul_sum, hmu_sum (n / a)
          (Nat.div_pos (Nat.le_of_dvd hn_pos (Nat.mem_divisors.mp ha).1)
            (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp ha).1 hn_pos)).ne']
        by_cases han : a = n
        · subst han; simp [Nat.div_self hn_pos]
        · have hne1 : n / a ≠ 1 := fun h1 => han (by
            have := Nat.mul_div_cancel' (Nat.mem_divisors.mp ha).1; rw [h1, mul_one] at this; exact this)
          simp [han, hne1]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' n.divisors n]
      simp [Nat.mem_divisors.mpr ⟨dvd_rfl, hn_pos.ne'⟩]
    -- Note: if a ∣ n and d ∣ (n/a), we cannot have both a > H and d > H (else a*d ≥ (H+1)^2 > b_* X ≥ n!)
    have hH2_gt : n < (H + 1) * (H + 1) := by
      have h1 : √(bStarInf * X) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (n : ℝ) ≤ bStarInf * X := (by exact_mod_cast hnN : (n : ℝ) ≤ (N : ℝ)).trans
        (Nat.floor_le (mul_pos bStarInf_pos hX0).le)
      have h3 : bStarInf * X < ((H : ℝ) + 1) ^ 2 := by
        rw [← Real.sq_sqrt (mul_pos bStarInf_pos hX0).le]
        nlinarith [Real.sqrt_nonneg (bStarInf * X)]
      have h4 : (n : ℝ) < (((H + 1) * (H + 1) : ℕ) : ℝ) := by push_cast; nlinarith
      exact_mod_cast h4
    -- Split hfull by (a ≤ H) vs (a > H), and within (a ≤ H) by (d ≤ H) vs (d > H)
    have hsplit : ∑ a ∈ n.divisors, ∑ d ∈ (n / a).divisors,
          ArithmeticFunction.moebius a * ArithmeticFunction.moebius d =
        (∑ a ∈ n.divisors.filter (· ≤ H), ∑ d ∈ (n / a).divisors.filter (· ≤ H),
          ArithmeticFunction.moebius a * ArithmeticFunction.moebius d) +
        (∑ a ∈ n.divisors.filter (· ≤ H), ∑ d ∈ (n / a).divisors.filter (H < ·),
          ArithmeticFunction.moebius a * ArithmeticFunction.moebius d) +
        (∑ a ∈ n.divisors.filter (H < ·), ∑ d ∈ (n / a).divisors,
          ArithmeticFunction.moebius a * ArithmeticFunction.moebius d) := by
      have hs1 := Finset.sum_filter_add_sum_filter_not n.divisors (· ≤ H)
        (fun a => ∑ d ∈ (n / a).divisors, ArithmeticFunction.moebius a * ArithmeticFunction.moebius d)
      have hnot : n.divisors.filter (fun a => ¬ a ≤ H) = n.divisors.filter (H < ·) := by
        ext a; simp [not_le]
      rw [← hs1, hnot]; congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hs2 := Finset.sum_filter_add_sum_filter_not (n / a).divisors (· ≤ H)
        (fun d => ArithmeticFunction.moebius a * ArithmeticFunction.moebius d)
      have hnot2 : (n / a).divisors.filter (fun d => ¬ d ≤ H) = (n / a).divisors.filter (H < ·) := by
        ext d; simp [not_le]
      rw [← hs2, hnot2]
    have hT3 : ∑ a ∈ n.divisors.filter (H < ·), ∑ d ∈ (n / a).divisors,
        ArithmeticFunction.moebius a * ArithmeticFunction.moebius d = ArithmeticFunction.moebius n := by
      have : ∀ a ∈ n.divisors.filter (H < ·), ∑ d ∈ (n / a).divisors,
          ArithmeticFunction.moebius a * ArithmeticFunction.moebius d =
          if a = n then ArithmeticFunction.moebius n else 0 := fun a ha => by
        have hda := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
        rw [← Finset.mul_sum, hmu_sum (n / a)
          (Nat.div_pos (Nat.le_of_dvd hn_pos hda) (Nat.pos_of_dvd_of_pos hda hn_pos)).ne']
        by_cases han : a = n
        · subst han; simp [Nat.div_self hn_pos]
        · have hne1 : n / a ≠ 1 := fun h1 => han (by
            have := Nat.mul_div_cancel' hda; rw [h1, mul_one] at this; exact this)
          simp [han, hne1]
      rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' _ n]
      simp [Nat.mem_divisors.mpr ⟨dvd_rfl, hn_pos.ne'⟩, hHn]
    -- T2 = T3 by swapping (a, d) ↦ (d, a), since d > H forces a ≤ H!
    have hT2_eq_T3 : ∑ a ∈ n.divisors.filter (· ≤ H), ∑ d ∈ (n / a).divisors.filter (H < ·),
          ArithmeticFunction.moebius a * ArithmeticFunction.moebius d =
        ∑ d ∈ n.divisors.filter (H < ·), ∑ a ∈ (n / d).divisors,
          ArithmeticFunction.moebius d * ArithmeticFunction.moebius a := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
      · rintro ⟨a, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp ⊢
        have had : a * d ∣ n := by
          have := mul_dvd_mul_left a hp.2.1.1; rwa [Nat.mul_div_cancel' hp.1.1.1] at this
        have hdn : d ∣ n := dvd_trans (dvd_mul_left d a) had
        refine ⟨⟨⟨hdn, hn_pos.ne'⟩, hp.2.2⟩, ⟨(Nat.dvd_div_iff_mul_dvd hdn).mpr (by rw [mul_comm]; exact had),
          (Nat.div_pos (Nat.le_of_dvd hn_pos hdn) (by omega)).ne'⟩⟩
      · rintro ⟨a1, d1⟩ _ ⟨a2, d2⟩ _ h; simp only [Sigma.mk.inj_iff, heq_eq_eq] at h; exact Sigma.ext h.2 (heq_of_eq h.1)
      · rintro ⟨d, a⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hp
        have hda : d * a ∣ n := by
          have := mul_dvd_mul_left d hp.2.1; rwa [Nat.mul_div_cancel' hp.1.1.1] at this
        have had : a * d ∣ n := by rw [mul_comm]; exact hda
        have han : a ∣ n := dvd_trans (dvd_mul_right a d) had
        have ha_le : a ≤ H := by
          by_contra hgt; push Not at hgt
          have : (H + 1) * (H + 1) ≤ n :=
            (Nat.mul_le_mul (by omega : H + 1 ≤ d) (by omega : H + 1 ≤ a)).trans (Nat.le_of_dvd hn_pos hda)
          omega
        refine ⟨⟨a, d⟩, ?_, rfl⟩
        simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨⟨han, hn_pos.ne'⟩, ha_le⟩,
          ⟨(Nat.dvd_div_iff_mul_dvd han).mpr had,
            (Nat.div_pos (Nat.le_of_dvd hn_pos han) (Nat.pos_of_dvd_of_pos han hn_pos)).ne'⟩, hp.1.2⟩
      · rintro ⟨a, d⟩ _; ring
    have hT1_eq : (∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H,
          if a * d ∣ n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius d else 0) =
        ∑ a ∈ n.divisors.filter (· ≤ H), ∑ d ∈ (n / a).divisors.filter (· ≤ H),
          ArithmeticFunction.moebius a * ArithmeticFunction.moebius d := by
      have h1 : ∀ a ∈ Finset.Icc 1 H, (∑ d ∈ Finset.Icc 1 H,
          if a * d ∣ n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius d else 0) =
          if a ∣ n then ∑ d ∈ (n / a).divisors.filter (· ≤ H),
            ArithmeticFunction.moebius a * ArithmeticFunction.moebius d else 0 := fun a ha => by
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        split_ifs with han
        · rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]; constructor
          · rintro ⟨⟨_, hdH⟩, had⟩
            exact ⟨⟨(Nat.dvd_div_iff_mul_dvd han).mpr had,
              (Nat.div_pos (Nat.le_of_dvd hn_pos han) (by omega)).ne'⟩, hdH⟩
          · rintro ⟨⟨hdq, _⟩, hdH⟩
            refine ⟨⟨Nat.pos_of_dvd_of_pos hdq (Nat.div_pos (Nat.le_of_dvd hn_pos han) (by omega)), hdH⟩, ?_⟩
            have := mul_dvd_mul_left a hdq; rwa [Nat.mul_div_cancel' han] at this
        · refine Finset.sum_eq_zero fun d _ => ?_
          rw [ite_eq_right (fun had => han (dvd_trans (dvd_mul_right a d) had))]
      rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext a; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]; constructor
      · rintro ⟨⟨_, haH⟩, han⟩; exact ⟨⟨han, hn_pos.ne'⟩, haH⟩
      · rintro ⟨⟨han, _⟩, haH⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos han hn_pos, haH⟩, han⟩
    rw [hT1_eq]; linarith
  rw [hLHS, hRHS, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
  by_cases hlo : (n : ℝ) ≤ aStarInf * X
  · rw [hsupp _ (Or.inl ((div_le_iff₀ hX0).mpr hlo))]; ring
  · push Not at hlo
    have hHn : H < n := by exact_mod_cast (hH_lt_aX.trans hlo)
    rw [hinner_mu n hHn hnN]; push_cast; ring

/-! ### 5. Concrete Cubic B-Spline Instantiation (`phiD1` from Revision 8) -/

/-- `phiD1` is the derivative of `phiOf (fun x => bspline3 (x / (2 * delta)) / (2 * delta))`. -/
theorem phiSmoothC_eq_phiOf :
    phiSmoothC = phiOf (fun x : ℝ => bspline3 (x / (2 * delta)) / (2 * delta)) := by
  ext v; rfl

theorem bspline_psi_cont : Continuous (fun x : ℝ => bspline3 (x / (2 * delta)) / (2 * delta)) :=
  (bspline3_continuous.comp (continuous_id.div_const _)).div_const _

theorem bspline_psi_even (x : ℝ) :
    bspline3 ((-x) / (2 * delta)) / (2 * delta) = bspline3 (x / (2 * delta)) / (2 * delta) := by
  rw [neg_div, bspline3_even]

theorem bspline_psi_supp {x : ℝ} (hx : ell / 2 ≤ |x|) :
    bspline3 (x / (2 * delta)) / (2 * delta) = 0 := by
  have hd : 0 < delta := delta_pos
  have habs : 2 ≤ |x / (2 * delta)| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 2 * delta), le_div_iff₀ (by linarith)]
    have : 4 * delta = ell / 2 := by unfold delta; ring
    linarith
  have hge2 : ∀ u : ℝ, 2 ≤ |u| → bspline3 u = 0 := fun u hu => by
    rcases lt_or_eq_of_le hu with hgt | heq
    · exact bspline3_eq_zero_of_gt_two hgt
    · have ht : Tendsto (fun n : ℕ => |u| + 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds |u|) := by
        have := (tendsto_const_nhds (x := |u|)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
        simpa [one_div] using this
      have h0 : bspline3 |u| = 0 := tendsto_nhds_unique
        (bspline3_continuous.continuousAt.tendsto.comp ht)
        (tendsto_const_nhds.congr fun n => (bspline3_eq_zero_of_gt_two (by
          dsimp only; have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          rw [abs_of_pos (by linarith)]; linarith)).symm)
      rcases le_or_gt 0 u with hu0 | hu0
      · rwa [abs_of_nonneg hu0] at h0
      · rw [abs_of_neg hu0, bspline3_even] at h0; exact h0
  rw [hge2 _ habs, zero_div]

theorem bspline_psi_int :
    ∫ x in (-(ell / 2))..(ell / 2), bspline3 (x / (2 * delta)) / (2 * delta) = 1 := by
  have hd : 0 < delta := delta_pos
  have h4d : ell / 2 = 4 * delta := by unfold delta; ring
  rw [h4d, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_div (f := bspline3) (by linarith : (2 * delta : ℝ) ≠ 0),
    show -(4 * delta) / (2 * delta) = -2 by field_simp [hd.ne']; ring,
    show 4 * delta / (2 * delta) = 2 by field_simp [hd.ne']; ring]
  have h1 : ∫ u in (-2 : ℝ)..2, bspline3 u = 1 := by
    rw [← integral_bspline3_eq_one, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
      MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Icc)]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      apply bspline3_eq_zero_of_gt_two
      simp only [Set.mem_Icc, not_and_or, not_le] at hu
      rcases hu with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h2
  rw [h1, smul_eq_mul]; field_simp [hd.ne']

theorem SBspline_continuousOn_and_bound :
    ContinuousOn (SOf phiD1) (Ioc 0 bStarInf) ∧
    ∀ v ∈ Ioc (0 : ℝ) bStarInf, |SOf phiD1 v| ≤ analyticCw * bStarInf ^ 2 := by
  have hf_supp : ∀ u : ℝ, (u ≤ aStarInf ∨ bStarInf ≤ u) → phiD1 u = 0 := fun u hu => by
    rw [aStarInf_eq_aStar, bStarInf_eq_knot4] at hu
    exact phiD1_eq_zero_of_outside hu
  refine ⟨?_, ?_⟩
  · intro v hv
    have hpos : 0 < v / 2 := by linarith [hv.1]
    set K : ℕ := ⌊bStarInf / (v / 2)⌋₊
    have heq : ∀ w ∈ Ioi (v / 2), SOf phiD1 w = ∑ k ∈ Finset.Icc 1 K, phiD1 ((k : ℝ) * w) := by
      intro w hw
      rw [SOf_eq_sum_pos phiD1 hf_supp (lt_trans hpos hw)]
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.floor_mono
        (div_le_div_of_nonneg_left bStarInf_pos.le hpos hw.le))) fun k hk hnot => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hgt : ⌊bStarInf / w⌋₊ < k := by
        by_contra hle; push Not at hle; exact hnot (Finset.mem_Icc.mpr ⟨hk1, hle⟩)
      exact hf_supp _ (Or.inr ((div_lt_iff₀ (lt_trans hpos hw)).mp
        ((Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt))).le)
    have hcontK : Continuous (fun w : ℝ => ∑ k ∈ Finset.Icc 1 K, phiD1 ((k : ℝ) * w)) :=
      continuous_finsetSum _ fun k _ => phiD1_continuous.comp (continuous_const.mul continuous_id)
    exact (hcontK.continuousAt.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (show v / 2 < v by linarith [hv.1]))
      fun w hw => (heq w hw).symm)).continuousWithinAt
  · intro v hv
    have hId : SOf phiD1 v = -(∫ u in eA..eC, phiD2 u * GreenV7.Curvature.kDeriv (u * v⁻¹ / (1 : ℕ))) := by
      have h1 := GreenV8.SmallDiv.channel_integral_eq_neg_sum phiD1_hasDerivAt phiD2_continuous
        (phiD1_eq_zero_outside_A11 (Or.inl le_rfl))
        (phiD1_eq_zero_outside_A11 (Or.inr le_rfl))
        phiD1_integral_zero (X := v⁻¹) (inv_pos.mpr hv.1) (d := 1) le_rfl
      rw [h1, neg_neg]
      have hS_eq : SOf phiD1 v = ∑ k ∈ Finset.Ico ⌈eA * v⁻¹ / (1 : ℕ)⌉₊ ⌈eC * v⁻¹ / (1 : ℕ)⌉₊, phiD1 ((k : ℝ) * v) := by
        rw [SOf_eq_sum_pos phiD1 hf_supp hv.1]
        have hAC_supp := support_strictly_inside_A11
        refine Finset.sum_bij_ne_zero (fun k _ _ => k) ?_ (fun _ _ _ _ _ _ h => h) ?_ (fun _ _ _ => rfl)
        · intro k _ hne
          simp only [Finset.mem_Ico, Nat.cast_one, div_one]
          have hlo : aStarInf < (k : ℝ) * v := by
            by_contra hc; push Not at hc; exact hne (hf_supp _ (Or.inl hc))
          have hhi : (k : ℝ) * v < bStarInf := by
            by_contra hc; push Not at hc; exact hne (hf_supp _ (Or.inr hc))
          have hAe : eA < aStarInf := by rw [aStarInf_eq_aStar]; exact hAC_supp.1
          have hbC : bStarInf < eC := by rw [bStarInf_eq_knot4]; exact hAC_supp.2.2
          constructor
          · refine Nat.ceil_le.mpr ?_
            have := lt_trans hAe hlo
            calc eA * v⁻¹ ≤ ((k : ℝ) * v) * v⁻¹ := (mul_lt_mul_of_pos_right this (inv_pos.mpr hv.1)).le
              _ = (k : ℝ) := by field_simp [hv.1.ne']
          · refine Nat.lt_ceil.mpr ?_
            have := lt_trans hhi hbC
            calc (k : ℝ) = ((k : ℝ) * v) * v⁻¹ := by field_simp [hv.1.ne']
              _ < eC * v⁻¹ := mul_lt_mul_of_pos_right this (inv_pos.mpr hv.1)
        · intro k _ hne
          have hlo : aStarInf < (k : ℝ) * v := by
            by_contra hc; push Not at hc; exact hne (hf_supp _ (Or.inl hc))
          have hhi : (k : ℝ) * v < bStarInf := by
            by_contra hc; push Not at hc; exact hne (hf_supp _ (Or.inr hc))
          have hk1 : 1 ≤ k := by
            by_contra h0; push Not at h0
            have : k = 0 := by omega
            subst this; simp at hlo; linarith [aStarInf_pos]
          refine ⟨k, Finset.mem_Icc.mpr ⟨hk1, Nat.le_floor ((le_div_iff₀ hv.1).mpr hhi.le)⟩, hne, rfl⟩
      rw [hS_eq]
      exact Finset.sum_congr rfl fun k _ => by push_cast; rw [mul_one, div_inv_eq_mul]
    have hbd := abs_channel_integral_bspline_le_sq (X := v⁻¹) (inv_pos.mpr hv.1) (d := 1) le_rfl
    rw [hId, abs_neg]
    calc _ ≤ analyticCw * ((1 : ℕ) / v⁻¹) ^ 2 := hbd
      _ = analyticCw * v ^ 2 := by push_cast; field_simp [hv.1.ne']
      _ ≤ analyticCw * bStarInf ^ 2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hv.1.le hv.2 2) analyticCw_pos.le

theorem moment0_SBspline_eq_neg_one : ∫ v in (0 : ℝ)..bStarInf, SOf phiD1 v = -1 :=
  moment0_SOf_eq_neg_one bspline_psi_cont (fun _ hx => bspline_psi_supp hx) bspline_psi_int
    (by rw [← phiSmoothC_eq_phiOf]; exact phiSmoothC_hasDerivAt) phiD1_continuous
    SBspline_continuousOn_and_bound.1 (mul_nonneg analyticCw_pos.le (sq_nonneg _))
    SBspline_continuousOn_and_bound.2

theorem moment1_SBspline_eq_neg_gamma_sub_log_B :
    ∫ v in (0 : ℝ)..bStarInf, SOf phiD1 v * Real.log v = -Real.eulerMascheroniConstant - Real.log eB :=
  moment1_SOf_eq_neg_gamma_sub_log_B bspline_psi_cont bspline_psi_even (fun _ hx => bspline_psi_supp hx)
    bspline_psi_int (by rw [← phiSmoothC_eq_phiOf]; exact phiSmoothC_hasDerivAt) phiD1_continuous
    SBspline_continuousOn_and_bound.1 (mul_nonneg analyticCw_pos.le (sq_nonneg _))
    SBspline_continuousOn_and_bound.2

theorem hankel_double_integral_SBspline :
    ∫ x in (0 : ℝ)..√bStarInf, ∫ y in (0 : ℝ)..√bStarInf, SOf phiD1 (x * y) = hankelLimit :=
  hankel_double_integral_eq
    (fun u hu => by rw [aStarInf_eq_aStar, bStarInf_eq_knot4] at hu; exact phiD1_eq_zero_of_outside hu)
    SBspline_continuousOn_and_bound.1 (mul_nonneg analyticCw_pos.le (sq_nonneg _))
    SBspline_continuousOn_and_bound.2 moment0_SBspline_eq_neg_one moment1_SBspline_eq_neg_gamma_sub_log_B

end GreenV9.HankelMoments
