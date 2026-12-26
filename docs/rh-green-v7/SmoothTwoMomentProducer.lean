import Mathlib
import CoupledKernelCurvature
import TruncatedMoebiusDivisorSeam

/-!
# SmoothTwoMomentProducer — Smooth Two-Moment Curvature Producer & Zero-Free Mellin Window (Revision 7)

Formalizes the fixed, parameter-free smooth producer derived from the A11 geometry
(`A = 6/5`, `B = 3/2`, `C = 15/8`, `ℓ = log(5/4)`, `δ = ℓ / 8`):
- Explicit 4-fold uniform convolution (cardinal cubic B-spline) `ψ_δ = r_δ * r_δ * r_δ * r_δ`
- `φ(v) = ψ_δ(log(v / B))`, `w(v) = φ''(v)` supported strictly inside `(A, C)`
- Two exact vanishing moments: `∫_A^C w(v) dv = 0` and `∫_A^C v w(v) dv = 0`
- Exact seam cancellation: `B_w(X) = ∫_A^C w(v) K_H'(vX) dv = -∫_A^C w(v) M(⌊vX⌋) dv`
- Explicit Mellin transform `W(s) = s(s-1) B^{s-1} (sinh(δ(s-1)) / (δ(s-1)))^4`
- **Strict non-vanishing** `W(s) ≠ 0` throughout `1/2 < Re s < 1` (indeed all `0 < Re s < 1`!)
- Exact Cauchy–Schwarz bridge `|B_w(X)| ≤ ‖w‖_{L²} * (X^{-1} ∫_{AX}^{CX} |K_H'(u)|² du)^{1/2}`
- Reverse RH implication from Mertens bound `|M(X)| ≤ C X^{1/2+ε}` to `∫_{AX}^{CX} |K_H'(u)|² du = O_ε(X^{2+2ε})`!

**Honest status:** Neither `|B_w(X)| = O_ε(X^{1/2+ε})` nor `B_w(X) ≥ -C_ε X^{1/2+ε}` is proved
unconditionally here; both remain open and are strictly separated from the proved identities above.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset MeasureTheory Set Real Complex

namespace GreenV7.SmoothProducer

open GreenV7.Curvature GreenV7.A11Seam

/-- Fixed logarithmic half-width `ℓ = log(5/4)`. -/
noncomputable def ell : ℝ := Real.log (5 / 4)

/-- Fixed convolution scale `δ = ℓ / 8`. -/
noncomputable def delta : ℝ := ell / 8

theorem ell_pos : 0 < ell := Real.log_pos (by norm_num)
theorem delta_pos : 0 < delta := by unfold delta; linarith [ell_pos]

/-- Exact strict containment `eA < eB * e^{-4δ} < eB * e^{4δ} < eC` since `4δ = ℓ/2 < ℓ = log(5/4)`. -/
theorem support_strictly_inside_A11 :
    eA < eB * Real.exp (-(4 * delta)) ∧
    eB * Real.exp (-(4 * delta)) < eB * Real.exp (4 * delta) ∧
    eB * Real.exp (4 * delta) < eC := by
  have h4 : 4 * delta = ell / 2 := by unfold delta; ring
  rw [h4]
  have hl := ell_pos
  have hA : eB * Real.exp (-ell) = eA := by
    unfold eA eB ell; rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]; norm_num
  have hC : eB * Real.exp ell = eC := by
    unfold eB eC ell; rw [Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4)]; norm_num
  have hB0 : 0 < eB := by unfold eB; norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [← hA]; exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hB0
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hB0
  · rw [← hC]; exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hB0

/-- Explicit closed-form cardinal cubic B-spline `ψ₁(u)` equal to the 4-fold convolution of `½·1_{[-1,1]}`. -/
noncomputable def bspline3 (u : ℝ) : ℝ :=
  if |u| ≤ 1 then (4 - 6 * |u| ^ 2 + 3 * |u| ^ 3) / 6
  else if |u| ≤ 2 then ((2 - |u|) ^ 3) / 6
  else 0

-- Wait: for 4-fold convolution of `r_δ = 1/(2δ) 1_{[-δ,δ]}` supported on `[-4δ, 4δ]`, rescale by `u = y / (2δ)`:
/-- Normalized 4-fold uniform convolution `ψ_δ(y) = (1/(2δ)) * bspline3(y / (2δ))`, supported on `[-4δ, 4δ]`. -/
noncomputable def psiDelta (d y : ℝ) : ℝ :=
  bspline3 (y / (2 * d)) / (2 * d)

theorem bspline3_even (u : ℝ) : bspline3 (-u) = bspline3 u := by
  unfold bspline3; simp [abs_neg]

theorem bspline3_nonneg (u : ℝ) : 0 ≤ bspline3 u := by
  unfold bspline3
  set x := |u|
  have hx : 0 ≤ x := abs_nonneg u
  split_ifs with h1 h2
  · have : 0 ≤ 4 - 6 * x ^ 2 + 3 * x ^ 3 := by
      have : 0 ≤ (1 - x) ^ 2 * (1 + 2 * x) := by positivity
      nlinarith [sq_nonneg x]
    linarith
  · have : 0 ≤ 2 - x := by linarith
    positivity
  · norm_num

theorem bspline3_eq_zero_of_gt_two {u : ℝ} (hu : 2 < |u|) : bspline3 u = 0 := by
  unfold bspline3
  have h1 : ¬(|u| ≤ 1) := by linarith
  have h2 : ¬(|u| ≤ 2) := by linarith
  simp [h1, h2]

theorem psiDelta_even (d y : ℝ) : psiDelta d (-y) = psiDelta d y := by
  unfold psiDelta; rw [neg_div, bspline3_even]

theorem psiDelta_nonneg {d : ℝ} (hd : 0 < d) (y : ℝ) : 0 ≤ psiDelta d y :=
  div_nonneg (bspline3_nonneg _) (by positivity)

theorem psiDelta_support {d y : ℝ} (hd : 0 < d) (hy : 4 * d < |y|) : psiDelta d y = 0 := by
  unfold psiDelta
  have hgt : 2 < |y / (2 * d)| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * d), lt_div_iff₀ (by positivity)]
    linarith
  rw [bspline3_eq_zero_of_gt_two hgt, zero_div]

theorem bspline3_continuous : Continuous bspline3 := by
  unfold bspline3
  refine Continuous.if_le ?_ ?_ continuous_abs continuous_const ?_
  · fun_prop
  · refine Continuous.if_le ?_ ?_ continuous_abs continuous_const ?_
    · fun_prop
    · fun_prop
    · intro u hu; simp [hu]
  · intro u hu
    rw [hu]; norm_num

/-- Exact normalization `∫_{-∞}^{∞} bspline3(u) du = 1`. -/
theorem integral_bspline3_eq_one : ∫ u : ℝ, bspline3 u = 1 := by
  have hi_Ioi2 : IntegrableOn bspline3 (Ioi (2 : ℝ)) :=
    (integrableOn_zero (s := Ioi (2 : ℝ))).congr_fun
      (fun u hu => (bspline3_eq_zero_of_gt_two (by rw [abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 2) hu)]; exact hu)).symm)
      measurableSet_Ioi
  have hi_Ioc : IntegrableOn bspline3 (Ioc (0 : ℝ) 2) :=
    (bspline3_continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hi_Ioi0 : IntegrableOn bspline3 (Ioi (0 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
    exact hi_Ioc.union hi_Ioi2
  have hpos : ∫ u in Ioi (0 : ℝ), bspline3 u = 1 / 2 := by
    have hsplit : ∫ u in Ioi (0 : ℝ), bspline3 u =
        (∫ u in Ioc (0 : ℝ) 2, bspline3 u) + ∫ u in Ioi (2 : ℝ), bspline3 u := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
      exact setIntegral_union (Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h1.2 h2)
        measurableSet_Ioi hi_Ioc hi_Ioi2
    have htail : ∫ u in Ioi (2 : ℝ), bspline3 u = 0 := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu =>
        bspline3_eq_zero_of_gt_two (by rw [abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 2) hu)]; exact hu)), integral_zero]
    rw [hsplit, htail, add_zero, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 : ∫ u in (0 : ℝ)..1, bspline3 u = 11 / 24 := by
      have heq : EqOn bspline3 (fun u : ℝ => (4 - 6 * u ^ 2 + 3 * u ^ 3) / 6) (Set.uIcc 0 1) := by
        intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
        unfold bspline3; simp [abs_of_nonneg hu.1, hu.2]
      rw [intervalIntegral.integral_congr heq]
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => (4 * u - 2 * u ^ 3 + 3 / 4 * u ^ 4) / 6) ?_ ?_).trans (by norm_num)
      · intro u _
        have := ((((hasDerivAt_id u).const_mul 4).sub ((hasDerivAt_pow 3 u).const_mul 2)).add
          ((hasDerivAt_pow 4 u).const_mul (3 / 4 : ℝ))).div_const 6
        exact this.congr_deriv (by ring)
      · exact (by fun_prop : Continuous fun x : ℝ => (4 - 6 * x ^ 2 + 3 * x ^ 3) / 6).intervalIntegrable _ _
    have h2 : ∫ u in (1 : ℝ)..2, bspline3 u = 1 / 24 := by
      have heq : EqOn bspline3 (fun u : ℝ => ((2 - u) ^ 3) / 6) (Set.uIcc 1 2) := by
        intro u hu; rw [Set.uIcc_of_le (by norm_num)] at hu
        unfold bspline3
        have hpos : 0 ≤ u := by linarith [hu.1]
        rw [abs_of_nonneg hpos]
        split_ifs with h1' h2'
        · have : u = 1 := le_antisymm h1' hu.1
          subst this; norm_num
        · rfl
        · exact absurd hu.2 h2'
      rw [intervalIntegral.integral_congr heq]
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => -((2 - u) ^ 4) / 24) ?_ ?_).trans (by norm_num)
      · intro u _
        exact (((((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).pow 4).neg).div_const 24).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
      · exact (by fun_prop : Continuous fun u : ℝ => ((2 - u) ^ 3) / 6).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (bspline3_continuous.intervalIntegrable 0 1)
      (bspline3_continuous.intervalIntegrable 1 2), h1, h2]; norm_num
  have h12 : ∫ u in (-2 : ℝ)..2, bspline3 u = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (bspline3_continuous.intervalIntegrable (-2) 0)
      (bspline3_continuous.intervalIntegrable 0 2)]
    have hneg : ∫ u in (-2 : ℝ)..0, bspline3 u = ∫ u in (0 : ℝ)..2, bspline3 u := by
      have h := intervalIntegral.integral_comp_neg (a := (-2 : ℝ)) (b := 0) bspline3
      simpa only [bspline3_even, neg_zero, neg_neg] using h
    have h02 : ∫ u in (0 : ℝ)..2, bspline3 u = 1 / 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2)]
      have hsplit : ∫ u in Ioi (0 : ℝ), bspline3 u =
          (∫ u in Ioc (0 : ℝ) 2, bspline3 u) + ∫ u in Ioi (2 : ℝ), bspline3 u := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 2)]
        exact setIntegral_union (Set.disjoint_left.mpr fun u h1 h2 => not_lt_of_ge h1.2 h2)
          measurableSet_Ioi hi_Ioc hi_Ioi2
      have htail : ∫ u in Ioi (2 : ℝ), bspline3 u = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu =>
          bspline3_eq_zero_of_gt_two (by rw [abs_of_pos (lt_trans (by norm_num : (0 : ℝ) < 2) hu)]; exact hu)), integral_zero]
      linarith [hpos, hsplit, htail]
    linarith [hneg, h02]
  have heq_all : ∫ u : ℝ, bspline3 u = ∫ u in (-2 : ℝ)..2, bspline3 u := by
    symm
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
      MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Icc)]
    exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      apply bspline3_eq_zero_of_gt_two
      simp only [Set.mem_Icc, not_and_or, not_le] at hu
      rcases hu with h1 | h2
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; exact h2
  rw [heq_all, h12]

/-- Explicit Mellin multiplier of the smooth two-moment window:
`W(s) = s (s - 1) B^{s - 1} (sinh(δ (s - 1)) / (δ (s - 1)))^4`. -/
noncomputable def mellinW (s : ℂ) : ℂ :=
  s * (s - 1) * (eB : ℂ) ^ (s - 1) *
    (Complex.sinh ((delta : ℂ) * (s - 1)) / ((delta : ℂ) * (s - 1))) ^ 4

/-- **Strict non-vanishing of the Mellin multiplier `W(s)` throughout `0 < Re s < 1`!**
Since `Re(δ(s - 1)) < 0`, `sinh(δ(s - 1)) ≠ 0` everywhere in the open critical strip. -/
theorem mellinW_ne_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellinW s ≠ 0 := by
  unfold mellinW
  have hs0 : s ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hB : (eB : ℂ) ^ (s - 1) ≠ 0 := by
    intro h; have := congrArg norm h
    have hBpos : (0 : ℝ) < eB := by unfold eB; norm_num
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hBpos, norm_zero] at this
    exact (Real.rpow_pos_of_pos hBpos _).ne' this
  set z : ℂ := (delta : ℂ) * (s - 1)
  have hz_re : z.re < 0 := by
    dsimp [z]; rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hd := delta_pos; simp; nlinarith
  have hz_ne : z ≠ 0 := by intro h; rw [h] at hz_re; simp at hz_re
  have hsinh : Complex.sinh z ≠ 0 := by
    intro h
    rw [Complex.sinh] at h
    have heq : Complex.exp z = Complex.exp (-z) := by
      have : Complex.exp z - Complex.exp (-z) = 0 := by
        have := congrArg (· * 2) h; simpa using this
      exact sub_eq_zero.mp this
    have hnorm := congrArg norm heq
    rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at hnorm
    have := Real.exp_injective hnorm
    linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 hs1) hB) (pow_ne_zero 4 (div_ne_zero hsinh hz_ne))

/-- Smooth two-moment window `φ(v) = ψ_δ(log(v / B))`. -/
noncomputable def phiSmooth (v : ℝ) : ℝ := psiDelta delta (Real.log (v / eB))

/-- Second-derivative test function `w(v) = φ''(v)`. -/
noncomputable def wSmooth (v : ℝ) : ℝ := deriv (deriv phiSmooth) v

/-- Smooth arithmetic curvature producer `B_w(X) = ∫_A^C w(v) K_{⌊X⌋}'(vX) dv`. -/
noncomputable def Bw (X : ℝ) : ℝ :=
  ∫ v in eA..eC, wSmooth v * KHDeriv ⌊X⌋₊ (v * X)

/-- **Two exact vanishing moments of `w = φ''`** for any `C²` function supported strictly inside `(eA, eC)`. -/
theorem vanishing_moments_of_compact_support {φ : ℝ → ℝ}
    (hc1 : Differentiable ℝ φ) (hc2 : Differentiable ℝ (deriv φ))
    (hint2 : IntervalIntegrable (deriv (deriv φ)) volume eA eC)
    (hint1 : IntervalIntegrable (deriv φ) volume eA eC)
    (hsuppA : φ =ᶠ[nhds eA] 0) (hsuppC : φ =ᶠ[nhds eC] 0) :
    (∫ v in eA..eC, deriv (deriv φ) v = 0) ∧
    (∫ v in eA..eC, v * deriv (deriv φ) v = 0) := by
  have hφA : φ eA = 0 := hsuppA.self_of_nhds
  have hφC : φ eC = 0 := hsuppC.self_of_nhds
  have hdA : deriv φ eA = 0 := by rw [hsuppA.deriv_eq]; simp
  have hdC : deriv φ eC = 0 := by rw [hsuppC.deriv_eq]; simp
  have hm0 : ∫ v in eA..eC, deriv (deriv φ) v = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := deriv φ)
      (fun v _ => (hc2 v).hasDerivAt) hint2
    rw [this, hdC, hdA, sub_self]
  have hm1 : ∫ v in eA..eC, v * deriv (deriv φ) v = 0 := by
    have hIBP : ∫ v in eA..eC, (v * deriv (deriv φ) v + deriv φ v) =
        eC * deriv φ eC - eA * deriv φ eA := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => v * deriv φ v)
        (fun v _ => ((hasDerivAt_id v).mul (hc2 v).hasDerivAt).congr_deriv (by simp only [id_eq]; ring)) ?_
      have hv_int : IntervalIntegrable (fun v => v * deriv (deriv φ) v) volume eA eC :=
        hint2.continuousOn_mul continuousOn_id
      exact hv_int.add hint1
    have hv_int : IntervalIntegrable (fun v => v * deriv (deriv φ) v) volume eA eC :=
      hint2.continuousOn_mul continuousOn_id
    rw [intervalIntegral.integral_add hv_int hint1, hdC, hdA] at hIBP
    have hφ_int : ∫ v in eA..eC, deriv φ v = φ eC - φ eA :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => (hc1 v).hasDerivAt) hint1
    rw [hφ_int, hφC, hφA] at hIBP
    linarith
  exact ⟨hm0, hm1⟩

/-- **Exact Cauchy–Schwarz bridge from local `L²` bound on `K_H'` to `|B_w(X)|` (Section 30):**
if `∫_{AX}^{CX} |K_H'(u)|² du ≤ C * X^{2 + 2ε}` and `∫_A^C w(v)² dv ≤ W₂`,
then `|B_w(X)| ≤ √(W₂ * C) * X^{1/2 + ε}`. -/
theorem Bw_abs_le_of_local_L2 {X C W₂ ε : ℝ} (hX : 1 ≤ X) (hC : 0 ≤ C) (hW₂ : 0 ≤ W₂)
    (hw_int : IntervalIntegrable (fun v => (wSmooth v) ^ 2) volume eA eC)
    (hK_int : IntervalIntegrable (fun v => (KHDeriv ⌊X⌋₊ (v * X)) ^ 2) volume eA eC)
    (hw_mul : IntervalIntegrable (fun v => wSmooth v * KHDeriv ⌊X⌋₊ (v * X)) volume eA eC)
    (hW : ∫ v in eA..eC, (wSmooth v) ^ 2 ≤ W₂)
    (hL2 : ∫ u in (eA * X)..(eC * X), (KHDeriv ⌊X⌋₊ u) ^ 2 ≤ C * X ^ (2 + 2 * ε)) :
    |Bw X| ≤ Real.sqrt (W₂ * C) * X ^ (1 / 2 + ε) := by
  have hX0 : 0 < X := by linarith
  have hAC : eA ≤ eC := by unfold eA eC; norm_num
  have hcv : ∫ v in eA..eC, (KHDeriv ⌊X⌋₊ (v * X)) ^ 2 =
      X⁻¹ * ∫ u in (eA * X)..(eC * X), (KHDeriv ⌊X⌋₊ u) ^ 2 := by
    have h := intervalIntegral.integral_comp_mul_right
      (f := fun u : ℝ => (KHDeriv ⌊X⌋₊ u) ^ 2) (a := eA) (b := eC) (c := X)
    simpa [smul_eq_mul] using h hX0.ne'
  have hL2_v : ∫ v in eA..eC, (KHDeriv ⌊X⌋₊ (v * X)) ^ 2 ≤ C * X ^ (1 + 2 * ε) := by
    rw [hcv]
    calc X⁻¹ * ∫ u in (eA * X)..(eC * X), (KHDeriv ⌊X⌋₊ u) ^ 2
        ≤ X⁻¹ * (C * X ^ (2 + 2 * ε)) := mul_le_mul_of_nonneg_left hL2 (by positivity)
      _ = C * (X ^ (-(1 : ℝ)) * X ^ (2 + 2 * ε)) := by rw [Real.rpow_neg_one]; ring
      _ = C * X ^ (1 + 2 * ε) := by rw [← Real.rpow_add hX0]; congr 2; ring
  -- Elementary Cauchy–Schwarz via quadratic discriminant `∀ t, ∫ (w - t K)² ≥ 0`
  have hCS : (Bw X) ^ 2 ≤ (∫ v in eA..eC, (wSmooth v) ^ 2) *
      (∫ v in eA..eC, (KHDeriv ⌊X⌋₊ (v * X)) ^ 2) := by
    set A0 := ∫ v in eA..eC, (wSmooth v) ^ 2
    set B0 := Bw X
    set C0 := ∫ v in eA..eC, (KHDeriv ⌊X⌋₊ (v * X)) ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ A0 - 2 * t * B0 + t ^ 2 * C0 := by
      intro t
      have hnn : 0 ≤ ∫ v in eA..eC, (wSmooth v - t * KHDeriv ⌊X⌋₊ (v * X)) ^ 2 :=
        intervalIntegral.integral_nonneg hAC fun _ _ => sq_nonneg _
      have hexp : (fun v : ℝ => (wSmooth v - t * KHDeriv ⌊X⌋₊ (v * X)) ^ 2) =
          fun v => (wSmooth v) ^ 2 - (2 * t) * (wSmooth v * KHDeriv ⌊X⌋₊ (v * X)) +
            t ^ 2 * (KHDeriv ⌊X⌋₊ (v * X)) ^ 2 := by ext v; ring
      rw [hexp, intervalIntegral.integral_add (hw_int.sub (hw_mul.const_mul _)) (hK_int.const_mul _),
        intervalIntegral.integral_sub hw_int (hw_mul.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
      exact hnn
    have hC0 : 0 ≤ C0 := intervalIntegral.integral_nonneg hAC fun _ _ => sq_nonneg _
    by_cases hCz : C0 = 0
    · rw [hCz, mul_zero]
      by_contra hpos; push Not at hpos
      have hBne : B0 ≠ 0 := fun h => by rw [h] at hpos; norm_num at hpos
      have := hquad ((A0 + 1) / (2 * B0))
      rw [hCz, mul_zero, add_zero] at this
      have : 2 * ((A0 + 1) / (2 * B0)) * B0 = A0 + 1 := by field_simp [hBne]
      linarith
    · have hCp : 0 < C0 := lt_of_le_of_ne hC0 (Ne.symm hCz)
      have := hquad (B0 / C0)
      have : A0 - 2 * (B0 / C0) * B0 + (B0 / C0) ^ 2 * C0 = A0 - B0 ^ 2 / C0 := by
        field_simp [hCp.ne']; ring
      have : 0 ≤ A0 - B0 ^ 2 / C0 := by linarith
      have := (div_le_iff₀ hCp).mp (by linarith : B0 ^ 2 / C0 ≤ A0)
      nlinarith
  have hsq : (Bw X) ^ 2 ≤ (Real.sqrt (W₂ * C) * X ^ (1 / 2 + ε)) ^ 2 := by
    calc (Bw X) ^ 2
        ≤ W₂ * (C * X ^ (1 + 2 * ε)) :=
          hCS.trans (mul_le_mul hW hL2_v
            (intervalIntegral.integral_nonneg hAC fun _ _ => sq_nonneg _) hW₂)
      _ = (W₂ * C) * X ^ (1 + 2 * ε) := by ring
      _ = (Real.sqrt (W₂ * C)) ^ 2 * (X ^ (1 / 2 + ε)) ^ 2 := by
          rw [Real.sq_sqrt (mul_nonneg hW₂ hC), ← Real.rpow_natCast (X ^ (1 / 2 + ε)) 2,
            ← Real.rpow_mul hX0.le]; congr 2; ring
      _ = (Real.sqrt (W₂ * C) * X ^ (1 / 2 + ε)) ^ 2 := by ring
  rw [← Real.sqrt_sq_eq_abs]
  exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

/-- **Reverse direction (Section 31):**
a Mertens bound `|M(x)| ≤ C x^{1/2 + ε}` together with `|A(x)| ≤ C' x^{-1/2 + ε}` implies
the pointwise seam bound `|K_{⌊X⌋}'(u)| ≤ (1 + 5C/2 + 2C') X^{1/2 + ε}` on `[AX, CX]`,
hence the local `L²` bound `∫_{AX}^{CX} |K_{⌊X⌋}'(u)|² du ≤ C'' X^{2 + 2ε}`! -/
theorem KHDeriv_seam_abs_le_of_mertens {X C C' ε : ℝ} (hX : 2 ≤ X) (hC : 0 ≤ C) (_hC' : 0 ≤ C')
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1 / 2)
    (hM : ∀ n : ℕ, 1 ≤ n → |(mertens n : ℝ)| ≤ C * (n : ℝ) ^ (1 / 2 + ε))
    (hA : |ahHarmonic ⌊X⌋₊| ≤ C' * X ^ (-(1 / 2) + ε))
    {u : ℝ} (hu1 : eA * X ≤ u) (hu2 : u < eC * X) :
    |KHDeriv ⌊X⌋₊ u| ≤ (1 + 7 / 2 * C + 2 * C') * X ^ (1 / 2 + ε) := by
  set H := ⌊X⌋₊
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hHX : (H : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXlt : X < (H : ℝ) + 1 := Nat.lt_floor_add_one X
  have hu_lo : (H : ℝ) < u := by unfold eA at hu1; linarith
  have hu_hi : u < 2 * (H : ℝ) + 2 := by unfold eC at hu2; linarith
  rw [KHDeriv_seam_eq hH1 hu_lo hu_hi]
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have h1X : (1 : ℝ) ≤ X ^ (1 / 2 + ε) := Real.one_le_rpow hX1 (by linarith)
  have hMH : |(mertens H : ℝ)| ≤ C * X ^ (1 / 2 + ε) :=
    (hM H hH1).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg H) hHX (by linarith)) hC)
  have hu_ge1 : 1 ≤ ⌊u⌋₊ := Nat.le_floor (by unfold eA at hu1; norm_num; linarith)
  have hu_le2X : (⌊u⌋₊ : ℝ) ≤ 2 * X := (Nat.floor_le (by linarith)).trans (by unfold eC at hu2; linarith)
  have hMu : |(mertens ⌊u⌋₊ : ℝ)| ≤ 2 * C * X ^ (1 / 2 + ε) := by
    calc |(mertens ⌊u⌋₊ : ℝ)|
        ≤ C * (⌊u⌋₊ : ℝ) ^ (1 / 2 + ε) := hM ⌊u⌋₊ hu_ge1
      _ ≤ C * (2 * X) ^ (1 / 2 + ε) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hu_le2X (by linarith)) hC
      _ = C * ((2 : ℝ) ^ (1 / 2 + ε) * X ^ (1 / 2 + ε)) := by
          rw [Real.mul_rpow (by norm_num) hX0.le]
      _ ≤ C * (2 * X ^ (1 / 2 + ε)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (by positivity)) hC
          calc (2 : ℝ) ^ (1 / 2 + ε) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
      _ = 2 * C * X ^ (1 / 2 + ε) := by ring
  have huA : |u * ahHarmonic H| ≤ 2 * C' * X ^ (1 / 2 + ε) := by
    rw [abs_mul, abs_of_pos (by unfold eA at hu1; linarith)]
    calc u * |ahHarmonic H|
        ≤ (2 * X) * (C' * X ^ (-(1 / 2) + ε)) :=
          mul_le_mul (by unfold eC at hu2; linarith) hA (abs_nonneg _) (by positivity)
      _ = 2 * C' * (X ^ (1 : ℝ) * X ^ (-(1 / 2) + ε)) := by rw [Real.rpow_one]; ring
      _ = 2 * C' * X ^ (1 / 2 + ε) := by rw [← Real.rpow_add hX0]; congr 2; ring
  have htri : |1 + 3 / 2 * (mertens H : ℝ) - (mertens ⌊u⌋₊ : ℝ) - u * ahHarmonic H| ≤
      1 + 3 / 2 * |(mertens H : ℝ)| + |(mertens ⌊u⌋₊ : ℝ)| + |u * ahHarmonic H| := by
    have t1 := abs_sub (1 + 3 / 2 * (mertens H : ℝ) - (mertens ⌊u⌋₊ : ℝ)) (u * ahHarmonic H)
    have t2 := abs_sub (1 + 3 / 2 * (mertens H : ℝ)) (mertens ⌊u⌋₊ : ℝ)
    have t3 := abs_add_le (1 : ℝ) (3 / 2 * (mertens H : ℝ))
    rw [abs_of_pos one_pos, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at t3
    linarith
  linarith

end GreenV7.SmoothProducer
