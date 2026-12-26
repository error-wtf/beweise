import Mathlib
import SmoothTwoMomentProducer
import CoupledKernelCurvature
import TruncatedMoebiusDivisorSeam

/-!
# SmoothMellinFactorization — Globally Compactly Supported Window & Direct Mellin Product Identity (Revision 8)

Closes the two analytic bridges noted after Revision 7 (without modifying Rev 7):
1. **Global compactly supported window `phiSmoothC`:** fixes the isolated `v = 0` value
   caused by `Real.log 0 = 0` in `phiSmooth` via `if 0 < v then psiDelta delta (Real.log (v / eB)) else 0`.
2. **Entire removable-singularity `sinh` factor and `m`-fold Mellin factor:**
   `W_m(z) = -z B^z (sinh(δ_m z) / (δ_m z))^m` is entire on `ℂ`, satisfies `W_m(0) = 0`,
   and is strictly non-vanishing for all `Re z ≠ 0`.
3. **Exact Laplace transform of uniform box density and convolution:**
   `∫_{-a}^{a} (1/(2a)) e^{zy} dy = sinh(az)/(az)` and Laplace transform converts convolution to multiplication.
4. **Direct Mellin product identity (zero extra `E_w(s)` correction term!):**
   For any measurable bounded window `W` supported in `[eA, eC] ⊂ (1, 2)` and
   `T_W(X) = ∑' n, (μ(n)/n) W(n/X)`, for all `Re z > 0`:
   `∫_1^∞ T_W(X) X^{-z-1} dX = (∫_0^∞ W(y) y^{z-1} dy) * (1 / riemannZeta (1 + z) - 1)`,
   hence `J(z) F_W(z) = (z - J(z)) Ŵ(z)` with `J(z) = z * riemannZeta (1 + z)`.

Zero `sorry`, standard axioms only. Classical PNT is already proved (1896).
`T_sm(X) ≥ -C_ε X^{-1/2+ε}` and `RiemannHypothesis` remain OPEN.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction
open Finset MeasureTheory Set Real Complex Filter

namespace GreenV8.SmoothMellin

open GreenV7.Curvature GreenV7.A11Seam GreenV7.SmoothProducer

/-- Fixed `m`-fold convolution scale `δ_m = ℓ / (2m)`. -/
noncomputable def deltaM (m : ℕ) : ℝ := ell / (2 * (m : ℝ))

theorem deltaM_pos {m : ℕ} (hm : 1 ≤ m) : 0 < deltaM m := by
  unfold deltaM
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hm)
  exact div_pos ell_pos (by positivity)

/-- Globally compactly supported smooth B-spline window fixing `v = 0` (`Real.log 0 = 0`). -/
noncomputable def phiSmoothC (v : ℝ) : ℝ :=
  if 0 < v then psiDelta delta (Real.log (v / eB)) else 0

theorem phiSmoothC_eq_zero_of_le_zero {v : ℝ} (hv : v ≤ 0) : phiSmoothC v = 0 := by
  unfold phiSmoothC; exact ite_eq_right (not_lt_of_ge hv)

theorem phiSmoothC_eq_phiSmooth_of_pos {v : ℝ} (hv : 0 < v) : phiSmoothC v = phiSmooth v := by
  unfold phiSmoothC phiSmooth; exact ite_eq_left hv

theorem phiSmoothC_nonneg (v : ℝ) : 0 ≤ phiSmoothC v := by
  unfold phiSmoothC
  split_ifs
  · exact psiDelta_nonneg delta_pos _
  · exact le_rfl

/-- Exact support strictly inside `(eA, eC)`: `phiSmoothC v = 0` outside `[eB e^{-4δ}, eB e^{4δ}]`. -/
theorem phiSmoothC_eq_zero_outside_support {v : ℝ}
    (hv : v < eB * Real.exp (-(4 * delta)) ∨ eB * Real.exp (4 * delta) < v) :
    phiSmoothC v = 0 := by
  by_cases hpos : 0 < v
  · unfold phiSmoothC; rw [ite_eq_left hpos]
    refine psiDelta_support delta_pos ?_
    have hB0 : 0 < eB := by unfold eB; norm_num
    rcases hv with hlo | hhi
    · have hlt : v / eB < Real.exp (-(4 * delta)) := by rwa [div_lt_iff₀ hB0, mul_comm]
      have hlog : Real.log (v / eB) < -(4 * delta) := by
        simpa [Real.log_exp] using Real.log_lt_log (div_pos hpos hB0) hlt
      rw [abs_of_neg (by linarith [delta_pos])]; linarith
    · have hgt : Real.exp (4 * delta) < v / eB := by rwa [lt_div_iff₀ hB0, mul_comm]
      have hlog : 4 * delta < Real.log (v / eB) := by
        simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hgt
      rw [abs_of_pos (by linarith [delta_pos])]; exact hlog
  · exact phiSmoothC_eq_zero_of_le_zero (le_of_not_gt hpos)

theorem phiSmoothC_eq_zero_outside_A11 {v : ℝ} (hv : v ≤ eA ∨ eC ≤ v) : phiSmoothC v = 0 := by
  have ⟨h1, _, h3⟩ := support_strictly_inside_A11
  refine phiSmoothC_eq_zero_outside_support ?_
  rcases hv with hlo | hhi
  · exact Or.inl (lt_of_le_of_lt hlo h1)
  · exact Or.inr (lt_of_lt_of_le h3 hhi)

theorem phiSmoothC_continuous : Continuous phiSmoothC := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hpos : 0 < v
  · have hev : phiSmoothC =ᶠ[nhds v] fun x => psiDelta delta (Real.log (x / eB)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hpos] with x hx
      unfold phiSmoothC; exact ite_eq_left hx
    refine ContinuousAt.congr ?_ hev.symm
    have hpsi : Continuous (psiDelta delta) := by
      unfold psiDelta
      exact (bspline3_continuous.comp (continuous_id.div_const _)).div_const _
    have hdiv : ContinuousAt (fun x : ℝ => x / eB) v := continuousAt_id.div_const eB
    have hlog : ContinuousAt (fun x : ℝ => Real.log (x / eB)) v :=
      ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => x / eB)
        (Real.continuousAt_log (div_ne_zero hpos.ne' (by unfold eB; norm_num))) hdiv
    exact hpsi.continuousAt.comp hlog
  · push Not at hpos
    have hlo : v < eB * Real.exp (-(4 * delta)) := by
      have hB0 : 0 < eB := by unfold eB; norm_num
      linarith [mul_pos hB0 (Real.exp_pos (-(4 * delta)))]
    have hev : phiSmoothC =ᶠ[nhds v] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hlo] with x hx
      exact phiSmoothC_eq_zero_outside_support (Or.inl hx)
    exact continuousAt_const.congr hev.symm

/-- Removable-singularity normalized hyperbolic sine: `sinhFactor w = sinh w / w` (`1` at `w = 0`). -/
noncomputable def sinhFactor (w : ℂ) : ℂ :=
  if w = 0 then 1 else Complex.sinh w / w

theorem sinhFactor_zero : sinhFactor 0 = 1 := by simp [sinhFactor]

theorem sinhFactor_ne_zero_of_re_ne_zero {w : ℂ} (hw : w.re ≠ 0) : sinhFactor w ≠ 0 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  unfold sinhFactor; rw [ite_eq_right hw0]
  refine div_ne_zero ?_ hw0
  intro h
  rw [Complex.sinh] at h
  have heq : Complex.exp w = Complex.exp (-w) := by
    have : Complex.exp w - Complex.exp (-w) = 0 := by
      have := congrArg (· * 2) h; simpa using this
    exact sub_eq_zero.mp this
  have hnorm := congrArg norm heq
  rw [Complex.norm_exp, Complex.norm_exp, Complex.neg_re] at hnorm
  have := Real.exp_injective hnorm
  exact hw (by linarith)

theorem sinhFactor_differentiable : Differentiable ℂ sinhFactor := by
  have hne : ∀ {w : ℂ}, w ≠ 0 → DifferentiableAt ℂ sinhFactor w := by
    intro w hw
    have hd : DifferentiableAt ℂ (fun z : ℂ => Complex.sinh z / z) w :=
      (Complex.differentiable_sinh w).div differentiableAt_id hw
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hw] with z hz
    simp [sinhFactor, show z ≠ 0 from hz]
  intro w
  by_cases hw : w = 0
  · subst hw
    have hcont : ContinuousAt sinhFactor 0 := by
      have hd : HasDerivAt Complex.sinh 1 0 := by
        simpa [Complex.cosh_zero] using Complex.hasDerivAt_sinh (0 : ℂ)
      have hlim : Tendsto (fun z : ℂ => Complex.sinh z / z) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        refine hd.tendsto_slope_zero.congr fun z => ?_
        simp [smul_eq_mul, div_eq_inv_mul, Complex.sinh_zero]
      have hlim' : Tendsto sinhFactor (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp [sinhFactor, show z ≠ 0 from hz]
      exact (continuousWithinAt_compl_self (f := sinhFactor) (x := (0 : ℂ))).mp
        (by simpa [ContinuousWithinAt, sinhFactor] using hlim')
    have hpunc : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, DifferentiableAt ℂ sinhFactor z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hne (by simpa using hz)
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hpunc hcont).differentiableAt
  · exact hne hw

/-- Generalized `m`-fold Mellin factor `W_m(z) = -z * B^z * (sinh(δ_m z) / (δ_m z))^m`. -/
noncomputable def mellinFactorM (m : ℕ) (z : ℂ) : ℂ :=
  -z * (eB : ℂ) ^ z * (sinhFactor ((deltaM m : ℂ) * z)) ^ m

theorem mellinFactorM_zero (m : ℕ) : mellinFactorM m 0 = 0 := by
  simp [mellinFactorM]

theorem mellinFactorM_ne_zero {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z.re ≠ 0) :
    mellinFactorM m z ≠ 0 := by
  unfold mellinFactorM
  have hz0 : -z ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h] at hz; simp at hz)
  have hBpos : (0 : ℝ) < eB := by unfold eB; norm_num
  have hB : (eB : ℂ) ^ z ≠ 0 := by
    intro h; have := congrArg norm h
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hBpos, norm_zero] at this
    exact (Real.rpow_pos_of_pos hBpos _).ne' this
  have hre : ((deltaM m : ℂ) * z).re ≠ 0 := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_ne_zero (deltaM_pos hm).ne' hz
  exact mul_ne_zero (mul_ne_zero hz0 hB) (pow_ne_zero m (sinhFactor_ne_zero_of_re_ne_zero hre))

theorem mellinFactorM_differentiable (m : ℕ) : Differentiable ℂ (mellinFactorM m) := by
  intro z
  have hBpos : (0 : ℝ) < eB := by unfold eB; norm_num
  have hB : DifferentiableAt ℂ (fun w : ℂ => (eB : ℂ) ^ w) z :=
    (differentiableAt_const (eB : ℂ)).cpow differentiableAt_id (Or.inl (by simp [hBpos]))
  have hs : DifferentiableAt ℂ (fun w : ℂ => sinhFactor ((deltaM m : ℂ) * w)) z :=
    (sinhFactor_differentiable _).comp z ((differentiableAt_const _).mul differentiableAt_id)
  exact (differentiableAt_id.neg.mul hB).mul (hs.pow m)

/-- Exact Laplace transform of the normalized uniform box density `(1/(2a)) 1_{[-a,a]}`:
`∫_{-a}^{a} (1/(2a)) e^{zy} dy = sinhFactor (a * z)`. -/
theorem laplace_uniform_box_eq_sinh {a : ℝ} (ha : 0 < a) (z : ℂ) :
    ∫ y in (-a)..a, ((1 / (2 * a) : ℝ) : ℂ) * Complex.exp (z * (y : ℂ)) =
      sinhFactor ((a : ℂ) * z) := by
  by_cases hz : z = 0
  · subst hz
    simp only [zero_mul, mul_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_const,
      Complex.real_smul]
    rw [sinhFactor_zero]; push_cast; field_simp [ha.ne']; ring
  · have haz : (a : ℂ) * z ≠ 0 := mul_ne_zero (by exact_mod_cast ha.ne') hz
    unfold sinhFactor; rw [ite_eq_right haz]
    have hftc : ∫ y in (-a)..a, Complex.exp (z * (y : ℂ)) =
        (Complex.exp (z * (a : ℂ)) - Complex.exp (z * (-a : ℂ))) / z := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => Complex.exp (z * (y : ℂ)) / z)
        (f' := fun y : ℝ => Complex.exp (z * (y : ℂ)))
        (a := -a) (b := a)
        (fun y _ => by
          have h1 : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z y := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul z
          exact (h1.cexp.div_const z).congr_deriv (by field_simp [hz]))
        ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _)
      rw [h, sub_div, Complex.ofReal_neg]
    rw [intervalIntegral.integral_const_mul, hftc, Complex.sinh]
    rw [show z * (a : ℂ) = (a : ℂ) * z by ring, show z * (-a : ℂ) = -((a : ℂ) * z) by ring]
    push_cast; field_simp [ha.ne', hz]

/-- Exact integration-by-parts Mellin identity for `W_sm(y) = y * φ'(y)` supported in `(eA, eC)`:
`∫_{eA}^{eC} (y φ'(y)) y^{z-1} dy = -z ∫_{eA}^{eC} φ(y) y^{z-1} dy`. -/
theorem mellin_y_deriv_eq {φ : ℝ → ℝ} (hc1 : Differentiable ℝ φ)
    (hderiv_cont : Continuous (deriv φ))
    (hsuppA : φ eA = 0) (hsuppC : φ eC = 0) (z : ℂ) :
    ∫ y in eA..eC, ((y * deriv φ y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1) =
      -z * ∫ y in eA..eC, (φ y : ℂ) * (y : ℂ) ^ (z - 1) := by
  have hAC : eA ≤ eC := by unfold eA eC; norm_num
  have hA0 : 0 < eA := by unfold eA; norm_num
  by_cases hz : z = 0
  · subst hz
    simp only [zero_sub, neg_zero, zero_mul]
    have hftc : ∫ y in eA..eC, ((deriv φ y : ℝ) : ℂ) = 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (φ y : ℂ)) (f' := fun y : ℝ => ((deriv φ y : ℝ) : ℂ))
        (fun y _ => (hc1 y).hasDerivAt.ofReal_comp)
        ((Complex.continuous_ofReal.comp hderiv_cont).intervalIntegrable eA eC)
      simpa [hsuppA, hsuppC] using h
    rw [← hftc]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hAC] at hy
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hA0 hy.1).ne'
    rw [Complex.cpow_neg_one]; push_cast
    field_simp [hy0]
  · have hcpow_diff : ∀ y ∈ Set.uIcc eA eC, HasDerivAt (fun t : ℝ => (t : ℂ) ^ z)
        (z * (y : ℂ) ^ (z - 1)) y := by
      intro y hy; rw [Set.uIcc_of_le hAC] at hy
      exact hasDerivAt_ofReal_cpow_const (lt_of_lt_of_le hA0 hy.1).ne' hz
    have hcz : ContinuousOn (fun y : ℝ => (y : ℂ) ^ z) (Set.uIcc eA eC) := fun y hy => by
      rw [Set.uIcc_of_le hAC] at hy
      have hy0 : 0 < y := lt_of_lt_of_le hA0 hy.1
      exact ((continuousAt_cpow_const (Or.inl (by simp [hy0]))).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hcz1 : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (z - 1)) (Set.uIcc eA eC) := fun y hy => by
      rw [Set.uIcc_of_le hAC] at hy
      have hy0 : 0 < y := lt_of_lt_of_le hA0 hy.1
      exact ((continuousAt_cpow_const (Or.inl (by simp [hy0]))).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hi1 : IntervalIntegrable (fun y : ℝ => ((deriv φ y : ℝ) : ℂ) * (y : ℂ) ^ z) volume eA eC :=
      ((Complex.continuous_ofReal.comp hderiv_cont).continuousOn.mul hcz).intervalIntegrable
    have hi2 : IntervalIntegrable (fun y : ℝ => (φ y : ℂ) * (z * (y : ℂ) ^ (z - 1))) volume eA eC :=
      ((Complex.continuous_ofReal.comp hc1.continuous).continuousOn.mul
        (continuousOn_const.mul hcz1)).intervalIntegrable
    have hftc : ∫ y in eA..eC,
        (((deriv φ y : ℝ) : ℂ) * (y : ℂ) ^ z + (φ y : ℂ) * (z * (y : ℂ) ^ (z - 1))) = 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun y : ℝ => (φ y : ℂ) * (y : ℂ) ^ z)
        (fun y hy => ((hc1 y).hasDerivAt.ofReal_comp).mul (hcpow_diff y hy)) (hi1.add hi2)
      simpa [hsuppA, hsuppC] using h
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have hlhs : ∫ y in eA..eC, ((y * deriv φ y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1) =
        ∫ y in eA..eC, ((deriv φ y : ℝ) : ℂ) * (y : ℂ) ^ z := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hAC] at hy
      have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast (lt_of_lt_of_le hA0 hy.1).ne'
      have hpow : (y : ℂ) * (y : ℂ) ^ (z - 1) = (y : ℂ) ^ z := by
        have := Complex.cpow_add 1 (z - 1) hy0
        rw [Complex.cpow_one, show (1 : ℂ) + (z - 1) = z by ring] at this
        exact this.symm
      push_cast
      calc (y : ℂ) * ((deriv φ y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1)
          = ((deriv φ y : ℝ) : ℂ) * ((y : ℂ) * (y : ℂ) ^ (z - 1)) := by ring
        _ = ((deriv φ y : ℝ) : ℂ) * (y : ℂ) ^ z := by rw [hpow]
    have hrhs : ∫ y in eA..eC, (φ y : ℂ) * (z * (y : ℂ) ^ (z - 1)) =
        z * ∫ y in eA..eC, (φ y : ℂ) * (y : ℂ) ^ (z - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun y _ => by ring
    rw [hlhs]; rw [hrhs] at hftc
    linear_combination hftc

/-- Normalized smooth producer `T_W(X) = ∑' n, (μ(n)/n) * W(n/X)` for a window `W`. -/
noncomputable def prodTW (W : ℝ → ℝ) (X : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else ((ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) * W ((n : ℝ) / X)

/-- Single-term Mellin change of variables for a window supported in `(1, 2)` and `n ≥ 1`:
for `n = 1`, the integral vanishes identically; for `n ≥ 2`, it equals `n^{-z-1} * ∫_1^2 W(y) y^{z-1} dy`. -/
theorem mellin_term_change_of_vars {W : ℝ → ℝ}
    (hsupp : ∀ y : ℝ, (y ≤ 1 ∨ 2 ≤ y) → W y = 0) (z : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ∫ X in Ioi (1 : ℝ), (W ((n : ℝ) / X) : ℂ) * (X : ℂ) ^ (-z - 1) =
      if n = 1 then 0 else (n : ℂ) ^ (-z) * ∫ y in (1 : ℝ)..2, (W y : ℂ) * (y : ℂ) ^ (z - 1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  by_cases hn1 : n = 1
  · subst hn1; simp only [ite_true]
    refine setIntegral_eq_zero_of_forall_eq_zero fun X hX => ?_
    have hle1 : (1 : ℝ) / X ≤ 1 := div_le_one_of_le₀ (le_of_lt hX) (by linarith [hX.out])
    rw [show (1 : ℝ) / X = X⁻¹ from one_div X] at hle1
    rw [show (↑(1 : ℕ) : ℝ) / X = X⁻¹ by simp, hsupp _ (Or.inl hle1)]
    simp
  · rw [ite_eq_right hn1]
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have himg : (fun y : ℝ => (n : ℝ) / y) '' Ioo (0 : ℝ) (n : ℝ) = Ioi (1 : ℝ) := by
      ext X; simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
      constructor
      · rintro ⟨y, ⟨hy0, hyn⟩, rfl⟩; exact (one_lt_div hy0).mpr hyn
      · intro hX
        refine ⟨(n : ℝ) / X, ⟨div_pos hn0 (by linarith), (div_lt_iff₀ (by linarith)).mpr (by nlinarith)⟩, ?_⟩
        field_simp [show X ≠ 0 by linarith]
    have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Ioo (0 : ℝ) (n : ℝ)) measurableSet_Ioo
      (f := fun y : ℝ => (n : ℝ) / y)
      (f' := fun y : ℝ => -(n : ℝ) / y ^ 2)
      (fun y hy => by
        have hy0 : y ≠ 0 := hy.1.ne'
        exact (((hasDerivAt_const y (n : ℝ)).div (hasDerivAt_id y) hy0).congr_deriv
          (by simp only [id_eq]; ring)).hasDerivWithinAt)
      (fun y₁ hy₁ y₂ hy₂ heq => by
        have : (n : ℝ) / y₁ = (n : ℝ) / y₂ := heq
        field_simp [hy₁.1.ne', hy₂.1.ne'] at this; nlinarith)
      (fun X : ℝ => (W ((n : ℝ) / X) : ℂ) * (X : ℂ) ^ (-z - 1))
    rw [himg] at hcv
    have hsimp : ∫ X in Ioi (1 : ℝ), (W ((n : ℝ) / X) : ℂ) * (X : ℂ) ^ (-z - 1) =
        ∫ y in Ioo (0 : ℝ) (n : ℝ), (n : ℂ) ^ (-z) * ((W y : ℂ) * (y : ℂ) ^ (z - 1)) := by
      rw [hcv]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have hy0 : 0 < y := hy.1
      have harg : (n : ℝ) / ((n : ℝ) / y) = y := by field_simp [hn0.ne', hy0.ne']
      rw [abs_div, abs_neg, abs_of_pos hn0, abs_of_pos (pow_pos hy0 2), harg]
      rw [Complex.real_smul]
      have hpow : (((n : ℝ) / y : ℝ) : ℂ) ^ (-z - 1) =
          (n : ℂ) ^ (-z - 1) * (y : ℂ) ^ (z + 1) := by
        have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
        have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
        have hdne : (((n : ℝ) / y : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (div_pos hn0 hy0).ne'
        rw [Complex.cpow_def_of_ne_zero hdne, Complex.cpow_def_of_ne_zero hnc,
          Complex.cpow_def_of_ne_zero hyc, ← Complex.exp_add]
        congr 1
        have hlog : Complex.log (((n : ℝ) / y : ℝ) : ℂ) =
            Complex.log (n : ℂ) - Complex.log (y : ℂ) := by
          rw [← Complex.ofReal_log (div_pos hn0 hy0).le,
            show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
            ← Complex.ofReal_log hn0.le, ← Complex.ofReal_log hy0.le,
            Real.log_div hn0.ne' hy0.ne', Complex.ofReal_sub]
        rw [hlog]; ring
      rw [show (((n : ℝ) / y ^ 2 : ℝ) : ℂ) = (n : ℂ) * ((y : ℂ) ^ 2)⁻¹ by push_cast; ring, hpow]
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
      have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy0.ne'
      have h1 : (n : ℂ) * (n : ℂ) ^ (-z - 1) = (n : ℂ) ^ (-z) := by
        have := (Complex.cpow_add 1 (-z - 1) hnc).symm
        rw [Complex.cpow_one, show (1 : ℂ) + (-z - 1) = -z by ring] at this
        exact this
      have h2 : ((y : ℂ) ^ 2)⁻¹ * (y : ℂ) ^ (z + 1) = (y : ℂ) ^ (z - 1) := by
        rw [← Complex.cpow_natCast (y : ℂ) 2, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hyc]
        congr 1; push_cast; ring
      calc (n : ℂ) * ((y : ℂ) ^ 2)⁻¹ * ((W y : ℂ) * ((n : ℂ) ^ (-z - 1) * (y : ℂ) ^ (z + 1)))
          = ((n : ℂ) * (n : ℂ) ^ (-z - 1)) * ((W y : ℂ) * (((y : ℂ) ^ 2)⁻¹ * (y : ℂ) ^ (z + 1))) := by ring
        _ = (n : ℂ) ^ (-z) * ((W y : ℂ) * (y : ℂ) ^ (z - 1)) := by rw [h1, h2]
    rw [hsimp, integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioo.nullMeasurableSet
      (fun y hy => ⟨by linarith [hy.1], lt_of_lt_of_le hy.2 hn2⟩) ?_
    filter_upwards with y hy
    have hnot : y ≤ 1 ∨ 2 ≤ y := by
      by_contra h; push Not at h; exact hy.2 ⟨h.1, h.2⟩
    simp [hsupp y hnot]

/-- **Exact direct Mellin product identity (zero extra `E_w(s)` correction!):**
For any continuous window `W` supported in `(1, 2)` and any `z : ℂ` with `0 < z.re`,
`∫_1^∞ T_W(X) X^{-z-1} dX = (∫_1^2 W(y) y^{z-1} dy) * (1 / ζ(1 + z) - 1)`. -/
theorem mellin_TW_product_identity {W : ℝ → ℝ}
    (hcont : Continuous W) (hsupp : ∀ y : ℝ, (y ≤ 1 ∨ 2 ≤ y) → W y = 0)
    {z : ℂ} (hz : 0 < z.re) :
    ∫ X in Ioi (1 : ℝ), (prodTW W X : ℂ) * (X : ℂ) ^ (-z - 1) =
      (∫ y in (1 : ℝ)..2, (W y : ℂ) * (y : ℂ) ^ (z - 1)) * (1 / riemannZeta (1 + z) - 1) := by
  have hre1 : 1 < (1 + z).re := by simp; linarith
  -- Bound |W y| ≤ M on compact [1, 2]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hcont.continuousOn
  have hM0 : 0 ≤ M := by
    have := hM 1 ⟨le_rfl, by norm_num⟩; exact (norm_nonneg _).trans this
  have hW_bd : ∀ y : ℝ, |W y| ≤ M := by
    intro y
    by_cases h : y ∈ Set.Icc (1 : ℝ) 2
    · simpa [Real.norm_eq_abs] using hM y h
    · have : y ≤ 1 ∨ 2 ≤ y := by
        simp only [Set.mem_Icc, not_and_or, not_le] at h
        rcases h with h1 | h2
        · exact Or.inl h1.le
        · exact Or.inr h2.le
      rw [hsupp y this, abs_zero]; exact hM0
  let F : ℕ → ℝ → ℂ := fun n X =>
    if n = 0 then 0 else ((ArithmeticFunction.moebius n : ℝ) / (n : ℝ) * W ((n : ℝ) / X) : ℂ) *
      (X : ℂ) ^ (-z - 1)
  have hF_int : ∀ n : ℕ, IntegrableOn (F n) (Ioi (1 : ℝ)) := by
    intro n
    by_cases h0 : n = 0
    · simp [F, h0]
    · have hsupp_n : ∀ X ∈ Ioi (1 : ℝ), X ∉ Set.Icc ((n : ℝ) / 2) (n : ℝ) → F n X = 0 := by
        intro X hX hnot
        have hX0 : 0 < X := by linarith [hX.out]
        simp only [Set.mem_Icc, not_and_or, not_le] at hnot
        dsimp [F]; simp only [h0, ite_false]
        rcases hnot with hlo | hhi
        · have : 2 ≤ (n : ℝ) / X := (le_div_iff₀ hX0).mpr (by linarith)
          simp [hsupp _ (Or.inr this)]
        · have : (n : ℝ) / X ≤ 1 := (div_le_one hX0).mpr hhi.le
          simp [hsupp _ (Or.inl this)]
      have hcont_n : ContinuousOn (F n) (Set.Icc (max 1 ((n : ℝ) / 2)) (max 1 (n : ℝ))) := by
        intro X hX
        have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hX.1)
        dsimp [F]; simp only [h0, ite_false]
        have hdiv_c : ContinuousAt (fun t : ℝ => (n : ℝ) / t) X :=
          continuousAt_const.div continuousAt_id hX0.ne'
        have hW_c : ContinuousAt (fun t : ℝ => (W ((n : ℝ) / t) : ℂ)) X :=
          Complex.continuous_ofReal.continuousAt.comp (hcont.continuousAt.comp hdiv_c)
        have hpow_c : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-z - 1)) X :=
          (continuousAt_cpow_const (Or.inl (by simp [hX0]))).comp Complex.continuous_ofReal.continuousAt
        exact ((continuousAt_const.mul hW_c).mul hpow_c).continuousWithinAt
      have hi_cp : IntegrableOn (F n) (Set.Icc (max 1 ((n : ℝ) / 2)) (max 1 (n : ℝ))) :=
        hcont_n.integrableOn_compact isCompact_Icc
      have hzero : IntegrableOn (F n) ((Set.Icc ((n : ℝ) / 2) (n : ℝ))ᶜ ∩ Ioi (1 : ℝ)) :=
        (integrableOn_zero).congr_fun (fun X hX => (hsupp_n X hX.2 hX.1).symm)
          (measurableSet_Icc.compl.inter measurableSet_Ioi)
      exact (hi_cp.union hzero).mono_set (fun X hX => by
        by_cases hm : X ∈ Set.Icc ((n : ℝ) / 2) (n : ℝ)
        · exact Or.inl ⟨max_le (le_of_lt hX) hm.1, le_max_of_le_right hm.2⟩
        · exact Or.inr ⟨hm, hX⟩)
  -- Norm-integral bound for Fubini (`integral_tsum`)
  have hnorm_sum : Summable (fun n : ℕ => ∫ X in Ioi (1 : ℝ), ‖F n X‖) := by
    have hdom : Summable (fun n : ℕ => (M * (2 : ℝ) ^ z.re) * ((n : ℝ) ^ (1 + z.re))⁻¹) :=
      (Real.summable_nat_rpow_inv.mpr (by linarith)).mul_left _
    refine hdom.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) fun n => ?_
    by_cases h0 : n = 0
    · simp only [F, h0, ite_true, norm_zero, integral_zero]
      exact mul_nonneg (by positivity) (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    · by_cases h1 : n = 1
      · subst h1
        have hz_eq : ∫ X in Ioi (1 : ℝ), ‖F 1 X‖ = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun X hX => by
            have hle1 : (1 : ℝ) / X ≤ 1 := div_le_one_of_le₀ hX.out.le (by linarith [hX.out])
            rw [show (1 : ℝ) / X = X⁻¹ from one_div X] at hle1
            dsimp [F]
            rw [show (↑(1 : ℕ) : ℝ) / X = X⁻¹ by simp, hsupp _ (Or.inl hle1)]
            simp
        rw [hz_eq]; positivity
      · have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
        have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
        have hIcc_eq : ∫ X in Ioi (1 : ℝ), ‖F n X‖ = ∫ X in Set.Icc ((n : ℝ) / 2) (n : ℝ), ‖F n X‖ := by
          rw [← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Icc]
          refine MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
            (fun X hX => by change 1 < X; linarith [hX.1]) ?_
          filter_upwards with X hX
          have hX0 : 0 < X := by linarith [hX.1.out]
          have hnot : (n : ℝ) / X ≤ 1 ∨ 2 ≤ (n : ℝ) / X := by
            have h2 := hX.2
            simp only [Set.mem_Ioo, not_and_or, not_lt] at h2
            rcases h2 with hlo | hhi
            · exact Or.inr ((le_div_iff₀ hX0).mpr (by linarith))
            · exact Or.inl ((div_le_one hX0).mpr hhi)
          dsimp [F]; simp [h0, hsupp _ hnot]
        rw [hIcc_eq]
        have hpt : ∀ X ∈ Set.Icc ((n : ℝ) / 2) (n : ℝ),
            ‖F n X‖ ≤ (M / (n : ℝ)) * (X ^ (-z.re - 1)) := by
          intro X hX
          have hX0 : 0 < X := by linarith [hX.1]
          dsimp [F]; simp only [h0, ite_false]
          rw [norm_mul, norm_mul, Complex.norm_div, Complex.norm_intCast, Complex.norm_natCast,
            Complex.norm_real, Real.norm_eq_abs,
            Complex.norm_cpow_eq_rpow_re_of_pos hX0]
          have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
          have hre : (-z - 1).re = -z.re - 1 := by simp
          rw [hre]
          have hfac : |(ArithmeticFunction.moebius n : ℝ)| / (n : ℝ) * |W ((n : ℝ) / X)| ≤ M / (n : ℝ) := by
            calc |(ArithmeticFunction.moebius n : ℝ)| / (n : ℝ) * |W ((n : ℝ) / X)|
                ≤ (1 / (n : ℝ)) * M :=
                  mul_le_mul (div_le_div_of_nonneg_right hμ hn0.le) (hW_bd _) (abs_nonneg _) (by positivity)
              _ = M / (n : ℝ) := by ring
          exact mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg hX0.le _)
        have hXbd : ∀ X ∈ Set.Icc ((n : ℝ) / 2) (n : ℝ),
            X ^ (-z.re - 1) ≤ ((n : ℝ) / 2) ^ (-z.re - 1) := by
          intro X hX
          exact Real.rpow_le_rpow_of_nonpos (by linarith) hX.1 (by linarith)
        have hvol : volume.real (Set.Icc ((n : ℝ) / 2) (n : ℝ)) = (n : ℝ) / 2 := by
          rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
        have hint_icc : IntegrableOn (fun X => ‖F n X‖) (Set.Icc ((n : ℝ) / 2) (n : ℝ)) := by
          have hcont_n : ContinuousOn (fun X => ‖F n X‖) (Set.Icc ((n : ℝ) / 2) (n : ℝ)) := by
            intro X hX
            have hX0 : 0 < X := by linarith [hX.1]
            dsimp [F]; simp only [h0, ite_false]
            have hdiv_c : ContinuousAt (fun t : ℝ => (n : ℝ) / t) X :=
              continuousAt_const.div continuousAt_id hX0.ne'
            have hW_c : ContinuousAt (fun t : ℝ => (W ((n : ℝ) / t) : ℂ)) X :=
              Complex.continuous_ofReal.continuousAt.comp (hcont.continuousAt.comp hdiv_c)
            have hpow_c : ContinuousAt (fun t : ℝ => (t : ℂ) ^ (-z - 1)) X :=
              (continuousAt_cpow_const (Or.inl (by simp [hX0]))).comp Complex.continuous_ofReal.continuousAt
            exact ((continuousAt_const.mul hW_c).mul hpow_c).norm.continuousWithinAt
          exact hcont_n.integrableOn_compact isCompact_Icc
        calc ∫ X in Set.Icc ((n : ℝ) / 2) (n : ℝ), ‖F n X‖
            ≤ ∫ _X in Set.Icc ((n : ℝ) / 2) (n : ℝ), (M / (n : ℝ)) * ((n : ℝ) / 2) ^ (-z.re - 1) := by
              exact setIntegral_mono_on hint_icc
                (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne))
                measurableSet_Icc fun X hX => (hpt X hX).trans (mul_le_mul_of_nonneg_left (hXbd X hX) (by positivity))
          _ = ((n : ℝ) / 2) * ((M / (n : ℝ)) * ((n : ℝ) / 2) ^ (-z.re - 1)) := by
              rw [setIntegral_const, smul_eq_mul, hvol]
          _ = (M * (2 : ℝ) ^ z.re) * ((n : ℝ) ^ (1 + z.re))⁻¹ := by
              rw [Real.div_rpow hn0.le (by norm_num : (0 : ℝ) ≤ 2)]
              have h2eq : (2 : ℝ)⁻¹ * (((2 : ℝ) ^ (-z.re - 1))⁻¹) = (2 : ℝ) ^ z.re := by
                rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
                  show -(-z.re - 1) = z.re + 1 by ring,
                  ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1; ring
              have hneq : (n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-z.re - 1)) = (n : ℝ) ^ (-(1 + z.re)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hn0.ne', one_mul]; congr 1; ring
              calc ((n : ℝ) / 2) * ((M / (n : ℝ)) * ((n : ℝ) ^ (-z.re - 1) / (2 : ℝ) ^ (-z.re - 1)))
                  = M * ((2 : ℝ)⁻¹ * ((2 : ℝ) ^ (-z.re - 1))⁻¹) * ((n : ℝ) * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-z.re - 1))) := by ring
                _ = (M * (2 : ℝ) ^ z.re) * ((n : ℝ) ^ (1 + z.re))⁻¹ := by rw [h2eq, hneq, Real.rpow_neg hn0.le]
  have htsum_eq : (fun X : ℝ => (prodTW W X : ℂ) * (X : ℂ) ^ (-z - 1)) =
      fun X => ∑' n : ℕ, F n X := by
    ext X; unfold prodTW
    rw [Complex.ofReal_tsum, ← tsum_mul_right]
    refine tsum_congr fun n => ?_
    dsimp [F]; split_ifs <;> simp
  rw [htsum_eq, MeasureTheory.integral_tsum (fun n => (hF_int n).aestronglyMeasurable)
    (by
      rw [← lt_top_iff_ne_top]
      have hsum_enn : ∑' n : ℕ, ∫⁻ X in Ioi (1 : ℝ), ‖F n X‖ₑ =
          ∑' n : ℕ, ENNReal.ofReal (∫ X in Ioi (1 : ℝ), ‖F n X‖) := by
        refine tsum_congr fun n => ?_
        rw [ofReal_integral_eq_lintegral_ofReal (hF_int n).norm
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)]
        exact lintegral_congr fun X => (ofReal_norm _).symm
      rw [hsum_enn, ← ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hnorm_sum]
      exact ENNReal.ofReal_lt_top)]
  have hterm : ∀ n : ℕ, ∫ X in Ioi (1 : ℝ), F n X =
      (∫ y in (1 : ℝ)..2, (W y : ℂ) * (y : ℂ) ^ (z - 1)) *
        (if n ≤ 1 then 0 else ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (1 + z))) := by
    intro n
    by_cases h0 : n = 0
    · simp [F, h0]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero h0
      have heq_f : F n = fun X => ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) *
          ((W ((n : ℝ) / X) : ℂ) * (X : ℂ) ^ (-z - 1)) := by
        ext X; dsimp [F]; simp [h0]; ring
      rw [heq_f, integral_const_mul, mellin_term_change_of_vars hsupp z hn1]
      by_cases h1 : n = 1
      · simp [h1]
      · have hgt : ¬ n ≤ 1 := by omega
        simp only [h1, ite_false, hgt]
        have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
        have hnpow_ne : (n : ℂ) ^ (1 + z) ≠ 0 := by
          intro h; have := congrArg norm h
          rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast (by omega : 0 < n)), norm_zero] at this
          exact (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _).ne' this
        have hpow : (n : ℂ) ^ (-z) / (n : ℂ) = 1 / (n : ℂ) ^ (1 + z) := by
          rw [div_eq_div_iff hnc hnpow_ne, one_mul, mul_comm]
          have hadd : (n : ℂ) ^ (1 + z) * (n : ℂ) ^ (-z) = (n : ℂ) ^ ((1 + z) + (-z)) :=
            (Complex.cpow_add (1 + z) (-z) hnc).symm
          rw [hadd, show (1 + z) + (-z) = (1 : ℂ) by ring, Complex.cpow_one]
        calc ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) *
              ((n : ℂ) ^ (-z) * ∫ y in (1 : ℝ)..2, (W y : ℂ) * (y : ℂ) ^ (z - 1))
            = (∫ y in (1 : ℝ)..2, (W y : ℂ) * (y : ℂ) ^ (z - 1)) *
              ((ArithmeticFunction.moebius n : ℂ) * ((n : ℂ) ^ (-z) / (n : ℂ))) := by ring
          _ = (∫ y in (1 : ℝ)..2, (W y : ℂ) * (y : ℂ) ^ (z - 1)) *
              ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (1 + z)) := by rw [hpow]; ring
  simp_rw [hterm]
  rw [tsum_mul_left]
  congr 1
  -- `∑'_{n ≥ 2} μ(n) / n^{1+z} = LSeries μ (1+z) - 1 = 1 / riemannZeta (1+z) - 1`
  let muC : ArithmeticFunction ℂ := ⟨fun n => (ArithmeticFunction.moebius n : ℂ), by simp⟩
  let zetaC : ArithmeticFunction ℂ := ⟨fun n => (ArithmeticFunction.zeta n : ℂ), by simp⟩
  have hmu_coe : (fun n : ℕ => muC n) = fun n => (ArithmeticFunction.moebius n : ℂ) := rfl
  have hzeta_coe : (fun n : ℕ => zetaC n) = fun n => (ArithmeticFunction.zeta n : ℂ) := rfl
  have hmu_sum : LSeriesSummable (fun n : ℕ => muC n) (1 + z) := by
    rw [hmu_coe]; exact ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hre1
  have hzeta_sum : LSeriesSummable (fun n : ℕ => zetaC n) (1 + z) := by
    rw [hzeta_coe]; exact ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hre1
  have hmul : LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (1 + z) *
      riemannZeta (1 + z) = 1 := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hre1, ← hmu_coe, ← hzeta_coe]
    rw [← ArithmeticFunction.LSeries_mul' hmu_sum hzeta_sum]
    have hdir : muC * zetaC = 1 := by
      ext n
      have hℤ := congrArg (fun f : ArithmeticFunction ℤ => (f n : ℂ))
        (ArithmeticFunction.moebius_mul_coe_zeta :
          (ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
            (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1)
      rw [ArithmeticFunction.mul_apply] at hℤ
      rw [ArithmeticFunction.mul_apply]
      push_cast at hℤ
      convert hℤ using 1
      · refine Finset.sum_congr rfl fun p _ => ?_; simp [muC, zetaC]
      · by_cases h1 : n = 1 <;> simp [h1]
    rw [hdir]
    change LSeries LSeries.delta (1 + z) = 1
    rw [LSeries_delta, Pi.one_apply]
  have hζ_ne : riemannZeta (1 + z) ≠ 0 := riemannZeta_ne_zero_of_one_le_re hre1.le
  have hL_eq : LSeries (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (1 + z) =
      1 / riemannZeta (1 + z) := by
    rw [eq_div_iff hζ_ne]; exact hmul
  rw [← hL_eq, LSeries]
  have h01 : ∑' n : ℕ, LSeries.term (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)) (1 + z) n =
      1 + ∑' n : ℕ, if n ≤ 1 then 0 else ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (1 + z)) := by
    have hterm_eq : ∀ n : ℕ,
        LSeries.term (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)) (1 + z) n =
          (if n = 1 then 1 else 0) +
          (if n ≤ 1 then 0 else ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (1 + z))) := by
      intro n
      rcases n with _ | _ | n
      · simp [LSeries.term]
      · simp [LSeries.term]
      · simp [LSeries.term]
    simp_rw [hterm_eq]
    have hmu_sum' : LSeriesSummable (fun n : ℕ => (ArithmeticFunction.moebius n : ℂ)) (1 + z) := by
      rwa [← hmu_coe]
    have hs1 : Summable (fun n : ℕ => if n = 1 then (1 : ℂ) else 0) :=
      summable_of_ne_finset_zero (s := {1}) fun n hn => by
        rw [Finset.mem_singleton] at hn; simp [hn]
    have hs2 : Summable (fun n : ℕ =>
        if n ≤ 1 then (0 : ℂ) else ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ) ^ (1 + z))) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ =>
        ‖LSeries.term (fun k : ℕ => (ArithmeticFunction.moebius k : ℂ)) (1 + z) n‖)
        hmu_sum'.norm fun n => ?_
      by_cases h : n ≤ 1
      · simp [h]
      · have hn0 : n ≠ 0 := by omega
        simp [h, LSeries.term, hn0]
    rw [hs1.tsum_add hs2]
    simp [tsum_ite_eq]
  rw [h01]; ring

/-- **Direct Landau product equation:** `J(z) * F_W(z) = (z - J(z)) * Ŵ(z)` for `Re z > 0`. -/
theorem landau_product_eq {W : ℝ → ℝ}
    (hcont : Continuous W) (hsupp : ∀ y : ℝ, (y ≤ 1 ∨ 2 ≤ y) → W y = 0)
    {z : ℂ} (hz : 0 < z.re) :
    let J := z * riemannZeta (1 + z)
    J * (∫ X in Ioi (1 : ℝ), (prodTW W X : ℂ) * (X : ℂ) ^ (-z - 1)) =
      (z - J) * (∫ y in (1 : ℝ)..2, (W y : ℂ) * (y : ℂ) ^ (z - 1)) := by
  dsimp only
  rw [mellin_TW_product_identity hcont hsupp hz]
  have hζ_ne : riemannZeta (1 + z) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  field_simp [hζ_ne]

end GreenV8.SmoothMellin
