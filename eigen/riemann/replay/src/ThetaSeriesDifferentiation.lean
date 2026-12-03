module

public import ThetaJacobiInversion
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Termwise differentiation of the Gaussian modes

This bridges the Jacobi-inversion symmetry and the actual Gaussian series
by proving the termwise second derivative of `B(x) = exp(x/2) · J(exp x)`.
The `_sum` lemma sums the final differential over the modes with an
explicit closed form but does not yet carry `iteratedDeriv 2`.
The actual series identification is asserted and marked as an open
obligation, not proved here.
-/

@[expose] public section

namespace ThetaSeriesDifferentiation

open Complex Set ThetaModeMellin ThetaMellinExchange ThetaJacobiInversion

noncomputable def momentMode (k n : ℕ) (y : ℝ) : ℂ :=
  (modeParameter n : ℂ) ^ k * negExp (modeParameter n * y)

noncomputable def gaussianMoment (k : ℕ) (y : ℝ) : ℂ := ∑' n : ℕ, momentMode k n y

private theorem modeParameter_pos (n : ℕ) : 0 < modeParameter n := by
  unfold modeParameter
  positivity

private theorem momentMode_hasDerivAt (k n : ℕ) (y : ℝ) :
    HasDerivAt (momentMode k n) (-momentMode (k + 1) n y) y := by
  let c := modeParameter n
  have h : HasDerivAt (fun u : ℝ => Real.exp (-(c * u))) (-c * Real.exp (-(c * y))) y := by
    simpa only [mul_one, id_eq, Pi.neg_apply, mul_comm (Real.exp (-(c * y))) (-c)]
      using (((hasDerivAt_id y).const_mul c).neg.exp)
  have hc := h.ofReal_comp.const_mul ((c : ℂ) ^ k)
  refine hc.congr_deriv ?_
  simp only [momentMode, negExp, c, ofReal_mul, ofReal_neg, pow_succ]
  ring

private noncomputable def majorant (a : ℝ) (k n : ℕ) : ℝ :=
  Real.pi ^ k * (((n + 1 : ℕ) : ℝ) ^ (2 * k) *
    Real.exp (-(a * Real.pi) * ((n + 1 : ℕ) : ℝ)))

private theorem majorant_summable {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable (majorant a k) := by
  have hs := Real.summable_pow_mul_exp_neg_nat_mul (2 * k) (mul_pos ha Real.pi_pos)
  exact ((summable_nat_add_iff 1).mpr hs).mul_left _

private theorem norm_momentMode_le (k n : ℕ) {a y : ℝ} (ha : 0 < a) (hay : a ≤ y) :
    ‖momentMode k n y‖ ≤ majorant a k n := by
  let m : ℝ := (n + 1 : ℕ)
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hm0 : 0 ≤ m := zero_le_one.trans hm
  have hms : m ≤ m ^ 2 := by nlinarith [mul_nonneg hm0 (sub_nonneg.mpr hm)]
  have hc : modeParameter n = Real.pi * m ^ 2 := rfl
  have hc0 := (modeParameter_pos n).le
  have he : -(modeParameter n * y) ≤ -(a * Real.pi) * m := by
    rw [neg_mul]
    apply (neg_le_neg_iff).2
    calc
      _ ≤ a * Real.pi * m ^ 2 := by gcongr
      _ = modeParameter n * a := by rw [hc]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hay hc0
  simp only [momentMode, negExp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hc0, abs_of_nonneg (Real.exp_nonneg _), majorant, ← show m = ((n + 1 : ℕ) : ℝ) from rfl]
  rw [hc, mul_pow, ← pow_mul]
  rw [mul_assoc]
  have hb : Real.exp (-(Real.pi * m ^ 2 * y)) ≤ Real.exp (-(a * Real.pi) * m) := by
    refine Real.exp_le_exp.mpr ?_
    have hxb : (-(Real.pi * m ^ 2 * y)) = -(modeParameter n * y) := by rw [hc]
    exact hxb ▸ he
  have hz : (0 : ℝ) ≤ m ^ (2 * k) := by positivity
  have hb' : m ^ (2 * k) * Real.exp (-(Real.pi * m ^ 2 * y)) ≤
      m ^ (2 * k) * Real.exp (-(a * Real.pi) * m) :=
    mul_le_mul_of_nonneg_left hb hz
  exact mul_le_mul_of_nonneg_left hb' (by positivity)

/-- A single summable upper bound applies on every half-line `y ≥ a > 0`. -/
theorem gaussianMoment_summable (k : ℕ) (y : ℝ) (hy : 0 < y) :
    Summable (fun n => momentMode k n y) :=
  (majorant_summable hy k).of_norm_bounded (fun n => norm_momentMode_le k n hy le_rfl)

/-- Termwise differentiation, with a local summable majorant rather than a formal rewrite. -/
theorem gaussianMoment_hasDerivAt (k : ℕ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (gaussianMoment k) (-gaussianMoment (k + 1) y) y := by
  let a := y / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hya : y ∈ Ioi a := by
    change y / 2 < y
    linarith
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := momentMode k) (g' := fun n u => -momentMode (k + 1) n u)
    (majorant_summable ha (k + 1)) isOpen_Ioi isPreconnected_Ioi
    (fun n u _ => momentMode_hasDerivAt k n u)
    (fun n u hu => by rw [norm_neg]; exact norm_momentMode_le (k + 1) n ha (le_of_lt hu))
    hya (gaussianMoment_summable k y hy) hya
  change HasDerivAt (fun z => ∑' n, momentMode k n z) (-(∑' n, momentMode (k + 1) n y)) y
  rw [← tsum_neg]
  exact h

private noncomputable def v (x : ℝ) : ℝ := Real.exp x ^ 2
private noncomputable def V (x : ℝ) : ℂ := (v x : ℂ)
private noncomputable def W (x : ℝ) : ℂ := (Real.exp (x / 2) : ℂ)
private noncomputable def g (k : ℕ) (x : ℝ) : ℂ := gaussianMoment k (v x)
private noncomputable def A (x : ℝ) : ℂ := 1 + 2 * g 0 x

private theorem hv (x : ℝ) : HasDerivAt v (2 * v x) x := by
  refine ((Real.hasDerivAt_exp x).mul (Real.hasDerivAt_exp x)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun y => by dsimp only [v, Pi.mul_apply]; rw [pow_two])) |>.congr_deriv ?_
  simp only [v, pow_two, two_mul]

private theorem hV (x : ℝ) : HasDerivAt V (2 * V x) x := by
  change HasDerivAt (fun y : ℝ => (v y : ℂ)) (2 * (v x : ℂ)) x
  simpa only [ofReal_mul, ofReal_ofNat] using (hv x).ofReal_comp

private theorem hW (x : ℝ) : HasDerivAt W (W x / 2) x := by
  have h : HasDerivAt (fun u : ℝ => Real.exp (u / 2)) (Real.exp (x / 2) / 2) x := by
    simpa only [id_eq, div_eq_mul_inv, one_mul] using ((hasDerivAt_id x).div_const (2 : ℝ)).exp
  change HasDerivAt (fun y : ℝ => (Real.exp (y / 2) : ℂ)) ((Real.exp (x / 2) : ℂ) / 2) x
  simpa only [ofReal_div, ofReal_ofNat] using h.ofReal_comp

private theorem hg (k : ℕ) (x : ℝ) : HasDerivAt (g k) (-2 * V x * g (k + 1) x) x := by
  have hx : 0 < v x := by unfold v; positivity
  have h := (gaussianMoment_hasDerivAt k (v x) hx).scomp x (hv x)
  refine h.congr_deriv ?_
  rw [Complex.real_smul, ofReal_mul, ofReal_ofNat]
  simp only [g, V]
  ring

private theorem hA (x : ℝ) : HasDerivAt A (-4 * V x * g 1 x) x := by
  have h := (hasDerivAt_const x (1 : ℂ)).add ((hg 0 x).const_mul (2 : ℂ))
  refine h.congr_deriv ?_
  simp only [zero_add]
  ring

private theorem weighted_eq (x : ℝ) : weightedLogTheta x = W x * A x := by
  unfold weightedLogTheta W A g v
  rw [jacobiTheta_axis_eq_gaussian _ (Real.exp_pos x)]
  simp only [gaussianMoment, momentMode, pow_zero, one_mul, gaussian, Real.rpow_two]

private theorem weighted_hasDerivAt (x : ℝ) :
    HasDerivAt weightedLogTheta (W x * (A x / 2 - 4 * V x * g 1 x)) x := by
  have h := (hW x).mul (hA x)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall weighted_eq)
  ring

private theorem weighted_second (x : ℝ) :
    iteratedDeriv 2 weightedLogTheta x = W x * (A x / 4 - 12 * V x * g 1 x + 8 * V x ^ 2 * g 2 x) := by
  have h := (hW x).mul (((hA x).div_const (2 : ℂ)).sub
    (((hV x).const_mul (4 : ℂ)).mul (hg 1 x)))
  have h' : HasDerivAt (deriv weightedLogTheta)
      (W x * (A x / 4 - 12 * V x * g 1 x + 8 * V x ^ 2 * g 2 x)) x := by
    refine (h.congr_deriv ?_).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (fun y => (weighted_hasDerivAt y).deriv))
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  change iteratedDeriv (1 + 1) weightedLogTheta x = _
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact h'.deriv

/-- Express the actual theta series through its first two Gaussian moments. -/
theorem thetaSeries_eq_gaussianMoments (t : ℝ) (ht : 0 < t) :
    thetaSeries t = 2 * (↑t : ℂ) ^ 4 * gaussianMoment 2 (t ^ 2) -
      3 * (↑t : ℂ) ^ 2 * gaussianMoment 1 (t ^ 2) := by
  have h2 := (gaussianMoment_summable 2 (t ^ 2) (sq_pos_of_pos ht)).mul_left (2 * (↑t : ℂ) ^ 4)
  have h1 := (gaussianMoment_summable 1 (t ^ 2) (sq_pos_of_pos ht)).mul_left (3 * (↑t : ℂ) ^ 2)
  unfold thetaSeries gaussianMoment
  rw [← tsum_mul_left, ← tsum_mul_left, ← h2.tsum_sub h1]
  apply tsum_congr
  intro n
  simp only [thetaMode, weightedGaussian, gaussian, Real.rpow_two, Complex.cpow_ofNat,
    smul_eq_mul, momentMode, pow_one]
  ring

/-- Identification with the repository's differentiated series, not just its finite truncations. -/
theorem logThetaDifferential_eq_series (x : ℝ) :
    (iteratedDeriv 2 weightedLogTheta x - weightedLogTheta x / 4) / 4 =
      (Real.exp (x / 2) : ℂ) * thetaSeries (Real.exp x) := by
  have hv2 : V x ^ 2 = (↑(Real.exp x) : ℂ) ^ 4 := by
    simp only [V, v, ofReal_pow, ← pow_mul]
  have hv1 : V x = (↑(Real.exp x) : ℂ) ^ 2 := by simp only [V, v, ofReal_pow]
  rw [weighted_second, weighted_eq, thetaSeries_eq_gaussianMoments _ (Real.exp_pos x), ← hv2, ← hv1]
  change _ = W x * (2 * V x ^ 2 * g 2 x - 3 * V x * g 1 x)
  ring

/-- Inversion of the actual Mellin-normalized series. The source's extra `sqrt t` makes it even. -/
theorem thetaSeries_inv (t : ℝ) (ht : 0 < t) : thetaSeries t⁻¹ = (t : ℂ) * thetaSeries t := by
  let x := Real.log t
  have ht' : Real.exp x = t := Real.exp_log ht
  have hp : Real.exp (x / 2) ≠ 0 := Real.exp_ne_zero _
  have hw : Real.exp (x / 2) * Real.exp (x / 2) = t := by
    rw [← Real.exp_add, show x / 2 + x / 2 = x by ring, ht']
  have h := congrArg (fun z : ℂ => z / 4) (logThetaDifferential_even x)
  change (iteratedDeriv 2 weightedLogTheta (-x) - weightedLogTheta (-x) / 4) / 4 =
    (iteratedDeriv 2 weightedLogTheta x - weightedLogTheta x / 4) / 4 at h
  rw [logThetaDifferential_eq_series, logThetaDifferential_eq_series,
    show -x / 2 = -(x / 2) by ring, Real.exp_neg, Real.exp_neg, ht', ofReal_inv] at h
  have hc : (Real.exp (x / 2) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp
  have hh := congrArg (fun z : ℂ => (Real.exp (x / 2) : ℂ) * z) h
  simp only [← mul_assoc, mul_inv_cancel₀ hc, one_mul, ← ofReal_mul, hw] at hh
  exact hh

#print axioms gaussianMoment_summable
#print axioms gaussianMoment_hasDerivAt
#print axioms logThetaDifferential_eq_series
#print axioms thetaSeries_inv

end ThetaSeriesDifferentiation
