module

public import ThetaSeriesDifferentiation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Two endpoint bounds for the actual theta series

For `y ≥ 1`, split the Gaussian exponent using `c*y ≥ π*y/2 + c/2`.
The first factor is independent of the mode. The second is summable even
with the moment weights, by the existing result at `y = 1/2`.
Jacobi inversion transfers the resulting bound to `0 < t ≤ 1`.
-/

@[expose] public section

namespace ThetaEndpoints

open ThetaModeMellin ThetaMellinExchange ThetaSeriesDifferentiation

/-- Sum of the norms of the moments at the common anchor `y = 1/2`. -/
noncomputable def gaussianAnchorMass (k : ℕ) : ℝ := ∑' n, ‖momentMode k n (1 / 2)‖

private theorem mass_nonneg (k : ℕ) : 0 ≤ gaussianAnchorMass k :=
  tsum_nonneg (fun _ => norm_nonneg _)

private theorem pi_le_modeParameter (n : ℕ) : Real.pi ≤ modeParameter n := by
  let m : ℝ := (n + 1 : ℕ)
  have hm : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hm2 : 1 ≤ m ^ 2 := by nlinarith [sq_nonneg (m - 1)]
  change Real.pi ≤ Real.pi * m ^ 2
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hm2 Real.pi_pos.le

private theorem norm_momentMode_eq (k n : ℕ) (y : ℝ) :
    ‖momentMode k n y‖ = modeParameter n ^ k * Real.exp (-(modeParameter n * y)) := by
  have hc : 0 ≤ modeParameter n := Real.pi_pos.le.trans (pi_le_modeParameter n)
  simp only [momentMode, negExp, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hc, abs_of_nonneg (Real.exp_nonneg _)]

private theorem norm_momentMode_le (k n : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ‖momentMode k n y‖ ≤ ‖momentMode k n (1 / 2)‖ * Real.exp (-(Real.pi * y / 2)) := by
  let c := modeParameter n
  have hc := pi_le_modeParameter n
  have hc0 : 0 ≤ c := Real.pi_pos.le.trans hc
  have hy0 : 0 ≤ y := zero_le_one.trans hy
  have h₁ : Real.pi * y ≤ c * y := mul_le_mul_of_nonneg_right hc hy0
  have h₂ : c * 1 ≤ c * y := mul_le_mul_of_nonneg_left hy hc0
  have he : -(c * y) ≤ -(c * (1 / 2)) + -(Real.pi * y / 2) := by
    linarith only [h₁, h₂]
  rw [norm_momentMode_eq, norm_momentMode_eq, mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (pow_nonneg hc0 k)

private theorem norm_gaussianMoment_le (k : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ‖gaussianMoment k y‖ ≤ gaussianAnchorMass k * Real.exp (-(Real.pi * y / 2)) := by
  have hs : Summable (fun n => ‖momentMode k n y‖) :=
    summable_norm_iff.mpr (gaussianMoment_summable k y (zero_lt_one.trans_le hy))
  have hhalf : Summable (fun n => ‖momentMode k n (1 / 2)‖) :=
    summable_norm_iff.mpr (gaussianMoment_summable k (1 / 2) (by norm_num))
  unfold gaussianMoment gaussianAnchorMass
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm hs).trans
    (Summable.tsum_le_tsum (fun n => norm_momentMode_le k n hy) hs (hhalf.mul_right _))

/-- One fixed constant for both bounds; no optimization or fitting is involved. -/
noncomputable def endpointConstant : ℝ := 2 * gaussianAnchorMass 2 + 3 * gaussianAnchorMass 1

/-- Uniform decay bound for the whole differentiated series on `t ≥ 1`. -/
theorem thetaSeries_norm_le_large (t : ℝ) (ht : 1 ≤ t) :
    ‖thetaSeries t‖ ≤ endpointConstant * t ^ 4 * Real.exp (-(Real.pi * t ^ 2 / 2)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h2 : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have h4 : t ^ 2 ≤ t ^ 4 := by
    nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr h2)]
  let e := Real.exp (-(Real.pi * t ^ 2 / 2))
  have he : 0 ≤ e := Real.exp_nonneg _
  have H := norm_sub_le (2 * (t : ℂ) ^ 4 * gaussianMoment 2 (t ^ 2))
    (3 * (t : ℂ) ^ 2 * gaussianMoment 1 (t ^ 2))
  rw [thetaSeries_eq_gaussianMoments t ht0]
  have H' : ‖2 * (t : ℂ) ^ 4 * gaussianMoment 2 (t ^ 2) -
      3 * (t : ℂ) ^ 2 * gaussianMoment 1 (t ^ 2)‖ ≤
      2 * t ^ 4 * ‖gaussianMoment 2 (t ^ 2)‖ + 3 * t ^ 2 * ‖gaussianMoment 1 (t ^ 2)‖ := by
    convert H using 1
    norm_num [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0]
  refine H'.trans ?_
  calc
    _ ≤ 2 * t ^ 4 * (gaussianAnchorMass 2 * e) + 3 * t ^ 2 * (gaussianAnchorMass 1 * e) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_gaussianMoment_le 2 h2) (by positivity))
        (mul_le_mul_of_nonneg_left (norm_gaussianMoment_le 1 h2) (by positivity))
    _ ≤ 2 * t ^ 4 * (gaussianAnchorMass 2 * e) + 3 * t ^ 4 * (gaussianAnchorMass 1 * e) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h4 (by norm_num : (0 : ℝ) ≤ 3))
        (mul_nonneg (mass_nonneg 1) he))
    _ = _ := by change _ = endpointConstant * t ^ 4 * e; unfold endpointConstant; ring

/-- The small endpoint uses inversion of the full series, not termwise inversion. -/
theorem thetaSeries_norm_le_small (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖thetaSeries t‖ ≤ endpointConstant * t⁻¹ ^ 5 * Real.exp (-(Real.pi * t⁻¹ ^ 2 / 2)) := by
  have hi : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  have hinv := thetaSeries_inv t⁻¹ (inv_pos.mpr ht)
  rw [inv_inv] at hinv
  -- Use the inverse form of the identity to recover the factor `1/t`.
  rw [hinv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  refine (mul_le_mul_of_nonneg_left (thetaSeries_norm_le_large t⁻¹ hi) (inv_nonneg.mpr ht.le)).trans ?_
  exact le_of_eq (by ring)

end ThetaEndpoints
