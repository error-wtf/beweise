module

public import ThetaEndpoints
public import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Convergence of the literal Mellin integral

The complete theta series is locally integrable on the positive axis. Its
Gaussian bound at infinity implies every power bound there. The inversion
of the complete series transfers those estimates to the right of zero.
These statements prove absolute convergence, not the value of the integral.
-/

@[expose] public section

namespace ThetaMellinConvergence

open Asymptotics Filter MeasureTheory Set ThetaEndpoints ThetaMellinExchange
  ThetaSeriesDifferentiation
open scoped Topology

/-- The whole theta series, expressed in Gaussian moments, is continuous on `(0, ∞)`. -/
theorem thetaSeries_continuousOn : ContinuousOn thetaSeries (Ioi (0 : ℝ)) := by
  have hmoment (k : ℕ) : ContinuousOn (gaussianMoment k) (Ioi (0 : ℝ)) :=
    continuousOn_of_forall_continuousAt fun y hy =>
      (gaussianMoment_hasDerivAt k y (mem_Ioi.mp hy)).continuousAt
  have hsq (k : ℕ) : ContinuousOn (fun t : ℝ => gaussianMoment k (t ^ 2)) (Ioi (0 : ℝ)) :=
    (hmoment k).comp (continuous_id.pow 2).continuousOn fun _ ht =>
      mem_Ioi.mpr (sq_pos_of_pos (mem_Ioi.mp ht))
  have hc : Continuous (fun t : ℝ => (t : ℂ)) := Complex.continuous_ofReal
  have htwo : Continuous (fun _ : ℝ => (2 : ℂ)) := continuous_const
  have hthree : Continuous (fun _ : ℝ => (3 : ℂ)) := continuous_const
  have h1 := (htwo.mul (hc.pow 4)).continuousOn.mul (hsq 2)
  have h2 := (hthree.mul (hc.pow 2)).continuousOn.mul (hsq 1)
  have h : ContinuousOn (fun t : ℝ =>
      2 * (t : ℂ) ^ 4 * gaussianMoment 2 (t ^ 2) -
      3 * (t : ℂ) ^ 2 * gaussianMoment 1 (t ^ 2)) (Ioi (0 : ℝ)) := h1.sub h2
  exact h.congr fun t ht => thetaSeries_eq_gaussianMoments t (mem_Ioi.mp ht)

private theorem thetaSeries_atTop_exp :
    thetaSeries =O[atTop] (fun t : ℝ => Real.exp (-(1 / 2) * t)) := by
  have h : thetaSeries =O[atTop]
      (fun t : ℝ => t ^ 4 * Real.exp (-(Real.pi / 2) * t ^ 2)) := by
    refine IsBigO.of_bound endpointConstant ((eventually_ge_atTop (1 : ℝ)).mono fun t ht => ?_)
    have hnonneg : 0 ≤ t ^ 4 * Real.exp (-(Real.pi / 2) * t ^ 2) :=
      mul_nonneg (pow_nonneg (zero_le_one.trans ht) _) (Real.exp_nonneg _)
    change ‖thetaSeries t‖ ≤ endpointConstant * ‖t ^ 4 * Real.exp (-(Real.pi / 2) * t ^ 2)‖
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg,
      show -(Real.pi / 2) * t ^ 2 = -(Real.pi * t ^ 2 / 2) by ring, ← mul_assoc]
    exact thetaSeries_norm_le_large t ht
  refine h.trans ?_
  simpa only [Real.rpow_ofNat] using
    (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (half_pos Real.pi_pos) 4).isBigO

/-- At infinity the absolute value is bounded by every real power, up to a constant. -/
theorem thetaSeries_atTop_power (a : ℝ) : thetaSeries =O[atTop] (fun t : ℝ => t ^ a) :=
  thetaSeries_atTop_exp.trans
    (isLittleO_exp_neg_mul_rpow_atTop (half_pos zero_lt_one) a).isBigO

/-- Near zero the absolute value is bounded by every real power, up to a constant. -/
theorem thetaSeries_zero_power (a : ℝ) :
    thetaSeries =O[𝓝[>] 0] (fun t : ℝ => t ^ a) := by
  have hinv := ((thetaSeries_atTop_power (-(a + 1))).norm_left.comp_tendsto
    tendsto_inv_nhdsGT_zero)
  have h := (isBigO_refl (fun t : ℝ => t⁻¹) (𝓝[>] (0 : ℝ))).mul hinv
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t ∈ Ioi (0 : ℝ) := eventually_mem_nhdsWithin
  apply IsBigO.of_norm_left
  refine h.congr' (he.mono fun t ht => ?_) (he.mono fun t ht => ?_)
  · have ht0 : 0 < t := mem_Ioi.mp ht
    have hi := thetaSeries_inv t⁻¹ (inv_pos.mpr ht0)
    rw [inv_inv] at hi
    change t⁻¹ * ‖thetaSeries t⁻¹‖ = ‖thetaSeries t‖
    rw [hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
  · have ht0 : 0 < t := mem_Ioi.mp ht
    change t⁻¹ * (t⁻¹) ^ (-(a + 1)) = t ^ a
    rw [Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le, neg_neg,
      ← Real.rpow_neg_one, ← Real.rpow_add ht0, show (-1 : ℝ) + (a + 1) = a by ring]

/-- Absolute convergence of the actual theta Mellin integral for every complex parameter. -/
theorem thetaSeries_mellinConvergent (s : ℂ) : MellinConvergent thetaSeries s := by
  refine mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (thetaSeries_continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (thetaSeries_atTop_power (-(s.re + 1))) (lt_add_one _)
    (thetaSeries_zero_power (-(s.re - 1))) ?_
  linarith

end ThetaMellinConvergence
