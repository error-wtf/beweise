module

public import ThetaZetaMellin
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mellin transform of the full derivative-theta series on `1 < Re s`

Absolute moments, with the norm **inside** each integral, scale by `b^(-Re s)`
under `c ↦ c * b²`. Hence the moments at `c = π(n+1)²` are summable by the real
p-series test. This justifies integrating the series, not just summing the
mode values. The argument makes no assertion on the critical strip.
-/

@[expose] public section

namespace ThetaMellinExchange

open Complex MeasureTheory Set ThetaModeMellin ThetaSeriesMellin ThetaZetaMellin
open scoped ENNReal

/-- The index `n = 0` corresponds to the first positive theta mode. -/
noncomputable def modeParameter (n : ℕ) : ℝ :=
  Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2)

/-- The pointwise sum of the Mellin-normalized derivative-theta modes. -/
noncomputable def thetaSeries (t : ℝ) : ℂ := ∑' n : ℕ, thetaMode (modeParameter n) t

/-- The norm is inside the integral: this quantity does not use cancellation. -/
noncomputable def thetaModeAbsoluteMoment (s : ℂ) (c : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), ‖(t : ℂ) ^ (s - 1) * thetaMode c t‖

private theorem thetaMode_scale (c b t : ℝ) :
    thetaMode (c * b ^ 2) t = thetaMode c (b * t) := by
  have hg : gaussian (c * b ^ 2) t = gaussian c (b * t) := by
    simp only [gaussian, Real.rpow_two]
    congr 1
    ring
  simp only [thetaMode, weightedGaussian, hg, Complex.cpow_ofNat, smul_eq_mul,
    Complex.ofReal_mul, Complex.ofReal_pow]
  ring

/-- Change of variables at positive scale, including its Jacobian. -/
theorem thetaMode_absoluteMoment_scale (s : ℂ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    thetaModeAbsoluteMoment s (c * b ^ 2) = b ^ (-s.re) * thetaModeAbsoluteMoment s c := by
  let g : ℝ → ℝ := fun t => ‖(t : ℂ) ^ (s - 1) * thetaMode c t‖
  let k : ℝ := (b ^ (s.re - 1))⁻¹
  have hk : k * b⁻¹ = b ^ (-s.re) := by
    dsimp [k]
    rw [Real.rpow_sub_one hb.ne', inv_div, Real.rpow_neg hb.le, div_eq_mul_inv]
    rw [mul_comm b, mul_assoc, mul_inv_cancel₀ hb.ne', mul_one]
  have hw (t : ℝ) (ht : 0 < t) : ‖(t : ℂ) ^ (s - 1)‖ = t ^ (s.re - 1) := by
    rw [norm_cpow_eq_rpow_re_of_pos ht, sub_re, one_re]
  calc
    thetaModeAbsoluteMoment s (c * b ^ 2) = ∫ t in Ioi (0 : ℝ), k • g (b * t) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      simp only [g, k, smul_eq_mul, norm_mul, hw t ht', hw (b * t) (mul_pos hb ht'),
        thetaMode_scale c b t, Real.mul_rpow hb.le ht'.le]
      rw [mul_assoc (b ^ (s.re - 1)), inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hb _).ne']
    _ = b ^ (-s.re) * thetaModeAbsoluteMoment s c := by
      rw [integral_smul, integral_comp_mul_left_Ioi g 0 hb, mul_zero]
      simp only [smul_eq_mul, ← mul_assoc, hk, thetaModeAbsoluteMoment, g]

/-- The sum of the weighted `L¹` masses is finite for `1 < Re s`. -/
theorem thetaMode_absoluteMoments_summable (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => thetaModeAbsoluteMoment s (modeParameter n)) := by
  have hp := (summable_nat_add_iff 1).mpr ((Real.summable_one_div_nat_rpow).mpr hs)
  refine (hp.mul_right (thetaModeAbsoluteMoment s Real.pi)).congr fun n => ?_
  have hn : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  simp only [modeParameter, thetaMode_absoluteMoment_scale s Real.pi hn,
    Real.rpow_neg hn.le, one_div]

/-- The actual pointwise series has a convergent Mellin integral with the zeta value. -/
theorem thetaSeries_hasMellin (s : ℂ) (hs : 1 < s.re) :
    HasMellin thetaSeries s
      (s * (s - 1) / 4 * (Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2) * riemannZeta s) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F (n : ℕ) (t : ℝ) : ℂ := (t : ℂ) ^ (s - 1) * thetaMode (modeParameter n) t
  have hm (n : ℕ) := hasMellin_thetaModeMellinValue (c := modeParameter n)
    (by unfold modeParameter; positivity) (zero_lt_one.trans hs)
  have hi (n : ℕ) : Integrable (F n) μ := by
    simpa only [F, μ, MellinConvergent, IntegrableOn, smul_eq_mul] using (hm n).1
  have hmass : Summable (fun n : ℕ => ∫ t, ‖F n t‖ ∂μ) :=
    thetaMode_absoluteMoments_summable s hs
  have hfinite : (∑' n : ℕ, ∫⁻ t, ‖F n t‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [← enorm_integral_norm_eq_lintegral_enorm (hi _)]
    exact tsum_enorm_ne_top_iff_summable_norm.mpr hmass.abs
  have he (t : ℝ) : (t : ℂ) ^ (s - 1) • thetaSeries t = ∑' n : ℕ, F n t := by
    simp only [thetaSeries, F, smul_eq_mul, tsum_mul_left]
  constructor
  · simp only [MellinConvergent, IntegrableOn, he]
    refine ⟨(AEMeasurable.tsum (fun n => (hi n).aemeasurable)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    apply lt_of_le_of_lt (lintegral_mono fun _ => enorm_tsum_le_tsum_enorm)
    rw [lintegral_tsum (fun n => (hi n).aestronglyMeasurable.enorm)]
    exact hfinite.lt_top
  · have hv (n : ℕ) : (∫ t, F n t ∂μ) = thetaModeMellinValue s (modeParameter n) := by
      simpa only [mellin, smul_eq_mul, μ, F] using (hm n).2
    simp only [mellin, he]
    rw [← integral_tsum_of_summable_integral_norm hi hmass]
    simp only [hv]
    exact thetaModeMellinValue_series_tsum_eq_zeta s hs

/-- Exact normalization check for the full Mellin integral, not just its mode values. -/
theorem thetaSeries_hasMellin_two : HasMellin thetaSeries (2 : ℂ) ((Real.pi : ℂ) / 12) := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have hv := thetaSeries_hasMellin 2 hs
  rw [← thetaModeMellinValue_series_tsum_eq_zeta 2 hs,
    thetaModeMellinValue_series_tsum_at_two] at hv
  exact hv

#print axioms thetaMode_absoluteMoment_scale
#print axioms thetaMode_absoluteMoments_summable
#print axioms thetaSeries_hasMellin
#print axioms thetaSeries_hasMellin_two

end ThetaMellinExchange
