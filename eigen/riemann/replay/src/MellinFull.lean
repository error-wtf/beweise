import MellinPrime
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

open Complex MeasureTheory Set Filter
open scoped Topology ENNReal

namespace RHResearch

private theorem laplaceLinear {a : ℂ} (ha : a.re < 0) :
    IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (a * t)) (Ioi 0) ∧
      (∫ t : ℝ in Ioi 0, (t : ℂ) * Complex.exp (a * t)) = 1 / a^2 := by
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have iR : IntegrableOn (fun t : ℝ => t * Real.exp (a.re * t)) (Ioi 0) := by
    simpa [Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := -a.re)
        (by norm_num) (by norm_num) (neg_pos.mpr ha))
  have hi : IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (a * t)) (Ioi 0) := by
    apply Integrable.mono' iR
    · fun_prop
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))] with t ht
      simp [Complex.norm_exp, abs_of_pos (show 0 < t from ht), Complex.mul_re]
  have e0 : Tendsto (fun t : ℝ => Complex.exp (a * t)) atTop (𝓝 0) := by
    simpa [Complex.tendsto_exp_nhds_zero_iff, Complex.mul_re] using
      tendsto_const_nhds.neg_mul_atTop ha tendsto_id
  have t0 : Tendsto (fun t : ℝ => (t : ℂ) * Complex.exp (a * t)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply Tendsto.congr' _ (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (-a.re) (neg_pos.mpr ha))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    simp [Real.rpow_one, Complex.norm_exp, abs_of_pos ht, Complex.mul_re]
  let F : ℝ → ℂ := fun t => (t : ℂ) * Complex.exp (a * t) / a - Complex.exp (a * t) / a^2
  have hF (t : ℝ) : HasDerivAt F ((t : ℂ) * Complex.exp (a * t)) t := by
    have T : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := by
      exact ofRealCLM.hasDerivAt (x := t)
    have E : HasDerivAt (fun t : ℝ => Complex.exp (a * t)) (Complex.exp (a * t) * a) t := by
      simpa only [mul_one] using (T.const_mul a).cexp
    convert ((T.mul E).div_const a).sub (E.div_const (a^2)) using 1
    field_simp [ha0]
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (t0.div_const a).sub (e0.div_const (a^2))
  refine ⟨hi, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hF t) hi hlim]
  simp [F, one_div]

private theorem expWeight (s : ℂ) (t : ℝ) :
    (Real.exp t : ℂ) * (Real.exp t : ℂ)^(-s) = Complex.exp ((1 - s) * t) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  ring

theorem mellinLinear {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (x : ℂ)^(-s)) (Ioi 1) ∧
      (∫ x : ℝ in Ioi 1, (x : ℂ)^(-s)) = 1 / (s - 1) := by
  have ha : (1 - s).re < 0 := by simp [sub_re]; linarith
  refine ⟨integrableOn_Ioi_cpow_of_lt (by simp [neg_re]; linarith) (by norm_num), ?_⟩
  rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
  simp_rw [Complex.real_smul, expWeight]
  rw [integral_exp_mul_complex_Ioi ha, ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show 1 - s = -(s - 1) by ring]
  rw [div_neg, neg_div, neg_neg]

theorem mellinLogLinear {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun x : ℝ => (Real.log x : ℂ) * (x : ℂ)^(-s)) (Ioi 1) ∧
      (∫ x : ℝ in Ioi 1, (Real.log x : ℂ) * (x : ℂ)^(-s)) = 1 / (s - 1)^2 := by
  have ha : (1 - s).re < 0 := by simp [sub_re]; linarith
  let f : ℝ → ℂ := fun x => (Real.log x : ℂ) * (x : ℂ)^(-s)
  have e (t : ℝ) : Real.exp t • f (Real.exp t) = (t : ℂ) * Complex.exp ((1 - s) * t) := by
    simp only [f, Complex.real_smul, Real.log_exp]
    rw [← mul_left_comm, expWeight]
  obtain ⟨hi, hv⟩ := laplaceLinear ha
  change IntegrableOn f (Ioi 1) ∧ _
  refine ⟨?_, ?_⟩
  · rw [← Real.exp_zero, ← integrableOn_comp_exp_Ioi]
    simpa only [e] using hi
  · change (∫ x in Ioi 1, f x) = _
    rw [← Real.exp_zero, ← integral_comp_exp_Ioi]
    simp_rw [e, hv, show 1 - s = -(s - 1) by ring, neg_sq]

noncomputable def smoothedP (x : ℝ) : ℂ :=
  (∑' n : ℕ, JumpLog.Λc n * ramp n x) - (x : ℂ) * Real.log x +
    (1 + (Real.eulerMascheroniConstant : ℂ)) * (x : ℂ)

theorem correctedMellin {s : ℂ} (hs : 1 < s.re) :
    let f := fun x : ℝ => smoothedP x * (x : ℂ)^(-s-1)
    JumpTransfer.J s ≠ 0 ∧ IntegrableOn f (Ioi 1) ∧
      (∫ x in Ioi 1, f x) =
        (archLog s - deriv JumpTransfer.J s / JumpTransfer.J s) / (s * (s - 1)) -
          1 / (s - 1)^2 + (1 + (Real.eulerMascheroniConstant : ℂ)) / (s - 1) := by
  dsimp only
  let μ := volume.restrict (Ioi (1 : ℝ))
  have hi (n : ℕ) : Integrable (weightedRamp s n) μ := (weightedRamp_integral hs n).1
  have hfin : (∑' n, ∫⁻ x, ‖weightedRamp s n x‖ₑ ∂μ) ≠ ∞ := by
    have E (n : ℕ) : (∫⁻ x, ‖weightedRamp s n x‖ₑ ∂μ) = ‖∫ x, ‖weightedRamp s n x‖ ∂μ‖ₑ := by
      dsimp [enorm]
      rw [lintegral_coe_eq_integral _ (hi n).norm, ENNReal.coe_nnreal_eq, coe_nnnorm,
        Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      simp only [coe_nnnorm]
    simp_rw [E]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 (weightedRamp_summable hs).abs
  have hp : Integrable (fun x => ∑' n, weightedRamp s n x) μ := by
    have hm (n : ℕ) : Measurable (weightedRamp s n) := by
      have hr : Measurable (ramp n) := by
        unfold ramp
        exact Measurable.indicator (by fun_prop) measurableSet_Ioi
      unfold weightedRamp
      fun_prop
    refine ⟨(Measurable.tsum hm).aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => enorm_tsum_le_tsum_enorm) ?_
    rw [lintegral_tsum (fun n => (hm n).enorm.aemeasurable)]
    exact lt_top_iff_ne_top.mpr hfin
  have e (x : ℝ) (hx : x ∈ Ioi (1 : ℝ)) : smoothedP x * (x : ℂ)^(-s-1) =
      (∑' n, weightedRamp s n x) - (Real.log x : ℂ) * (x : ℂ)^(-s) +
        (1 + (Real.eulerMascheroniConstant : ℂ)) * (x : ℂ)^(-s) := by
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr ((by norm_num : (0 : ℝ) < 1).trans hx).ne'
    have hxw : (x : ℂ) * (x : ℂ)^(-s-1) = (x : ℂ)^(-s) := by
      calc
        _ = (x : ℂ)^ (1 : ℂ) * (x : ℂ)^(-s-1) := by rw [cpow_one]
        _ = _ := by rw [← cpow_add _ _ hx0, show 1 + (-s-1) = -s by ring]
    unfold smoothedP
    rw [add_mul, sub_mul, ← tsum_mul_right]
    simp only [weightedRamp]
    rw [mul_comm (x : ℂ) (Real.log x : ℂ), mul_assoc, mul_assoc, hxw]
  obtain ⟨h0, v0⟩ := mellinLinear hs
  obtain ⟨h1, v1⟩ := mellinLogLinear hs
  obtain ⟨hJ, vprime⟩ := primeMellin_eq_jumpLog hs
  let C : ℂ := 1 + (Real.eulerMascheroniConstant : ℂ)
  have hc := h0.const_mul C
  refine ⟨hJ, (integrableOn_congr_fun e measurableSet_Ioi).2 ((hp.sub h1).add hc), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi e]
  change (∫ x, ((fun x => ∑' n, weightedRamp s n x) -
    (fun x => (Real.log x : ℂ) * (x : ℂ)^(-s))) x + C * (x : ℂ)^(-s) ∂μ) = _
  rw [integral_add (hp.sub h1) hc]
  simp only [Pi.sub_apply]
  rw [integral_sub hp h1, integral_const_mul]
  change (∫ x in Ioi 1, ∑' n, weightedRamp s n x) -
    (∫ x : ℝ in Ioi 1, (Real.log x : ℂ) * (x : ℂ)^(-s)) +
    C * (∫ x : ℝ in Ioi 1, (x : ℂ)^(-s)) = _
  rw [vprime, v0, v1]
  dsimp only [C]
  ring

#print axioms mellinLinear
#print axioms mellinLogLinear
#print axioms correctedMellin

end RHResearch
