import FourierLaguerreEnergy

open MeasureTheory Set Real

namespace RHResearch.FourierLaguerreEnergy

/-- The Cauchy–Schwarz step for [0,T], with the complementary tail exposed as a
separate hypothesis. The Fourier transform is the pointwise radian transform. -/
theorem cutoffAtZero (f : ℝ → ℂ) (hf : Integrable f) (h2 : MemLp f 2)
    {T tail : ℝ} (hT : 0 ≤ T)
    (htail : (∫ t in (Icc 0 T)ᶜ, ‖f t‖) ≤ tail) :
    ‖radian f 0‖ ≤ Real.sqrt T *
      Real.sqrt ((∫ τ, ‖radian f τ‖ ^ 2) / (2 * Real.pi)) + tail := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let _ : IsFiniteMeasure μ := ⟨by simp [μ, Real.volume_Icc]⟩
  have he : Integrable (fun t => ‖f t‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2
  have ha : MemLp f (ENNReal.ofReal 2) μ := by
    simpa using h2.mono_measure (Measure.restrict_le_self (s := Icc 0 T))
  have hb : MemLp (fun _ : ℝ => (1 : ℂ)) (ENNReal.ofReal 2) μ := memLp_const _
  have hc := integral_mul_norm_le_Lp_mul_Lq (μ := μ) Real.HolderConjugate.two_two ha hb
  have hlen : (∫ _ : ℝ, (1 : ℝ) ∂μ) = T := by
    simp [μ, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal hT]
  simp only [norm_one, mul_one, Real.rpow_two, one_pow, ← Real.sqrt_eq_rpow, hlen] at hc
  have hm : (∫ t, ‖f t‖ ^ 2 ∂μ) ≤ ∫ t, ‖f t‖ ^ 2 :=
    integral_mono_measure Measure.restrict_le_self (Filter.Eventually.of_forall fun _ => sq_nonneg _) he
  have hz : radian f 0 = ∫ t, f t := by simp [radian_integral]
  have hp := radianPlancherel f hf h2
  have hp0 : 2 * Real.pi ≠ 0 := by positivity
  rw [hp, mul_comm (2 * Real.pi), mul_div_cancel_right₀ _ hp0, hz]
  calc
    _ ≤ ∫ t, ‖f t‖ := norm_integral_le_integral_norm _
    _ = (∫ t, ‖f t‖ ∂μ) + ∫ t in (Icc 0 T)ᶜ, ‖f t‖ :=
      (integral_add_compl measurableSet_Icc hf.norm).symm
    _ ≤ Real.sqrt T * Real.sqrt (∫ t, ‖f t‖ ^ 2) + tail := by
      apply add_le_add _ htail
      rw [mul_comm]
      apply hc.trans
      gcongr

theorem coeffCutoff12 (k : ℕ) (h1 : Integrable (signal k)) (h2 : MemLp (signal k) 2)
    {tail : ℝ} (htail : (∫ t in (Icc 0 (12 * (k : ℝ)))ᶜ, ‖signal k t‖) ≤ tail) :
    ‖coeff k 0‖ ≤ Real.sqrt (12 * (k : ℝ)) *
      Real.sqrt ((∫ τ, ‖coeff k τ‖ ^ 2) / (2 * Real.pi)) + tail :=
  cutoffAtZero (signal k) h1 h2 (by positivity) htail

#print axioms cutoffAtZero
#print axioms coeffCutoff12

end RHResearch.FourierLaguerreEnergy
