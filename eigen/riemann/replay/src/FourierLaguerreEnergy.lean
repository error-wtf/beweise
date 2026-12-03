import MellinFull
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

open MeasureTheory Set Real RealInnerProductSpace
open scoped FourierTransform SchwartzMap ComplexInnerProductSpace ContDiff

namespace RHResearch.FourierLaguerreEnergy

/-- Radian, rather than cycle-frequency, normalization. -/
noncomputable def radian (f : ℝ → ℂ) (τ : ℝ) : ℂ := 𝓕 f (τ / (2 * Real.pi))

theorem radian_integral (f : ℝ → ℂ) (τ : ℝ) :
    radian f τ = ∫ t : ℝ, Complex.exp ((↑(-τ*t : ℝ) : ℂ) * Complex.I) * f t := by
  unfold radian
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with t
  have he : -2 * π * t * (τ / (2 * π)) = -τ * t := by
    field_simp [Real.pi_ne_zero]
  rw [he, smul_eq_mul]

private theorem fourier_pair (f : ℝ → ℂ) (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, g x * 𝓕 f x) = ∫ x, 𝓕 g x * f x := by
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
    (ContinuousLinearMap.mul ℂ ℂ) (e := Real.fourierChar) (μ := (volume : Measure ℝ))
    (L := innerₗ ℝ) Real.continuous_fourierChar
    (continuous_inner : Continuous fun p : ℝ × ℝ => @inner ℝ ℝ _ p.1 p.2) hf
    (g.integrable (μ := volume))
  have hs : (innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ).flip = innerₗ ℝ := by
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    change @inner ℝ ℝ _ y x = @inner ℝ ℝ _ x y
    exact real_inner_comm _ _
  rw [hs] at h
  rw [SchwartzMap.fourier_coe]
  change (∫ x, 𝓕 f x * g x) = ∫ x, f x * 𝓕 (g : ℝ → ℂ) x at h
  simpa only [mul_comm (𝓕 f _) (g _), mul_comm (f _) (𝓕 (g : ℝ → ℂ) _)] using h

/-- The pointwise integral and the Hilbert-space transform have the same representative. -/
theorem fourier_ae (f : ℝ → ℂ) (hf : Integrable f) (h2 : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h2.toLp f) : Lp ℂ 2 volume) := by
  let F : Lp ℂ 2 volume := h2.toLp f
  have hd (g : 𝓢(ℝ, ℂ)) : (∫ x, g x * 𝓕 f x) = ∫ x, g x * (𝓕 F : Lp ℂ 2 volume) x := by
    have H := congrArg (fun (T : 𝓢'(ℝ, ℂ)) => T g) (Lp.fourier_toTemperedDistribution_eq F)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at H
    rw [fourier_pair f hf g, ← H]
    apply integral_congr_ae
    filter_upwards [h2.coeFn_toLp] with x hx
    rw [show F x = f x from hx]
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf).locallyIntegrable
  · exact (Lp.memLp (𝓕 F)).locallyIntegrable (by norm_num)
  · intro g hg hc
    have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
    have hg' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
    simpa [Complex.real_smul] using hd (hc'.toSchwartzMap hg')

private theorem energy_Lp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def]
  change _ = Complex.reCLM (∫ x, @inner ℂ ℂ _ (f x) (f x))
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner f f)]
  simp [norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Plancherel for the literal pointwise radian-frequency integral. -/
theorem radianPlancherel (f : ℝ → ℂ) (hf : Integrable f) (h2 : MemLp f 2) :
    (∫ τ, ‖radian f τ‖ ^ 2) = (2 * Real.pi) * ∫ t, ‖f t‖ ^ 2 := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hs := Measure.integral_comp_div (fun u : ℝ => ‖𝓕 f u‖ ^ 2) (2 * Real.pi)
  change (∫ τ, ‖radian f τ‖ ^ 2) = _ at hs
  rw [hs, abs_of_pos hπ, smul_eq_mul]
  congr 1
  calc
    (∫ u, ‖𝓕 f u‖ ^ 2) = ∫ u, ‖(𝓕 (h2.toLp f) : Lp ℂ 2 volume) u‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [fourier_ae f hf h2] with u hu
      rw [hu]
    _ = ‖𝓕 (h2.toLp f)‖ ^ 2 := energy_Lp _
    _ = ‖h2.toLp f‖ ^ 2 := by rw [Lp.norm_fourier_eq]
    _ = ∫ t, ‖f t‖ ^ 2 := by
      rw [← energy_Lp]
      apply integral_congr_ae
      filter_upwards [h2.coeFn_toLp] with t ht
      rw [ht]

/-- Coefficients of exp(-y w/(1-w)), including order zero. -/
noncomputable def laguerreMinusOne (k : ℕ) (y : ℝ) : ℝ :=
  if k = 0 then 1 else ∑ j ∈ Finset.range k,
    ((k-1).choose j : ℝ) * (-y)^(j+1) / ((j+1).factorial : ℝ)

noncomputable def signal (k : ℕ) : ℝ → ℂ := (Ici (0 : ℝ)).indicator fun t =>
  smoothedP (Real.exp t) * (Real.exp (-(3/2 : ℝ)*t) * laguerreMinusOne k (2*t) : ℝ)

noncomputable def coeff (k : ℕ) (τ : ℝ) : ℂ := radian (signal k) τ

theorem coeffIntegral (k : ℕ) (τ : ℝ) :
    coeff k τ = ∫ t in Ici (0 : ℝ),
      Complex.exp ((↑(-τ*t : ℝ) : ℂ) * Complex.I) *
      (smoothedP (Real.exp t) * (Real.exp (-(3/2 : ℝ)*t) * laguerreMinusOne k (2*t) : ℝ)) := by
  rw [coeff, radian_integral, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ici (0 : ℝ)
  · simp [signal, ht]
  · simp [signal, ht]

theorem coeffPlancherel (k : ℕ) (h1 : Integrable (signal k)) (h2 : MemLp (signal k) 2) :
    (∫ τ, ‖coeff k τ‖ ^ 2) = (2 * Real.pi) * ∫ t, ‖signal k t‖ ^ 2 :=
  radianPlancherel _ h1 h2

#print axioms radian_integral
#print axioms fourier_ae
#print axioms radianPlancherel
#print axioms coeffIntegral
#print axioms coeffPlancherel

end RHResearch.FourierLaguerreEnergy
