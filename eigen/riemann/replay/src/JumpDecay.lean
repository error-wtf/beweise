import JumpTransport
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

open Complex MeasureTheory Filter FourierTransform JumpTransfer RiemannXiKernel
open scoped Topology FourierTransform
namespace JumpDecay
noncomputable def tilt (b x : ℝ) : ℂ := exp (I * (I * (b : ℂ)) * x) * kernel x

theorem tilt_L1 (b : ℝ) : Integrable (tilt b) := (xi_fourier_kernel _).1

theorem asFourier (b u : ℝ) : D ((u : ℂ) + I*b) = 𝓕 (tilt b) (-u/(2*Real.pi)) := by
  rw [D, RHXiSeam.origin_jump, xiFourier, Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext x
  simp only [tilt, smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
  congr 2
  have he : -2 * Real.pi * x * (-u / (2 * Real.pi)) = u*x := by
    field_simp [Real.pi_ne_zero]
  rw [he, ofReal_mul]
  ring

theorem limit (b : ℝ) : Tendsto (fun u : ℝ => D ((u : ℂ) + I*b)) atTop (𝓝 0) := by
  simp_rw [asFourier]
  have hf := (Real.zero_at_infty_fourier (tilt b)).mono_left (atBot_le_cocompact (α := ℝ))
  exact hf.comp ((tendsto_div_const_atBot_of_pos (by positivity : 0 < 2*Real.pi)).2 tendsto_neg_atTop_atBot)

theorem noFloor (b : ℝ) : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℝ in atTop, c ≤ ‖D ((u : ℂ) + I*b)‖ := by
  rintro ⟨c, hc, hfloor⟩
  have hnorm : Tendsto (fun u : ℝ => ‖D ((u : ℂ) + I*b)‖) atTop (𝓝 0) := by simpa using (limit b).norm
  exact hc.not_ge (le_of_tendsto_of_tendsto tendsto_const_nhds hnorm hfloor)
#print axioms tilt_L1
#print axioms asFourier
#print axioms limit
#print axioms noFloor
end JumpDecay
