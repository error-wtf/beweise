import VolterraCore
import GreenOrientation

open Complex Filter MeasureTheory Set
open scoped Topology

namespace RHHalfLineGluing

noncomputable def momentum (p : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) :=
  -I * (deriv u x + (p x : ℂ)*u x)

noncomputable def trace (q P k : ℝ) (u f : ℂ) :=
  q*(-normSq u + (1+k)/P*normSq f)

theorem reflected_amplitude_derivative {u : ℝ → ℂ} {du : ℂ} {t : ℝ}
    (h : HasDerivAt u du (-t)) : HasDerivAt (fun x => u (-x)) (-du) t := by
  simpa [Function.comp_def] using h.scomp t (hasDerivAt_id t).neg

theorem reflected_momentum {p : ℝ → ℝ} {u : ℝ → ℂ} {du : ℂ} {t : ℝ}
    (hp : p (-t) = -p t) (h : HasDerivAt u du (-t)) :
    momentum p (fun x => u (-x)) t = -momentum p u (-t) := by
  rw [momentum, momentum, (reflected_amplitude_derivative h).deriv, h.deriv, hp]
  push_cast
  ring

/-- The quadratic forms are those at the seam, with k(0)=0 and the sign flip on F. -/
theorem matched_origin_trace {θ : ℝ → ℂ} {α : ℂ} (p : ℝ → ℝ) (q P : ℝ)
    (hI : Integrable (fun (y : ℝ) => Complex.exp (I*α*y) * θ y) volume)
    (hzero : ∫ y : ℝ, Complex.exp (I*α*y) * θ y = 0) :
    trace q P 0 (volterraUminus θ α 0) (-momentum p (volterraUminus θ α) 0) =
      trace q P 0 (volterraUplus θ α 0) (momentum p (volterraUplus θ α) 0) := by
  have he : volterraUminus θ α = volterraUplus θ α :=
    funext (volterra_states_equal_at_zero hI hzero)
  rw [he]
  simp only [trace, normSq_neg]

/-- The repurposed boundary equality yields equality, not cancellation. -/
theorem same_sign_outward_not_cancellation {ML MR EL ER : ℝ → ℝ} {left right : ℝ}
    (hL : ∀ R ≥ 0, EL R = ML R - ML 0) (hR : ∀ R ≥ 0, ER R = MR R - MR 0)
    (hML : Tendsto ML atTop (𝓝 0)) (hMR : Tendsto MR atTop (𝓝 0))
    (hEL : Tendsto EL atTop (𝓝 left)) (hER : Tendsto ER atTop (𝓝 right))
    (matchOrigin : ML 0 = MR 0) (hpos : 0 < right) :
    left = right ∧ 0 < left+right := by
  have he := GreenOrientation.matched_outward_limits hL hR hML hMR hEL hER matchOrigin
  exact ⟨he, by linarith⟩

end RHHalfLineGluing
