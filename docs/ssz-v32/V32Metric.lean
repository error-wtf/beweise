import Mathlib
namespace SSZ.V32

/-- D is exp(y), V is the spatial volume density. -/
theorem reconstruction {D N V H : ℝ} (hd : 0 < D) (hn : 0 < N)
    (ht : V / N = 1 / D^4) (hp : N * V = 1 / D^2)
    (hs : N * V * H = 1) : N = D ∧ H = D^2 := by
  rw [hp] at hs
  field_simp at ht hp hs
  have he : N^2 = D^2 := by
    calc
      N^2 = N * (V * D^4) := by rw [ht]; ring
      _ = (V * N * D^2) * D^2 := by ring
      _ = D^2 := by rw [hp]; ring
  exact ⟨by nlinarith, by linarith⟩

/-- Exact polynomial remainder for u = w-w². -/
theorem areal_jet (w : ℝ) :
    1 - 2*(w-w^2) + 3*(w-w^2)^2 =
    1 - 2*w + 5*w^2 + w^3*(3*w-6) := by ring

theorem isotropic_jet (w : ℝ) :
    1 + (-2*w) + (-2*w)^2/2 = 1 - 2*w + 2*w^2 := by ring

theorem perihelion_factors :
    (2+2*1-(5/2:ℝ))/3 = 1/2 ∧ (2+2*1-(1:ℝ))/3 = 1 := by norm_num

end SSZ.V32
