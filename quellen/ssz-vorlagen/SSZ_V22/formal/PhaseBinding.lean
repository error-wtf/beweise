import Mathlib
namespace SSZ.V22
-- Drafts: not kernel checked. Algebraic identities only.
theorem radial_gap (x : ℝ) (hx : x ≠ 0) :
    (2 / x + x^2) / 3 - 1 = (x-1)^2*(x+2)/(3*x) := by
  field_simp [hx] <;> ring

theorem radial_gap_nonneg (x : ℝ) (hx : 0 < x) :
    0 ≤ (x-1)^2*(x+2)/(3*x) := by positivity

theorem stress_cancel (Er Es : ℝ) (h : Er = 2*Es) :
    Er/3 - 2*Es/3 = 0 := by rw [h]; ring

theorem energy_fraction (Er Es : ℝ) (h : Er = 2*Es) :
    3*Er = 2*(Er+Es) := by rw [h]; ring

theorem mode_energy_rate (q v k : ℝ) :
    v*(-k*q) + k*q*v = 0 := by ring

theorem equilibrium_scale (B R p : ℝ) (hp : p ≠ 0) :
    2*(B/p^3)*(p*R)^3 = 2*B*R^3 := by
  field_simp [hp] <;> ring
end SSZ.V22
