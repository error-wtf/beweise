import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Exact logarithmic saturation potential, natural units. -/
noncomputable def saturatingPotential (m2 lam b u : ℝ) : ℝ :=
    m2*u + lam/b*Real.log (1+b*u)

noncomputable def attractivePart (lam b u : ℝ) : ℝ :=
    lam*u-lam/b*Real.log (1+b*u)

theorem potential_lower (m2 lam b u : ℝ)
    (hl : 0 ≤ lam) (hb : 0 < b) (hu : 0 ≤ u) :
    m2*u ≤ saturatingPotential m2 lam b u := by
  have h1 : 1 ≤ 1+b*u := by nlinarith [mul_nonneg hb.le hu]
  have hlog : 0 ≤ Real.log (1+b*u) := Real.log_nonneg h1
  unfold saturatingPotential
  have hp := mul_nonneg (div_nonneg hl hb.le) hlog
  linarith

theorem potential_upper (m2 lam b u : ℝ)
    (hl : 0 ≤ lam) (hb : 0 < b) (hu : 0 ≤ u) :
    saturatingPotential m2 lam b u ≤ (m2+lam)*u := by
  have hbu : 0 ≤ b*u := mul_nonneg hb.le hu
  have hpos : 0 < 1+b*u := by linarith
  have hlog : Real.log (1+b*u) ≤ b*u := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have h := mul_le_mul_of_nonneg_left hlog (div_nonneg hl hb.le)
  have he : lam/b*(b*u)=lam*u := by field_simp [ne_of_gt hb] <;> ring
  rw [he] at h
  unfold saturatingPotential
  linarith

theorem potential_attraction_identity (m2 lam b u : ℝ) :
    (m2+lam)*u-saturatingPotential m2 lam b u = attractivePart lam b u := by
  unfold saturatingPotential attractivePart
  ring

theorem attraction_nonnegative (lam b u : ℝ)
    (hl : 0 ≤ lam) (hb : 0 < b) (hu : 0 ≤ u) :
    0 ≤ attractivePart lam b u := by
  rw [← potential_attraction_identity 0 lam b u]
  exact sub_nonneg.mpr (potential_upper 0 lam b u hl hb hu)

theorem attraction_linear_bound (lam b u : ℝ)
    (hl : 0 ≤ lam) (hb : 0 < b) (hu : 0 ≤ u) :
    attractivePart lam b u ≤ lam*u := by
  rw [← potential_attraction_identity 0 lam b u]
  have h := potential_lower 0 lam b u hl hb hu
  linarith

end SSZPaper

#print axioms SSZPaper.potential_lower
#print axioms SSZPaper.potential_upper
#print axioms SSZPaper.potential_attraction_identity
#print axioms SSZPaper.attraction_nonnegative
#print axioms SSZPaper.attraction_linear_bound
