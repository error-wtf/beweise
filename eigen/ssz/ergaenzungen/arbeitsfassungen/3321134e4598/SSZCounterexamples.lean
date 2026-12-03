import Mathlib

/-! Counterexamples to generic inferences, not to a specified SSZ action. -/
namespace SSZCounterexamples

noncomputable def metric (w kr ka kb : ℝ) := w^2 - kr^2 - ka^2 - kb^2
noncomputable def anisotropic (w kr ka kb : ℝ) := w^2 - kr^2 - 4*ka^2 - kb^2

theorem radial_not_full_cone : (∀ w kr : ℝ, anisotropic w kr 0 0 = metric w kr 0 0) ∧
    metric 1 0 1 0 = 0 ∧ anisotropic 1 0 1 0 ≠ 0 := by
  constructor
  · intro w kr
    simp [metric, anisotropic]
  · norm_num [metric, anisotropic]

noncomputable def coupledForm (x y : ℝ) := (x+y)^2

/-- The second coordinate projection is not an equivalence, yet there is a null direction. -/
theorem diagonal_is_not_dof_count : (∀ x y t : ℝ, coupledForm (x+t) (y-t) = coupledForm x y) ∧
    coupledForm 0 1 ≠ coupledForm 0 0 := by
  constructor
  · intro x y t
    unfold coupledForm
    ring
  · norm_num [coupledForm]

noncomputable def kinetic (x y : ℝ) := x*x + 4*x*y + y*y

theorem positive_diagonal_indefinite : 0 < kinetic 1 0 ∧ 0 < kinetic 0 1 ∧ kinetic 1 (-1) < 0 := by
  norm_num [kinetic]

/-- For [[1,1],[0,1]], the entire real eigenspace lies on the first axis. -/
theorem real_root_defective :
    (∀ l : ℝ, (1-l)^2 = 0 ↔ l = 1) ∧
    (∀ l x y : ℝ, (x,y) ≠ (0,0) → x+y = l*x → y = l*y → l = 1 ∧ y = 0) := by
  constructor
  · intro l
    constructor
    · intro h
      have hh : 1-l=0 := sq_eq_zero_iff.mp h
      linarith
    · intro h
      norm_num [h]
  · intro l x y hn h₁ h₂
    by_cases hy : y = 0
    · have hx : x ≠ 0 := fun hx => hn (by simp [hx,hy])
      rw [hy,add_zero] at h₁
      have ht : (l-1)*x=0 := by linarith
      have hh := (mul_eq_zero.mp ht).resolve_right hx
      exact ⟨by linarith, hy⟩
    · have ht : (l-1)*y=0 := by linarith
      have hh := (mul_eq_zero.mp ht).resolve_right hy
      have he : l=1 := by linarith
      rw [he, one_mul] at h₁
      exact ⟨he, by linarith⟩

end SSZCounterexamples
