import Mathlib

/-! Real single-mode transfer of the D0 two-time recurrence. This state space is
not the two-coin channel Hilbert space. No equivalence of those spaces is assumed. -/
namespace TraversalRecurrenceScope

noncomputable def step (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (2*a*p.1 - p.2, p.1)
noncomputable def sqNorm (p : ℝ × ℝ) : ℝ := p.1^2 + p.2^2
noncomputable def form (a : ℝ) (p : ℝ × ℝ) : ℝ := sqNorm p - 2*a*p.1*p.2

theorem step_is_euclidean_iff (a : ℝ) :
    (∀ x y : ℝ, sqNorm (step a (x,y)) = sqNorm (x,y)) ↔ a = 0 := by
  constructor
  · intro h
    have h₁ := h 1 0
    norm_num [step, sqNorm] at h₁
    have hz : a^2 = 0 := by nlinarith
    exact sq_eq_zero_iff.mp hz
  · rintro rfl x y
    simp [step, sqNorm, add_comm]

theorem conserved_form (a x y : ℝ) : form a (step a (x,y)) = form a (x,y) := by
  simp only [form, step, sqNorm]
  ring

theorem form_pos {a x y : ℝ} (ha : |a| < 1) (hxy : (x,y) ≠ (0,0)) :
    0 < form a (x,y) := by
  have h₁ : -1 < a ∧ a < 1 := abs_lt.mp ha
  have h₂ : 0 < 1 - a^2 := by nlinarith [mul_pos (show 0 < 1-a by linarith) (show 0 < 1+a by linarith)]
  have hf : form a (x,y) = (x-a*y)^2 + (1-a^2)*y^2 := by
    simp only [form, sqNorm]
    ring
  rw [hf]
  by_cases hy : y = 0
  · have hx : x ≠ 0 := fun hx => hxy (by simp [hx,hy])
    simpa [hy] using (sq_pos_of_ne_zero hx)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos h₂ (sq_pos_of_ne_zero hy))

theorem endpoint_growth (n : ℕ) :
    (step 1)^[n] ((1,0) : ℝ × ℝ) = ((n : ℝ)+1, (n : ℝ)) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [step, Nat.cast_succ]
      congr 1
      ring

end TraversalRecurrenceScope
