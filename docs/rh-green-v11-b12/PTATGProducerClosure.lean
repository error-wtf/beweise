import Mathlib
namespace GreenV11.B12
theorem coupled (S L A : ℝ) : (S-A)+(L+A) = S+L := by ring
theorem signed_block (x y : ℝ) :
    (x+y)^2 = x^2 + y^2 + 2*x*y := by ring
theorem deficit (x y B : ℝ) (hb : 0 ≤ B)
    (h : x^2+y^2+2*x*y ≤ B^2) : -B ≤ x+y := by
  rw [← signed_block] at h
  nlinarith
theorem shell (A : Finset ℕ) (T : ℝ → ℝ) (X Y C : ℝ) (hy : 0 < Y)
    (hc : 0 ≤ C) (hp : ∀ p ∈ A, Y ≤ (p:ℝ))
    (ht : ∀ p ∈ A, |T (X/p)| ≤ C) :
    |∑ p ∈ A, T (X/p)/p| ≤ A.card * (C/Y) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro p h
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) p)]
  exact (div_le_div_of_nonneg_right (ht p h) (Nat.cast_nonneg p)).trans
    (div_le_div_of_nonneg_left hc hy (hp p h))
end GreenV11.B12
