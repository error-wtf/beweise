import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open Finset

namespace RHResearch.MoebiusBlockEnergy

/-- The cross term with the block mean vanishes exactly. -/
theorem centered {ι : Type*} (s : Finset ι) (r : ι → ℝ) (b : ℝ)
    (hb : ∑ i ∈ s, r i = (s.card : ℝ) * b) :
    ∑ i ∈ s, (r i)^2 = (s.card : ℝ) * b^2 + ∑ i ∈ s, (r i - b)^2 := by
  have hw : (∑ i ∈ s, (r i - b)^2) =
      (∑ i ∈ s, (r i)^2) - 2 * b * (∑ i ∈ s, r i) + (s.card : ℝ) * b^2 := by
    calc
      _ = ∑ i ∈ s, ((r i)^2 - (2*b)*r i + b^2) := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [hw, hb]
  ring

/-- Ordered pairs, including the zero diagonal. -/
theorem orderedPairs {ι : Type*} (s : Finset ι) (r : ι → ℝ) (b : ℝ)
    (hb : ∑ i ∈ s, r i = (s.card : ℝ) * b) :
    (∑ i ∈ s, ∑ j ∈ s, (r i - r j)^2) =
      2 * (s.card : ℝ) * ∑ i ∈ s, (r i - b)^2 := by
  have inner (i : ι) : (∑ j ∈ s, (r i - r j)^2) =
      (s.card : ℝ) * (r i)^2 - (2 * r i) * (∑ j ∈ s, r j) + ∑ j ∈ s, (r j)^2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  have middle : (∑ i ∈ s, (2 * r i) * (∑ j ∈ s, r j)) = 2 * (∑ i ∈ s, r i)^2 := by
    calc
      _ = ∑ i ∈ s, (2 * (∑ j ∈ s, r j)) * r i := by
        apply sum_congr rfl
        intro i _
        ring
      _ = _ := by rw [← mul_sum]; ring
  simp only [inner, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [middle, hb, centered s r b hb]
  ring

end RHResearch.MoebiusBlockEnergy

#print axioms RHResearch.MoebiusBlockEnergy.centered
#print axioms RHResearch.MoebiusBlockEnergy.orderedPairs
