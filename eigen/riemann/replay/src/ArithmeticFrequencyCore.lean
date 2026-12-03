import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Basic

open Finset

namespace RHResearch.ArithmeticFrequency

/-- The nonnegative envelope can be summed across disjoint blocks before squaring.
The hypothesis refers to the unsigned envelope, not the signed full-block coefficient. -/
theorem levelEnvelope {ι : Type*} (blocks : Finset ι) (c : ι → ℝ) (v : ι → ℝ)
    (H : ℝ) (h : ∀ i ∈ blocks, |c i| ≤ v i) (hH : ∑ i ∈ blocks, v i ≤ H) :
    ∑ i ∈ blocks, (c i)^2 ≤ H^2 := by
  have hn : ∀ i ∈ blocks, 0 ≤ v i := fun i hi => (abs_nonneg _).trans (h i hi)
  calc
    ∑ i ∈ blocks, (c i)^2 = ∑ i ∈ blocks, |c i|^2 := by simp only [sq_abs]
    _ ≤ ∑ i ∈ blocks, (v i)^2 := sum_le_sum (fun i hi => pow_le_pow_left₀ (abs_nonneg _) (h i hi) 2)
    _ ≤ (∑ i ∈ blocks, v i)^2 := sum_sq_le_sq_sum_of_nonneg hn
    _ ≤ H^2 := pow_le_pow_left₀ (sum_nonneg hn) hH 2

/-- Pointwise Cauchy–Schwarz for at most L prefix blocks; no sign assumption. -/
theorem prefixBlockBound {ι : Type*} (blocks : Finset ι) (w : ι → ℝ) (L : ℕ)
    (hL : blocks.card ≤ L) :
    (∑ i ∈ blocks, w i)^2 ≤ (L : ℝ) * ∑ i ∈ blocks, (w i)^2 := by
  have hc : (blocks.card : ℝ) ≤ L := by exact_mod_cast hL
  exact (sq_sum_le_card_mul_sum_sq (s := blocks) (f := w)).trans
    (mul_le_mul_of_nonneg_right hc (sum_nonneg (fun _ _ => sq_nonneg _)))

end RHResearch.ArithmeticFrequency

#print axioms RHResearch.ArithmeticFrequency.levelEnvelope
#print axioms RHResearch.ArithmeticFrequency.prefixBlockBound
