module

import MasonFinite
import MasonSingular
import E067P5ActionBlock
import Mathlib.Tactic.NormNum

open E067MasonAlgebra MasonFinite MasonSingular

example : (10 : ℝ) / 15 = 2 / 3 := quotient_example
example : ∃! x : ℝ × ℝ, equations 0 1 0 3 5 x.1 x.2 :=
  unique_solution 0 1 0 3 5 (by norm_num [delta])

-- A singular block can be incompatible even if its right hand side is small.
example : ¬ ∃ x₁ x₂, equations 1 2 1 1 0 x₁ x₂ := by
  rintro ⟨x₁, x₂, h⟩
  have h' := (singular_pivot_left 1 2 1 1 0 x₁ x₂ (by norm_num) (by norm_num [delta])).1 h
  norm_num at h'

example : (block 0 0 0).rank = 0 := rank_zero_block
example : (block 1 2 1).rank = 1 := rank_one_singular 1 2 1 (by norm_num [delta]) (Or.inl (by norm_num))

#print axioms adjugate_two_sided
#print axioms nilpotent_two_sided
#print axioms quotient_example
#print axioms block_det
#print axioms unique_solution
#print axioms singular_pivot_left
#print axioms singular_pivot_right
#print axioms singular_zero_iff
#print axioms rank_zero_block
#print axioms rank_one_singular
#print axioms residual_amplification
#print axioms residual_component_bound
#print axioms E067P5ActionBlock.stationary_iff
#print axioms E067P5ActionBlock.unique_stationary
#print axioms E067P5ActionBlock.neutral_stationary_iff
