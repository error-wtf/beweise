import SSZCounterexamples
import TraversalRecurrenceScope

open SSZCounterexamples TraversalRecurrenceScope

example : (∀ w kr : ℝ, anisotropic w kr 0 0 = metric w kr 0 0) ∧
    metric 1 0 1 0 = 0 ∧ anisotropic 1 0 1 0 ≠ 0 := radial_not_full_cone

example : (∀ x y t : ℝ, coupledForm (x+t) (y-t) = coupledForm x y) ∧
    coupledForm 0 1 ≠ coupledForm 0 0 := diagonal_is_not_dof_count

example : (∀ x y : ℝ, sqNorm (step (1/2) (x,y)) = sqNorm (x,y)) → False := by
  intro h
  have he := (step_is_euclidean_iff (1/2)).mp h
  norm_num at he

example (n : ℕ) : (step 1)^[n] ((1,0) : ℝ × ℝ) = ((n : ℝ)+1, (n : ℝ)) := endpoint_growth n

#print axioms radial_not_full_cone
#print axioms diagonal_is_not_dof_count
#print axioms positive_diagonal_indefinite
#print axioms real_root_defective
#print axioms step_is_euclidean_iff
#print axioms conserved_form
#print axioms form_pos
#print axioms endpoint_growth
