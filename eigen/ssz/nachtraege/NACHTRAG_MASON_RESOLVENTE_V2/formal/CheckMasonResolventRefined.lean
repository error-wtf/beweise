import MasonResolventRefined

open Matrix MasonResolventRefined

example : (Matrix.of ![![5, -5], ![2, 1]] : Matrix (Fin 2) (Fin 2) ℝ).det = 15 :=
  sample_det

example : ∃! X : Matrix (Fin 2) (Fin 1) ℝ,
    (Matrix.of ![![5, -5], ![2, 1]] : Matrix (Fin 2) (Fin 2) ℝ) * X =
      (Matrix.of ![![5], ![1]] : Matrix (Fin 2) (Fin 1) ℝ) :=
  mason_instance_unique_response

example (X : Matrix (Fin 2) (Fin 1) ℝ)
    (h : (Matrix.of ![![5, -5], ![2, 1]] : Matrix (Fin 2) (Fin 2) ℝ) * X =
      (Matrix.of ![![5], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)) :
    X 0 0 = (10 : ℝ) / 15 ∧ X 0 0 = 2 / 3 ∧ X 1 0 = -(1 / 3) :=
  mason_instance_two_thirds_exact X h

-- The original system does not give the swapped quotient.
example (X : Matrix (Fin 2) (Fin 1) ℝ) (h : sampleMatrix * X = sampleRhs) :
    X 0 0 ≠ (3 : ℝ) / 2 := by
  rw [(mason_instance_two_thirds_exact X h).2.1]
  norm_num

example {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (K : Matrix n n R) (N : ℕ) (h : K ^ (N + 1) = 0) :
    (1 - K) * (∑ k ∈ Finset.range (N + 1), K ^ k) = 1 ∧
      (∑ k ∈ Finset.range (N + 1), K ^ k) * (1 - K) = 1 :=
  mason_nilpotent_inverse_two_sided K N h

private def nilpotentExample : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; 0, 0]

private theorem nilpotentExample_square : nilpotentExample ^ (1 + 1 : ℕ) = 0 := by
  rw [show (1 + 1 : ℕ) = 2 by decide, pow_two]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [nilpotentExample, Matrix.mul_apply, Fin.sum_univ_two]

example : nilpotentExample ≠ 0 := by
  intro h
  have hv := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 1) h
  norm_num [nilpotentExample] at hv

example : finiteSum nilpotentExample 1 = 1 + nilpotentExample := by
  simp [finiteSum, Finset.sum_range_succ]

example : finiteSum nilpotentExample 0 ≠ 1 + nilpotentExample := by
  intro h
  have hv := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 1) h
  norm_num [finiteSum, nilpotentExample, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at hv

example (X B : Matrix (Fin 2) (Fin 3) ℤ) :
    (1 - nilpotentExample) * X = B ↔ X = finiteSum nilpotentExample 1 * B :=
  mason_nilpotent_solve_iff nilpotentExample 1 nilpotentExample_square X B

example : (1 - (0 : Matrix (Fin 2) (Fin 2) ℤ)) * finiteSum 0 0 = 1 :=
  (mason_nilpotent_inverse_two_sided (0 : Matrix (Fin 2) (Fin 2) ℤ) 0 (by simp)).1

example : finiteSum nilpotentExample 1 = finiteSum nilpotentExample 2 := by
  apply mason_nilpotent_sum_independent nilpotentExample 1 2 nilpotentExample_square
  have h2 : nilpotentExample ^ 2 = 0 := nilpotentExample_square
  rw [pow_succ, h2, zero_mul]

#print axioms sample_det
#print axioms sample_solution_iff
#print axioms mason_instance_unique_response
#print axioms mason_instance_two_thirds_exact
#print axioms mason_nilpotent_inverse_two_sided
#print axioms mason_nilpotent_solve_iff
#print axioms mason_nilpotent_sum_independent
