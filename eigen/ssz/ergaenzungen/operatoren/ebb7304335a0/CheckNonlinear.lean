import SSZNonlinearDecoupling

open SSZNonlinearDecoupling

example (b : ℝ) : deriv (coupling b) 0 = 0 ∧ deriv (deriv (coupling b)) 0 = 2*b :=
  ⟨first_zero b, second_at_zero b⟩
example : deriv (coupling 1) 0 = 0 ∧ coupling 1 1 ≠ coupling 1 0 := first_order_not_exact

#print axioms first_zero
#print axioms second_at_zero
#print axioms extrema_by_sign
#print axioms zero_neighborhood_iff
#print axioms first_order_not_exact
