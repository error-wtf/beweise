import SSZMultiFieldSpectral

open scoped Matrix
open SSZMultiFieldSpectral

example {ι : Type*} [Fintype ι] (T S : Matrix ι ι ℝ) (x : ι → ℝ) (t : ℝ)
    (hS : 0 < x ⬝ᵥ (S *ᵥ x)) (hST : x ⬝ᵥ (S *ᵥ x) ≤ x ⬝ᵥ (T *ᵥ x))
    (hx : S *ᵥ x = t • (T *ᵥ x)) :
    t = (x ⬝ᵥ (S *ᵥ x)) / (x ⬝ᵥ (T *ᵥ x)) ∧ 0 < t ∧ t ≤ 1 :=
  generalized_mode_bounds T S x t hS hST hx

#print axioms generalized_rayleigh_quotient
#print axioms generalized_mode_bounds
