import DynamicSchurEquivalence

open scoped Matrix
open DynamicSchurEquivalence

example (t : ℝ) : (pencil t).det = (t-1)*(t-3) := pencil_det t
example : separateRoot = 3/2 ∧ (pencil separateRoot).det ≠ 0 := static_schur_not_spectral_equiv
example : pivot 2 = 0 ∧ (pencil 2).det ≠ 0 := singular_not_root
example : (hiddenPencil 2).det = 0 ∧ hiddenPencil 2 *ᵥ (![0,1] : Fin 2 → ℝ) = 0 := singular_hidden_mode

#print axioms matrix_pencil_schur
#print axioms reconstruct_iff
#print axioms spectral_equivalence_at_regular_pivot
#print axioms pencil_det
#print axioms static_schur_not_spectral_equiv
#print axioms scalar_rational_at_regular_pivot
#print axioms singular_not_root
#print axioms singular_hidden_mode
