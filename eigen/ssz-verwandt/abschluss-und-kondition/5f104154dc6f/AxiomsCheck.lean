import RecursiveOperatorClosure

/-! Axiom gate: every main theorem of the extension must depend ONLY on the
default axioms [propext, Classical.choice, Quot.sound]. Any `sorryAx`,
`Classical.choice`-free requirement is not imposed (choice is a default
axiom), but `sorryAx` or custom axioms FAIL this gate. -/

#print axioms RecursiveOperatorClosure.solver_existence_unique
#print axioms RecursiveOperatorClosure.solver_tendsto
#print axioms RecursiveOperatorClosure.truncation_bound
#print axioms RecursiveOperatorClosure.truncation_step_contracts
#print axioms RecursiveOperatorClosure.residual_bound
#print axioms RecursiveOperatorClosure.counterexample_without_strictness
#print axioms RecursiveOperatorClosure.contractingWith_affine
#print axioms RecursiveOperatorClosure.affine_isFixedPt
#print axioms RecursiveOperatorClosure.affine_fixedPoint_eq
#print axioms RecursiveOperatorClosure.affine_closure_tendsto
#print axioms RecursiveOperatorClosure.normalized_closure_fixedPoint
#print axioms RecursiveOperatorClosure.normalized_closure_tendsto
