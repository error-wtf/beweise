import MasonGeneral.Loop

-- Axiom audit of the main results (expects only propext, Classical.choice,
-- Quot.sound -- the standard Lean axioms; `sorryAx` must NOT appear).
#print axioms Mason.det_one_sub_eq_sum_marked
#print axioms Mason.det_one_sub_eq_loop_sum
#print axioms Mason.toLoops_bijective
#print axioms Mason.sign_eq_neg_one_pow_add
