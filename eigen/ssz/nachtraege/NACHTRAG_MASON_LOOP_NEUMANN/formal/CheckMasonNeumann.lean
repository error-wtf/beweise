import MasonGeneral.Loop
import Neumann.Basic

open scoped BigOperators

-- Empty graphs use the empty product, not zero; no invertibility premise is needed.
example (A : Matrix (Fin 0) (Fin 0) ℤ) :
    (∑ l : Mason.LoopIdx 0, Mason.loopSign l * Mason.loopWeight A l) = 1 := by
  rw [← Mason.det_one_sub_eq_loop_sum, Matrix.det_fin_zero]

-- A singular one-vertex graph still satisfies the same polynomial identity.
example : (1 - (1 : Matrix (Fin 1) (Fin 1) ℤ)).det =
    ∑ l : Mason.LoopIdx 1, Mason.loopSign l * Mason.loopWeight (1 : Matrix (Fin 1) (Fin 1) ℤ) l :=
  Mason.det_one_sub_eq_loop_sum (1 : Matrix (Fin 1) (Fin 1) ℤ)

example : ¬IsUnit (1 - (1 : ℝ)) := by norm_num

example : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := Neumann.real_half_hasSum

#print axioms Mason.prod_one_sub_eq_sum_powerset
#print axioms Mason.mason_two_loop_sum
