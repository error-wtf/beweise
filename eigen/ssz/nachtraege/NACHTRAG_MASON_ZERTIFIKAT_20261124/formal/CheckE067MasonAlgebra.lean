module

import E067MasonAlgebra
import Mathlib.Tactic.NormNum

open E067MasonAlgebra

-- Invertible by determinant, but the diagonal normalization is unavailable.
example : equations 0 1 0 3 5 5 3 := by norm_num [equations]
example : delta 0 1 0 ≠ 0 := by norm_num [delta]

-- Nonzero diagonals do not exclude a unit feedback loop.
example : loopGain 1 2 1 = 1 ∧ delta 1 2 1 = 0 := by
  norm_num [loopGain, delta]

-- Both signs matter: at (1,1,1) with RHS (3,0), the second component is -1.
example : mason₂ 1 1 1 3 0 = -1 := by norm_num [mason₂, loopGain]
example : ¬ equations 1 1 1 3 0 2 1 := by norm_num [equations]

#print axioms direct_solve_iff
#print axioms feedback_solve_iff
#print axioms action_stationarity_iff
#print axioms characteristic_transfer
