import rank2_main
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

#check @hasDerivAt_inv
#check @HasDerivAt.inv
#check @Real.deriv_exp
#check @Real.exp_pos
#check @Real.exp_ne_zero
example (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun y => y⁻¹) (-(x^2)⁻¹) x := hasDerivAt_inv hx
