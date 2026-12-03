import E067_LEAN_B_Reduction
open E067LeanB
example : P22 1 2 3 4 = 0 := P22_vanishes 1 2 3 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
example : (1 : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ * ((5:ℝ) • 1) = (5:ℝ) • 1 := luminal_instance 1 5 (by simp)
