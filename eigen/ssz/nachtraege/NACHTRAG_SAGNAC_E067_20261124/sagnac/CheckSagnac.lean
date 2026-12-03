import Sagnac_Emitter_Receiver_Kinematics

open SagnacKinematics

-- A nonzero exact control; the first positive returns are 6 and 3/2.
example : FirstReturn 12 (5 - 3) 6 ∧ FirstReturn 12 (5 + 3) (3 / 2) := by
  have h := first_returns (L := 12) (c := 5) (v := 3) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

example : (6 : ℝ) - 3 / 2 = 2 * 12 * 3 / (5^2 - 3^2) := by norm_num

example : detectorFactor 5 3 * ((6 : ℝ) - 3 / 2) = 18 / 5 := by
  have hs : Real.sqrt (1 - ((3 : ℝ) / 5)^2) = 4 / 5 := by
    rw [show 1 - ((3 : ℝ) / 5)^2 = (4 / 5)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold detectorFactor
  rw [hs]
  norm_num
