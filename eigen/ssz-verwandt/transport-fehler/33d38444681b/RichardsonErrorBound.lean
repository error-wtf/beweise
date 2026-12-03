import Mathlib

namespace RichardsonErrorBound

noncomputable def extrapolate (s coarse fine : ℝ) : ℝ := (s * fine - coarse) / (s-1)

theorem cancel_and_bound (s exactValue lead ec ef Bc Bf : ℝ)
    (hs : 1 < s) (hc : |ec| ≤ Bc) (hf : |ef| ≤ Bf) :
    |extrapolate s (exactValue+lead+ec) (exactValue+lead/s+ef) - exactValue|
       ≤ (s*Bf+Bc)/(s-1) := by
  have hsp : 0 < s := by linarith
  have hd : 0 < s-1 := sub_pos.mpr hs
  have e : extrapolate s (exactValue+lead+ec) (exactValue+lead/s+ef) - exactValue
      = (s*ef-ec)/(s-1) := by
    unfold extrapolate
    field_simp [hsp.ne', hd.ne']
    <;> ring
  rw [e, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  calc
    |s*ef-ec| ≤ |s*ef|+|ec| := by simpa using abs_sub_le (s*ef) 0 ec
    _ = s*|ef|+|ec| := by rw [abs_mul, abs_of_pos hsp]
    _ ≤ s*Bf+Bc := add_le_add (mul_le_mul_of_nonneg_left hf hsp.le) hc

end RichardsonErrorBound
