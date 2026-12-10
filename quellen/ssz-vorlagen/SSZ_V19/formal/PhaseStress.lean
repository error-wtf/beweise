import Mathlib

namespace SSZ.V19
-- Unreplayed algebraic fragments, not a certified physical model.
theorem null_coefficient (a : ℝ) (h : 1 + a / 4 = 0) : a = -4 := by linarith

theorem full_extension_diagonal (b : ℝ) (h : 1 + 2 * b = 0) : b = -1 / 2 := by linarith

theorem relative_entry : (4 : ℚ) / 3 - 1 / 3 = 1 := by norm_num

theorem null_off_diagonal : -(1 : ℚ) / 3 - 1 = -4 / 3 := by norm_num

theorem trace_radiation (u : ℝ) : -u + 3 * (u / 3) = 0 := by ring

theorem enthalpy (u : ℝ) : u + u / 3 = 4 * u / 3 := by ring

theorem boost_flux (u γ β : ℝ) : γ^2 * β * (u + u / 3) = 4 / 3 * u * γ^2 * β := by ring

theorem pair_cone (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^2 + y^2 - (x+y)^2 ≤ 0 := by nlinarith [mul_nonneg hx hy]

theorem third_norm : (1 : ℚ)/4 + 3/4 * (-1/3)^3 = 2/9 := by norm_num

theorem fourth_norm : (1 : ℚ)/4 + 3/4 * (-1/3)^4 - 1/5 = 8/135 := by norm_num
end SSZ.V19
