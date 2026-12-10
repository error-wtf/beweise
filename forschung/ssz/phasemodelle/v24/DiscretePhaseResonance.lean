import Mathlib

namespace SSZ.V24

-- Algebraic drafts only; kernel replay required.
def anisotropy (x y : ℝ) : ℝ := x^4 - 6*x^2*y^2 + y^4

theorem quarter_invariance (x y : ℝ) : anisotropy (-y) x = anisotropy x y := by
  unfold anisotropy
  ring

theorem noncontinuous_example : anisotropy 1 0 ≠ anisotropy (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) := by
  have h : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  unfold anisotropy
  nlinarith [sq_nonneg ((Real.sqrt 2)^2 - 2)]

theorem harmonic_scaling (a x y : ℝ) : anisotropy (a*x) (a*y) = a^4 * anisotropy x y := by
  unfold anisotropy
  ring

theorem angular_source (x y : ℝ) :
    -y*(4*x^3-12*x*y^2)+x*(-12*x^2*y+4*y^3) = 16*x*y*(y^2-x^2) := by ring

theorem complete_square (m l g s : ℝ) (hg : g ≠ 0) :
    m^2*s-l*s^2+g*s^3 = s*(g*(s-l/(2*g))^2 + (m^2-l^2/(4*g))) := by
  field_simp
  ring

theorem quartic_control (m g s : ℝ) (hm : 0 ≤ m) (hg : 0 ≤ g) :
    2*m*Real.sqrt g*s ≤ m^2+g*s^2 := by
  have _hm := hm
  have h := Real.sq_sqrt hg
  nlinarith [sq_nonneg (m-Real.sqrt g*s)]

end SSZ.V24
