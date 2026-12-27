import Mathlib
namespace GreenV11.B12
noncomputable def moment (M : ℂ → ℂ) (j : ℕ) := (-1 : ℂ)^j * iteratedDeriv j M 0
theorem jet (a g : ℂ) (z : ℂ) :
    (-a^4*z-2*a^5*z^2)*(z-g*z^2) =
      -a^4*z^2+a^4*(g-2*a)*z^3+2*a^5*g*z^4 := by ring
theorem leading (a g L : ℝ) :
    -(0/L + 0/L^2 + (-2*a^4)/L^3 + (-6*a^4*(g-2*a))/L^4) =
      2*a^4/L^3 + 6*a^4*(g-2*a)/L^4 := by ring
end GreenV11.B12
