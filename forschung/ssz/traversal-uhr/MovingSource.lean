import Mathlib
namespace MovingSource
/-- One spatial component of the momentum coefficient of a translating field;
    radial symmetry gives three equal diagonal entries. -/
theorem inertia {K c I V m N T : ℝ} (hc : 0 < c)
    (energy : K*(3*I)/2 = -V) (virial : 2*T+V=0) :
    m*N + K*I/c^2 = m*N + 4*T/(3*c^2) := by
  have h : 3*(K*I)=4*T := by linarith [show K*(3*I)=3*(K*I) by ring]
  field_simp; nlinarith [h]
/-- Remainder of the angular integrand is of fourth order, without fitting. -/
theorem angularRemainder (u b : ℝ) (h : 1-b^2*u^2 ≠ 0) :
    1/(1-b^2*u^2) - 1 - b^2*u^2 = b^4*u^4/(1-b^2*u^2) := by
  field_simp; ring
end MovingSource
#print axioms MovingSource.inertia
#print axioms MovingSource.angularRemainder
