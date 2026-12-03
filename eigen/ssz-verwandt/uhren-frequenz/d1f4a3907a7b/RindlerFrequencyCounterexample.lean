import Mathlib

namespace RindlerFrequencyCounterexample

noncomputable def lapse (a c x : ℝ) : ℝ := 1 + a*x/c^2

/-- Pullback coefficient identity evaluated on an arbitrary tangent (dt, dx).
    The explicit Jacobian of the hyperbolic coordinate map is supplied separately. -/
theorem minkowski_pullback_coefficients (u c N dt dx : ℝ) :
    -(c*N*Real.cosh u*dt + Real.sinh u*dx)^2 +
      (c*N*Real.sinh u*dt + Real.cosh u*dx)^2 = -(c*N)^2*dt^2+dx^2 := by
  linear_combination (dx^2-(c*N)^2*dt^2) * Real.cosh_sq_sub_sinh_sq u

theorem redshift_nontrivial (a c x y : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hx : 0 < lapse a c x) (hxy : x < y) :
    0 < lapse a c x / lapse a c y ∧ lapse a c x / lapse a c y < 1 := by
  have h : lapse a c x < lapse a c y := by
    unfold lapse
    simpa only [add_comm] using add_lt_add_left
      (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy ha) (pow_pos hc 2)) 1
  have hy := hx.trans h
  exact ⟨div_pos hx hy, (div_lt_iff₀ hy).2 (by simpa using h)⟩

#print axioms minkowski_pullback_coefficients
#print axioms redshift_nontrivial
end RindlerFrequencyCounterexample
