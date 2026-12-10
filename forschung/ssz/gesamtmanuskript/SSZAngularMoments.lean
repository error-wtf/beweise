import Mathlib

set_option autoImplicit false
noncomputable section

namespace SSZPaper.Angular

/-- Projections onto the four unnormalised tetrahedral directions.
    Physical projections are these divided by sqrt 3. -/
def rawMoment (k : ℕ) (x y z : ℝ) : ℝ :=
  ((x+y+z)^k+(x-y-z)^k+(-x+y-z)^k+(-x-y+z)^k)/4

theorem raw_moment_one (x y z : ℝ) : rawMoment 1 x y z = 0 := by
  unfold rawMoment
  ring

theorem raw_moment_two (x y z : ℝ) :
    rawMoment 2 x y z = x^2+y^2+z^2 := by
  unfold rawMoment
  ring

theorem raw_moment_three (x y z : ℝ) :
    rawMoment 3 x y z = 6*x*y*z := by
  unfold rawMoment
  ring

theorem raw_moment_four (x y z : ℝ) :
    rawMoment 4 x y z =
      3*(x^2+y^2+z^2)^2-2*(x^4+y^4+z^4) := by
  unfold rawMoment
  ring

theorem raw_moment_four_lower (x y z : ℝ)
    (h : x^2+y^2+z^2=1) : 1 ≤ rawMoment 4 x y z := by
  rw [raw_moment_four, h]
  nlinarith [sq_nonneg (x*y), sq_nonneg (y*z), sq_nonneg (x*z),
    congrArg (fun t : ℝ => t^2) h]

theorem raw_moment_four_upper (x y z : ℝ)
    (h : x^2+y^2+z^2=1) : rawMoment 4 x y z ≤ 7/3 := by
  rw [raw_moment_four, h]
  nlinarith [sq_nonneg (x^2-y^2), sq_nonneg (y^2-z^2),
    sq_nonneg (x^2-z^2), congrArg (fun t : ℝ => t^2) h]

theorem fourth_axis : rawMoment 4 1 0 0 / 9 = 1/9 := by
  norm_num [rawMoment]

theorem fourth_vertex (t : ℝ) (h : 3*t^2=1) :
    rawMoment 4 t t t / 9 = 7/27 := by
  rw [raw_moment_four]
  have ht : t^2=1/3 := by linarith
  have h4 : t^4=1/9 := by
    calc
      t^4 = (t^2)^2 := by ring
      _ = 1/9 := by rw [ht]; norm_num
  rw [ht, h4]
  norm_num

/-- Diagonal row identity of the square orthogonal evaluation matrix.
    The rank/orthogonality bridge is separate, not assumed as a theorem. -/
theorem equal_weight_from_row_norm (w : ℝ) (h : 4*w=1) :
    w=1/4 := by linarith

theorem tetra_angle_from_row_orthogonality (d : ℝ) (h : 1+3*d=0) :
    d= -1/3 := by linarith

theorem projection_series_fourth_difference :
    (1/5:ℝ)-1/9=4/45 := by norm_num

/-- Coefficients of the actual interception formula; not the
    geometric-projection series. -/
theorem interception_second_average (M2 : ℝ) (h : M2=1/3) :
    (1+M2)/2=2/3 := by linarith

theorem interception_fourth_average (M2 M4 : ℝ) (h : M2=1/3) :
    (3+6*M2-M4)/8=(5-M4)/8 := by linarith

theorem interception_quadratic (b mu t : ℝ)
    (h : (1-b^2)*t^2-2*b*mu*t-1=0) :
    (1-b^2)*t^2=1+2*b*mu*t := by linarith

theorem radiation_enthalpy (rho p : ℝ) (h : p=rho/3) :
    rho+p=4*rho/3 := by linarith

theorem radiation_boost (rho p gamma beta : ℝ) (h : p=rho/3) :
    gamma^2*beta*(rho+p)=4/3*gamma^2*beta*rho := by
  rw [h]
  ring

/-- Full closed-system integrated stress cancels the radiation pressure. -/
theorem closed_system_stress_cancellation (rho p wall : ℝ)
    (h : wall = -p) : rho+p+wall=rho := by linarith

end SSZPaper.Angular

#print axioms SSZPaper.Angular.raw_moment_one
#print axioms SSZPaper.Angular.raw_moment_two
#print axioms SSZPaper.Angular.raw_moment_three
#print axioms SSZPaper.Angular.raw_moment_four
#print axioms SSZPaper.Angular.raw_moment_four_lower
#print axioms SSZPaper.Angular.raw_moment_four_upper
#print axioms SSZPaper.Angular.fourth_axis
#print axioms SSZPaper.Angular.fourth_vertex
#print axioms SSZPaper.Angular.equal_weight_from_row_norm
#print axioms SSZPaper.Angular.tetra_angle_from_row_orthogonality
#print axioms SSZPaper.Angular.projection_series_fourth_difference
#print axioms SSZPaper.Angular.interception_second_average
#print axioms SSZPaper.Angular.interception_fourth_average
#print axioms SSZPaper.Angular.interception_quadratic
#print axioms SSZPaper.Angular.radiation_enthalpy
#print axioms SSZPaper.Angular.radiation_boost
#print axioms SSZPaper.Angular.closed_system_stress_cancellation
