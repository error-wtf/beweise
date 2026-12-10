import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Finite-walk algebra. epsilon is restricted by the explicit hypotheses.
    These identities do not determine a physical energy or clock. -/
theorem walk_sine_identity (C s cq sq ce se : ℝ)
    (ht : C^2+s^2=1) (hq : cq^2+sq^2=1)
    (he : ce^2+se^2=1) (hd : ce=C*cq) :
    se^2=s^2+C^2*sq^2 := by
  rw [hd] at he
  linear_combination he - ht - C^2*hq


theorem walk_mass_shell (C s q e c : ℝ) (hc : c ≠ 0)
    (h : e^2=s^2+C^2*q^2) :
    e^2-c^2*(C*q/c)^2=s^2 := by
  calc
    e^2-c^2*(C*q/c)^2=e^2-C^2*q^2 := by
      field_simp [hc] <;> ring
    _=s^2 := by linarith

theorem walk_beta_derivative_algebra (C s cq sq se : ℝ)
    (hne : se ≠ 0) (ht : se^2=s^2+C^2*sq^2) :
    C*cq/se-C^3*sq^2*cq/se^3 = C*s^2*cq/se^3 := by
  calc
    C*cq/se-C^3*sq^2*cq/se^3 =
        C*cq*(se^2-C^2*sq^2)/se^3 := by
      field_simp [hne] <;> ring
    _ = C*s^2*cq/se^3 := by rw [ht]; ring

theorem gap_at_fixed_speed_square (C s sq cq se : ℝ)
    (hC : C ≠ 0) (he : se ≠ 0)
    (hq : sq^2+cq^2=1) (hs : se^2=s^2+C^2*sq^2)
    (ht : C^2+s^2=1) :
    (s*cq/se)^2 = 1 - (C*sq/se)^2/C^2 := by
  have h1 : se^2 = s^2*cq^2 + sq^2 := by
    linear_combination hs + sq^2*ht - s^2*hq
  calc
    (s*cq/se)^2 = 1 - sq^2/se^2 := by
      have h2 : s^2*cq^2=se^2-sq^2 := by linarith
      calc
        (s*cq/se)^2 = (s^2*cq^2)/se^2 := by ring
        _ = 1-sq^2/se^2 := by rw [h2]; field_simp [he] <;> ring
    _ = 1 - (C*sq/se)^2/C^2 := by
      field_simp [hC,he]
      ring

theorem clock_inertia_identity (S cq : ℝ) (hS : S ≠ 0) (hq : cq ≠ 0) :
    (S^3/cq)*(cq/S)=S^2 := by
  field_simp [hS,hq]

theorem effective_work_transform (v dp dE dP de f : ℝ)
    (h : dE=v*dp) (hP : dP=f*dp) (he : de=f*dE) :
    de=v*dP := by
  rw [he,h,hP]
  ring

theorem variable_coin_work (C s cq sq ce se v dtheta dq : ℝ)
    (hd : ce=C*cq) (hq : sq^2+cq^2=1)
    (hv : v=C*sq/se) :
    ce*((s*cq/se)*dtheta+v*dq) -
      v*((-s*sq)*dtheta+C*cq*dq) = C*s/se*dtheta := by
  rw [hd,hv]
  calc
    C*cq*(s*cq/se*dtheta+C*sq/se*dq) -
        C*sq/se*(-s*sq*dtheta+C*cq*dq) =
        C*s/se*dtheta*(sq^2+cq^2) := by ring
    _ = C*s/se*dtheta := by rw [hq,mul_one]

theorem mixed_clock_gap (x y z : ℝ) :
    (1-z^2)-(x^2+y^2) = 2*(1-(1+x^2+y^2+z^2)/2) := by ring

theorem mixed_clock_order (x y z : ℝ) (h : x^2+y^2+z^2≤1) :
    x^2+y^2≤1-z^2 := by linarith

theorem complement_branch (s cq se : ℝ) :
    s*(-cq)/se= -(s*cq/se) := by ring

theorem fold_curvature (C s : ℝ) (hc : 0 < C) (hs : s ≠ 0) :
    -C*s^2 < 0 := by
  have hp : 0 < s^2 := sq_pos_of_ne_zero hs
  have hm := mul_pos hc hp
  nlinarith

theorem secant_polynomial (q : ℝ) :
    (1-q^2/2+q^4/24-q^6/720)*
      (1+q^2/2+5*q^4/24+61*q^6/720) =
      1-11*q^8/320+7*q^10/2160-61*q^12/518400 := by ring

end SSZPaper

#print axioms SSZPaper.walk_sine_identity
#print axioms SSZPaper.walk_mass_shell
#print axioms SSZPaper.walk_beta_derivative_algebra
#print axioms SSZPaper.gap_at_fixed_speed_square
#print axioms SSZPaper.clock_inertia_identity
#print axioms SSZPaper.effective_work_transform
#print axioms SSZPaper.variable_coin_work
#print axioms SSZPaper.mixed_clock_gap
#print axioms SSZPaper.mixed_clock_order
#print axioms SSZPaper.complement_branch
#print axioms SSZPaper.fold_curvature
#print axioms SSZPaper.secant_polynomial
