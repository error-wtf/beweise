import CarmenCore.PhaseGeometry

set_option autoImplicit false

open scoped BigOperators

namespace CarmenCore

noncomputable section

/- Additional source-level tests. No metric field equations assumed. -/
def dualScale (c v : ℝ) : ℝ := c^2/v

theorem dual_product (c v : ℝ) (hv : v≠0) : v*dualScale c v=c^2 := by
  unfold dualScale
  field_simp [hv]

theorem dual_involution (c v : ℝ) (hc : c≠0) (hv : v≠0) :
    dualScale c (dualScale c v)=v := by
  unfold dualScale
  field_simp [hc,hv]

theorem dual_outside_light_scale (c v : ℝ) (hv : 0<v) (hvc : v<c) :
    c<dualScale c v := by
  unfold dualScale
  apply (lt_div_iff₀ hv).2
  have hc : 0<c := lt_trans hv hvc
  have h := mul_pos hc (sub_pos.mpr hvc)
  nlinarith

theorem dual_redshift_square (c v : ℝ) (hc : c≠0) (hv : v≠0) :
    1-(c/dualScale c v)^2=1-(v/c)^2 := by
  have _hv := hv
  unfold dualScale
  field_simp [hc,hv]

theorem velocity_add_regular (u v : ℝ) (hu : |u|<1) (hv : |v|<1) :
    0<1+u*v := by
  have h1 : |u| * |v| ≤ |u| := by
    nlinarith [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr (le_of_lt hv))]
  have h2 : |u*v|<1 := by
    rw [abs_mul]
    exact lt_of_le_of_lt h1 hu
  linarith [(abs_lt.mp h2).1]

theorem velocity_add_opposite (u : ℝ) (hu : |u|<1) :
    (u+(-u))/(1+u*(-u))=0 := by
  have _hu := hu
  simp

/- One scalar cannot select the sign of a direction in a reflection-symmetric law. -/
theorem odd_scalar_selection_zero (F : ℝ → ℝ) (x : ℝ)
    (h : F x = -F x) : F x=0 := by linarith

theorem same_mismatch_opposite_velocity (v : ℝ) (h : v≠0) :
    v^2=(-v)^2 ∧ v≠-v := by
  refine ⟨by ring,?_⟩
  intro he
  apply h
  linarith

/- Two given time-like coordinates cannot give differential rank 3 via linear projections. -/
theorem two_coordinate_det_zero (a b c d e f x y z u v w : ℝ) :
    det3 (a*x+b*u) (a*y+b*v) (a*z+b*w)
         (c*x+d*u) (c*y+d*v) (c*z+d*w)
         (e*x+f*u) (e*y+f*v) (e*z+f*w)=0 := by
  unfold det3
  ring

/- Physical mass is not fixed by a dimensionless count without an energy calibration. -/
def elasticEnergy (K N s : ℝ) : ℝ := K*N*s^2/2

theorem elastic_energy_scale (K N s a : ℝ) :
    elasticEnergy (a*K) N s=a*elasticEnergy K N s := by
  unfold elasticEnergy
  ring

theorem elastic_mass_calibration_free :
    elasticEnergy 1 4 1 ≠ elasticEnergy 2 4 1 := by norm_num [elasticEnergy]

theorem frequency_ratio_has_scale_freedom (a b k : ℝ) (hb : b≠0) (hk : k≠0) :
    (k*a)/(k*b)=a/b := duration_scale_invariant a b k hb hk

/- Positive lapse at an endpoint is not a horizon theorem. The algebraic
   static-null condition involves an independent radial length coefficient. -/
theorem static_null_relation (A L v c : ℝ) (hL : L≠0)
    (h : L*v=A*c) : v=A*c/L := by
  apply (eq_div_iff hL).2
  linarith

theorem same_lapse_different_null_speeds :
    (1:ℝ)*1/1 ≠ 1*1/2 := by norm_num

end

end CarmenCore
