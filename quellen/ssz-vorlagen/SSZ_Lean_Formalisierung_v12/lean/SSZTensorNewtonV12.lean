import Mathlib

set_option autoImplicit false
noncomputable section

namespace SSZPaper.V12

/-! Algebraic proof drafts only. The analytic statements are in the V12 dossier. -/
def detSym (x y z p q r : ℝ) : ℝ :=
  x*y*z+2*p*q*r-x*r^2-y*q^2-z*p^2

theorem tetra_scaled_det (a b c d : ℝ) :
    let W := a+b+c+d
    let x := a+b-c-d
    let y := a-b+c-d
    let z := a-b-c+d
    detSym (W^2-x^2) (W^2-y^2) (W^2-z^2)
      (W*z-x*y) (W*y-x*z) (W*x-y*z) = 256*W^2*a*b*c*d := by
  dsimp [detSym]
  ring

theorem stiffness_det_from_scaled (D W a b c d : ℝ) (hw : W ≠ 0)
    (h : (4*W)^3*D = 256*W^2*a*b*c*d) : D = 4*a*b*c*d/W := by
  apply (eq_div_iff hw).2
  have hh : W^2 ≠ 0 := pow_ne_zero 2 hw
  have hprod : W^2*(D*W-4*a*b*c*d)=0 := by
    linear_combination h/64
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hh)

theorem clock_fourth_power (A a D W p : ℝ)
    (ha : a ≠ 0) (hw : W ≠ 0) (hD : D=4*p/W) (hA : A^4=D/a) :
    A^4*(a*W)=4*p := by
  rw [hA,hD]
  field_simp <;> ring

theorem reciprocal_equal_diagonal (a b c d : ℝ) :
    (a+b+c+d)/4 = (a*1^2+b*(-1)^2+c*1^2+d*(-1)^2)/4 ∧
    (a+b+c+d)/4 = (a*1^2+b*(-1)^2+c*(-1)^2+d*1^2)/4 := by
  constructor <;> ring

theorem rotated_frame_diag_rank :
    ((-8:ℝ)/45)*(40/45)-((-44)/45)*((-20)/45) = -16/27 := by norm_num

theorem frame_right_inverse_diag (x y z : ℝ) :
    let t := (x+y+z)/3
    let u := -(3/80 : ℝ)*(40*(x-t)+44*(y-t))
    let v := -(3/80 : ℝ)*(20*(x-t)-8*(y-t))
    t-8*u/45-44*v/45=x ∧
    t-20*u/45+40*v/45=y ∧
    t+28*u/45+4*v/45=z := by
  dsimp
  constructor
  · ring
  constructor <;> ring

theorem four_weight_right_inverse (t p q r : ℝ) :
    let a := t+p+q+r
    let b := t-p-q+r
    let c := t-p+q-r
    let d := t+p-q-r
    (a+b+c+d)/4=t ∧ (a-b-c+d)/4=p ∧
    (a-b+c-d)/4=q ∧ (a+b-c-d)/4=r := by
  dsimp
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem newton_linear_matching (q s U : ℝ)
    (h1 : q-3*s=4*U) (h2 : q+s=4*U) : q=4*U ∧ s=0 := by
  constructor <;> linarith

theorem rest_source_quarter (K V T rho Jq Js : ℝ)
    (hk : K=V) (ht : T=0) (hr : rho=K+T+V)
    (hq : Jq=K-V/2) (hs : Js= -T-3*V/2) :
    Jq=rho/4 ∧ Js= -3*rho/4 := by
  constructor <;> linarith

theorem poisson_normalization (G rho lap : ℝ) (hg : G ≠ 0)
    (h : lap/(64*Real.pi*G) = -rho/4) :
    lap = -16*Real.pi*G*rho := by
  have hd : (64*Real.pi*G : ℝ) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hg
  have hh := (div_eq_iff hd).mp h
  linear_combination hh

theorem lapse_log_relation (q s : ℝ) :
    (3*s-q)/4+(q+s)/4=s := by ring

theorem volume_exponent (q s : ℝ) :
    (3*s-q)/4+3*(q+s)/4=(q+3*s)/2 := by ring

theorem complex_source_balance (K T V Jq Js : ℝ)
    (hq : Jq=K-V/2) (hs : Js= -T-3*V/2) :
    Jq+Js=K-T-2*V := by linarith

theorem angular_charge_drift (x y px py l : ℝ) :
    (x+l*px)*py-(y+l*py)*px=x*py-y*px := by ring

theorem angular_charge_radial_kick (x y px py l : ℝ) :
    x*(py-l*y)-y*(px-l*x)=x*py-y*px := by ring

theorem edge_charge_kick (x y X Y px py PX PY l : ℝ) :
    x*(py-l*(y-Y))-y*(px-l*(x-X))+
    X*(PY+l*(y-Y))-Y*(PX+l*(x-X)) =
    x*py-y*px+X*PY-Y*PX := by ring

theorem optical_curvature_opposite (c2 k2 gap : ℝ) (hc : 0<c2) (hk : 0<k2) :
    gap-c2*k2 < gap+c2*k2 := by nlinarith [mul_pos hc hk]

theorem mass_term_preserves_difference (a b m2 : ℝ) :
    (a+m2)-(b+m2)=a-b := by ring

theorem maxwell_coefficient_product (A B : ℝ) (hA : A ≠ 0) (hB : B ≠ 0) :
    (B/A)*(A/B)=1 := by field_simp <;> ring

theorem cone_norm_ambiguity (Z a b : ℝ) (hZ : Z ≠ 0) (ha : a ≠ 0) :
    (Z*b)/(Z*a)=b/a := by field_simp <;> ring

theorem optical_haar_correction : (1:ℝ)/840-(4/315)/12=1/7560 := by norm_num

theorem tt_diagonal_trace (p q : ℝ) : p+(-p)+0=0 ∧ q-q=0 := by
  constructor <;> ring

end SSZPaper.V12

#print axioms SSZPaper.V12.tetra_scaled_det
#print axioms SSZPaper.V12.stiffness_det_from_scaled
#print axioms SSZPaper.V12.clock_fourth_power
#print axioms SSZPaper.V12.reciprocal_equal_diagonal
#print axioms SSZPaper.V12.rotated_frame_diag_rank
#print axioms SSZPaper.V12.frame_right_inverse_diag
#print axioms SSZPaper.V12.four_weight_right_inverse
#print axioms SSZPaper.V12.newton_linear_matching
#print axioms SSZPaper.V12.rest_source_quarter
#print axioms SSZPaper.V12.poisson_normalization
#print axioms SSZPaper.V12.lapse_log_relation
#print axioms SSZPaper.V12.volume_exponent
#print axioms SSZPaper.V12.complex_source_balance
#print axioms SSZPaper.V12.angular_charge_drift
#print axioms SSZPaper.V12.angular_charge_radial_kick
#print axioms SSZPaper.V12.edge_charge_kick
#print axioms SSZPaper.V12.optical_curvature_opposite
#print axioms SSZPaper.V12.mass_term_preserves_difference
#print axioms SSZPaper.V12.maxwell_coefficient_product
#print axioms SSZPaper.V12.cone_norm_ambiguity
#print axioms SSZPaper.V12.optical_haar_correction
#print axioms SSZPaper.V12.tt_diagonal_trace
