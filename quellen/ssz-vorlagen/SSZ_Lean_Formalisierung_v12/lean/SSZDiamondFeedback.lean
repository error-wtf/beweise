import Mathlib

set_option autoImplicit false
noncomputable section

namespace SSZPaper.DiamondV11

/-! Reconstructed algebraic proof drafts for V11. These do not replace the
analytic convergence, graph ODE or differential-geometric proofs. -/

theorem tetra_difference_center (p1 p2 p3 p4 : ℝ)
    (h : p1+p2+p3+p4=0) :
    (p1-p4)+(p2-p4)+(p3-p4) = -4*p4 := by linarith

theorem tetra_difference_det_raw :
    (2:ℝ)*(0*(-2)-2*(-2))-2*(2*(-2)-0*(-2))+0*(2*2-0*0) = 16 := by norm_num

theorem spectral_root_minus (W s : ℝ) :
    (W-(W-s))^2-s^2=0 := by ring

theorem spectral_root_plus (W s : ℝ) :
    (W-(W+s))^2-s^2=0 := by ring

theorem acoustic_nonnegative (W s : ℝ) (h : s ≤ W) :
    0 ≤ W-s := sub_nonneg.mpr h

theorem optical_upper (W s : ℝ) (h : s ≤ W) :
    W+s ≤ 2*W := by linarith

theorem spectral_gap (W s : ℝ) : (W+s)-(W-s)=2*s := by ring

theorem pair_variance_four (a b c d x y z t : ℝ) :
    (a+b+c+d)*(a*x^2+b*y^2+c*z^2+d*t^2)-(a*x+b*y+c*z+d*t)^2 =
    a*b*(x-y)^2+a*c*(x-z)^2+a*d*(x-t)^2+
    b*c*(y-z)^2+b*d*(y-t)^2+c*d*(z-t)^2 := by ring

theorem isotropic_weighted_raw (b x y z : ℝ) :
    b*((x+y+z)^2+(x-y-z)^2+(-x+y-z)^2+(-x-y+z)^2)/4 =
    b*(x^2+y^2+z^2) := by ring

theorem relaxation_quadratic (eps v w : ℝ) :
    (eps*v)*(eps*w)=eps^2*v*w := by ring

theorem weighted_diagonal_raw (a b c d : ℝ) :
    (a*1^2+b*1^2+c*(-1)^2+d*(-1)^2)/4 = (a+b+c+d)/4 := by ring

theorem plus_obstruction (x y : ℝ) (h : x=y) (hp : x = -y) : x=0 := by linarith

theorem cross_weight_witness (d : ℝ) :
    (d-(-d)-(-d)+d)/4=d ∧ d+(-d)+(-d)+d=0 := by constructor <;> ring

theorem haar_sixth_correction : (1:ℝ)/840-(4/315)/12=1/7560 := by norm_num

theorem front_lower_square (p q s : ℝ) (h : p^2+q^2+s^2=1)
    (hc : s^2 ≤ 2*p*q) : 1 ≤ (p+q)^2 := by nlinarith

theorem front_upper_square (p q s : ℝ) (h : p^2+q^2+s^2=1) :
    (p+q)^2 ≤ 2 := by nlinarith [sq_nonneg (p-q), sq_nonneg s]

theorem leading_dispersion_negative (r2 m4 : ℝ)
    (hr : r2 < 1/3) (hm : 1/9 ≤ m4) : r2/12-m4/4 < 0 := by linarith

theorem matter_exchange (a adot u udot f : ℝ)
    (h : a*udot+adot*u = -f) :
    adot*u^2/2+a*u*udot+f*u = -adot*u^2/2 := by
  linear_combination u*h

theorem coefficient_exchange (M qdot qddot a u Vq : ℝ)
    (h : M*qddot=a*u^2/2-Vq) :
    M*qdot*qddot+Vq*qdot = a*qdot*u^2/2 := by
  linear_combination qdot*h

theorem total_exchange_zero (A B em ec : ℝ)
    (hm : em = -A+B) (hc : ec = A-B) : em+ec=0 := by linarith

end SSZPaper.DiamondV11

#print axioms SSZPaper.DiamondV11.tetra_difference_center
#print axioms SSZPaper.DiamondV11.tetra_difference_det_raw
#print axioms SSZPaper.DiamondV11.spectral_root_minus
#print axioms SSZPaper.DiamondV11.spectral_root_plus
#print axioms SSZPaper.DiamondV11.acoustic_nonnegative
#print axioms SSZPaper.DiamondV11.optical_upper
#print axioms SSZPaper.DiamondV11.spectral_gap
#print axioms SSZPaper.DiamondV11.pair_variance_four
#print axioms SSZPaper.DiamondV11.isotropic_weighted_raw
#print axioms SSZPaper.DiamondV11.relaxation_quadratic
#print axioms SSZPaper.DiamondV11.weighted_diagonal_raw
#print axioms SSZPaper.DiamondV11.plus_obstruction
#print axioms SSZPaper.DiamondV11.cross_weight_witness
#print axioms SSZPaper.DiamondV11.haar_sixth_correction
#print axioms SSZPaper.DiamondV11.front_lower_square
#print axioms SSZPaper.DiamondV11.front_upper_square
#print axioms SSZPaper.DiamondV11.leading_dispersion_negative
#print axioms SSZPaper.DiamondV11.matter_exchange
#print axioms SSZPaper.DiamondV11.coefficient_exchange
#print axioms SSZPaper.DiamondV11.total_exchange_zero
