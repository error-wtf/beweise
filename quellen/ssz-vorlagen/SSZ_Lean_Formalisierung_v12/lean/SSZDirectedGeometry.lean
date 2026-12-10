import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Tetrahedral moment geometry, in sign coordinates n_j*sqrt(3).
    The covariance of unit directions is one third of this covariance. -/

def tetraX (w1 w2 w3 w4 : ℝ) : ℝ := w1+w2-w3-w4
def tetraY (w1 w2 w3 w4 : ℝ) : ℝ := w1-w2+w3-w4
def tetraZ (w1 w2 w3 w4 : ℝ) : ℝ := w1-w2-w3+w4

def symmetricDet3 (a b c d e f : ℝ) : ℝ :=
  a*b*c+2*d*e*f-a*f^2-b*e^2-c*d^2

def tetraCovDetScaled (x y z : ℝ) : ℝ :=
  symmetricDet3 (1-x^2) (1-y^2) (1-z^2)
      (z-x*y) (y-x*z) (x-y*z)

theorem tetra_covariance_determinant (w1 w2 w3 w4 : ℝ)
    (hs : w1+w2+w3+w4=1) :
    tetraCovDetScaled (tetraX w1 w2 w3 w4)
      (tetraY w1 w2 w3 w4) (tetraZ w1 w2 w3 w4) =
      256*w1*w2*w3*w4 := by
  have hw : w4=1-w1-w2-w3 := by linarith
  rw [hw]
  unfold tetraCovDetScaled symmetricDet3 tetraX tetraY tetraZ
  ring

theorem tetra_covariance_determinant_normalized (w1 w2 w3 w4 : ℝ)
    (hs : w1+w2+w3+w4=1) :
    tetraCovDetScaled (tetraX w1 w2 w3 w4)
      (tetraY w1 w2 w3 w4) (tetraZ w1 w2 w3 w4)/27 =
      (256/27:ℝ)*w1*w2*w3*w4 := by
  rw [tetra_covariance_determinant w1 w2 w3 w4 hs]
  ring

theorem tetra_weight_reconstruction (w1 w2 w3 w4 x y z : ℝ)
    (hs : w1+w2+w3+w4=1)
    (hx : x=tetraX w1 w2 w3 w4)
    (hy : y=tetraY w1 w2 w3 w4)
    (hz : z=tetraZ w1 w2 w3 w4) :
    w1=(1+x+y+z)/4 ∧ w2=(1+x-y-z)/4 ∧
    w3=(1-x+y-z)/4 ∧ w4=(1-x-y+z)/4 := by
  unfold tetraX at hx
  unfold tetraY at hy
  unfold tetraZ at hz
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem tetra_covariance_positive_det (w1 w2 w3 w4 : ℝ)
    (hs : w1+w2+w3+w4=1)
    (h1 : 0 < w1) (h2 : 0 < w2) (h3 : 0 < w3) (h4 : 0 < w4) :
    0 < tetraCovDetScaled (tetraX w1 w2 w3 w4)
      (tetraY w1 w2 w3 w4) (tetraZ w1 w2 w3 w4) := by
  rw [tetra_covariance_determinant w1 w2 w3 w4 hs]
  positivity

theorem tetra_weight_boundary (w1 w2 w3 w4 : ℝ)
    (hs : w1+w2+w3+w4=1)
    (h : w1*w2*w3*w4=0) :
    tetraCovDetScaled (tetraX w1 w2 w3 w4)
      (tetraY w1 w2 w3 w4) (tetraZ w1 w2 w3 w4)=0 := by
  rw [tetra_covariance_determinant w1 w2 w3 w4 hs]
  linear_combination 256*h

theorem tetra_isotropic_vacuum :
    tetraCovDetScaled 0 0 0 / 27 = (1/27:ℝ) := by
  norm_num [tetraCovDetScaled,symmetricDet3]

theorem weighted_centering (w1 w2 w3 w4 x1 x2 x3 x4 b : ℝ)
    (hs : w1+w2+w3+w4=1)
    (hb : b=w1*x1+w2*x2+w3*x3+w4*x4) :
    w1*(x1-b)^2+w2*(x2-b)^2+w3*(x3-b)^2+w4*(x4-b)^2 =
      w1*x1^2+w2*x2^2+w3*x3^2+w4*x4^2-b^2 := by
  linear_combination b^2*hs+2*b*hb

theorem variance_positive_semidefinite (w1 w2 w3 w4 x1 x2 x3 x4 b : ℝ)
    (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (h3 : 0 ≤ w3) (h4 : 0 ≤ w4) :
    0 ≤ w1*(x1-b)^2+w2*(x2-b)^2+w3*(x3-b)^2+w4*(x4-b)^2 := by positivity

theorem lorentz_quadratic_normal_form (D c b1 b2 b3 s1 s2 s3
    dt x1 x2 x3 : ℝ) (hD : D ≠ 0) :
    D^2*(-(c*dt)^2+(s1*(x1-b1*dt))^2+
      (s2*(x2-b2*dt))^2+(s3*(x3-b3*dt))^2)=0 ↔
      (c*dt)^2=(s1*(x1-b1*dt))^2+
        (s2*(x2-b2*dt))^2+(s3*(x3-b3*dt))^2 := by
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hz | hz
    · exact False.elim ((pow_ne_zero 2 hD) hz)
    · linarith
  · intro h
    have hz : -(c*dt)^2+(s1*(x1-b1*dt))^2+
        (s2*(x2-b2*dt))^2+(s3*(x3-b3*dt))^2=0 := by linarith
    rw [hz,mul_zero]

theorem tetra_front_projection (c t : ℝ) :
    4*(3*c*t/(4*Real.sqrt 3))=Real.sqrt 3*c*t := by
  have hp : 0 < Real.sqrt (3:ℝ) := by positivity
  have hs : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  calc
    4*(3*c*t/(4*Real.sqrt 3)) = 3*c*t/Real.sqrt 3 := by
      field_simp [ne_of_gt hp] <;> ring
    _ = Real.sqrt 3*c*t := by
      apply (div_eq_iff (ne_of_gt hp)).2
      linear_combination -c*t*hs

theorem tetra_front_exceeds_continuum (c t : ℝ)
    (hc : 0 < c) (ht : 0 < t) :
    c*t < Real.sqrt 3*c*t := by
  have hn : 0 ≤ Real.sqrt (3:ℝ) := Real.sqrt_nonneg _
  have hs : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have h : 1 < Real.sqrt (3:ℝ) := by
    by_contra hn'
    have hle : Real.sqrt (3:ℝ) ≤ 1 := le_of_not_gt hn'
    have hm := mul_nonneg (sub_nonneg.mpr hle) (show 0 ≤ 1+Real.sqrt (3:ℝ) by linarith)
    nlinarith
  have hh : 1*c < Real.sqrt (3:ℝ)*c := mul_lt_mul_of_pos_right h hc
  have hh' := mul_lt_mul_of_pos_right hh ht
  simpa only [one_mul] using hh' 

end SSZPaper

#print axioms SSZPaper.tetra_covariance_determinant
#print axioms SSZPaper.tetra_covariance_determinant_normalized
#print axioms SSZPaper.tetra_weight_reconstruction
#print axioms SSZPaper.tetra_covariance_positive_det
#print axioms SSZPaper.tetra_weight_boundary
#print axioms SSZPaper.tetra_isotropic_vacuum
#print axioms SSZPaper.weighted_centering
#print axioms SSZPaper.variance_positive_semidefinite
#print axioms SSZPaper.lorentz_quadratic_normal_form
#print axioms SSZPaper.tetra_front_projection
#print axioms SSZPaper.tetra_front_exceeds_continuum
