import Mathlib

set_option autoImplicit false
noncomputable section

namespace SSZPaper.MetricV9

/-! Algebraic witnesses for V9. These are not a formal differential-
    geometric or continuum-limit construction. -/

theorem centered_tetra_positive (w1 w2 w3 w4 x1 x2 x3 x4 : ℝ)
    (h1 : 0 < w1) (h2 : 0 < w2) (h3 : 0 < w3) (h4 : 0 < w4)
    (h : w1*x1^2+w2*x2^2+w3*x3^2+w4*x4^2=0) :
    x1=0 ∧ x2=0 ∧ x3=0 ∧ x4=0 := by
  have a1 : 0 ≤ w1*x1^2 := by positivity
  have a2 : 0 ≤ w2*x2^2 := by positivity
  have a3 : 0 ≤ w3*x3^2 := by positivity
  have a4 : 0 ≤ w4*x4^2 := by positivity
  have z1 : w1*x1^2=0 := by linarith
  have z2 : w2*x2^2=0 := by linarith
  have z3 : w3*x3^2=0 := by linarith
  have z4 : w4*x4^2=0 := by linarith
  have p1 : x1^2=0 := (mul_eq_zero.mp z1).resolve_left (ne_of_gt h1)
  have p2 : x2^2=0 := (mul_eq_zero.mp z2).resolve_left (ne_of_gt h2)
  have p3 : x3^2=0 := (mul_eq_zero.mp z3).resolve_left (ne_of_gt h3)
  have p4 : x4^2=0 := (mul_eq_zero.mp z4).resolve_left (ne_of_gt h4)
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem tetra_affine_span (x y z d : ℝ)
    (h1 : x+y+z=d) (h2 : x-y-z=d)
    (h3 : -x+y-z=d) (h4 : -x-y+z=d) :
    x=0 ∧ y=0 ∧ z=0 ∧ d=0 := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem tetra_first_order_symbol (x y z : ℝ) :
    (x+y+z)+(x-y-z)-(-x+y-z)-(-x-y+z)=4*x ∧
    (x+y+z)-(x-y-z)+(-x+y-z)-(-x-y+z)=4*y ∧
    (x+y+z)-(x-y-z)-(-x+y-z)+(-x-y+z)=4*z := by
  constructor
  · ring
  constructor <;> ring

/-- Scalar polynomial from the Pauli determinant; complex matrix
    implementation itself remains a separate proof obligation. -/
theorem pauli_det_scalar (omega shift x y z : ℝ) :
    (omega-shift-z)*(omega-shift+z)-(x^2+y^2) =
      (omega-shift)^2-(x^2+y^2+z^2) := by ring

theorem cone_drift_expand (t b1 b2 b3 k1 k2 k3 q : ℝ) :
    -(t+b1*k1+b2*k2+b3*k3)^2+q =
      -t^2-2*t*(b1*k1+b2*k2+b3*k3)+q-
        (b1*k1+b2*k2+b3*k3)^2 := by ring

theorem cone_conformal_invariance (q A : ℝ) (hA : A ≠ 0) :
    A^2*q=0 ↔ q=0 := by
  constructor
  · intro h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hA)
  · intro h
    rw [h,mul_zero]

theorem null_opposite_test (a b c : ℝ)
    (hp : a+2*b+c=0) (hm : a-2*b+c=0) : b=0 ∧ c= -a := by
  exact ⟨by linarith, by linarith⟩

theorem null_offdiagonal_test (a b c d : ℝ)
    (hb : b= -a) (hc : c= -a)
    (h : 2*a+b+c+2*d=0) : d=0 := by linarith

theorem comoving_clock_square (A s b v : ℝ)
    (hs : s ≠ 0) (hv : v=b) :
    A^2*(1-(v-b)^2/s^2)=A^2 := by
  rw [hv]
  simp

theorem isotropic_B_reconstruction (A s B : ℝ)
    (hs : s ≠ 0) (h : B*s^2=A^2) : B=A^2/s^2 := by
  apply (eq_div_iff (pow_ne_zero 2 hs)).2
  exact h

theorem isotropic_B_positive (A s : ℝ) (hA : 0 < A) (hs : 0 < s) :
    0 < A^2/s^2 := by positivity

theorem clock_local_speed (A s v : ℝ) :
    A^2*(1-(v/s)^2)=A^2-(A^2/s^2)*v^2 := by
  by_cases hs : s=0
  · simp [hs]
  · field_simp [hs] <;> ring

theorem clock_factorization (A gamma XiOut XiIn : ℝ)
    (h1 : A=1/(1+XiOut)) (h2 : gamma=1+XiIn) :
    A/gamma=1/((1+XiOut)*(1+XiIn)) := by
  rw [h1,h2]
  rw [div_div]

theorem lapse_square_uniqueness (A C : ℝ) (hA : 0 < A) (hC : 0 < C)
    (h : A^2=C^2) : A=C := by
  have hsum : 0 < A+C := by linarith
  have hprod : (A-C)*(A+C)=0 := by nlinarith
  have hz := (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hsum)
  linarith

theorem diagonal_metric_determinant (A B : ℝ) (hA : 0 < A) (hB : 0 < B) :
    -(A^2)*B^3 < 0 := by
  have h : 0 < A^2*B^3 := by positivity
  linarith

/-- Jet of log-lapse and log-spatial-scale; d is Kronecker delta. -/
def mixedJet (ai aj aij bi bj d dot : ℝ) : ℝ :=
  aij+ai*aj-ai*bj-aj*bi+d*dot

theorem mixed_jet_symmetric (ai aj aij bi bj d dot : ℝ) :
    mixedJet ai aj aij bi bj d dot = mixedJet aj ai aij bj bi d dot := by
  unfold mixedJet
  ring

theorem mixed_jet_flat_space (ai aj aij d : ℝ) :
    mixedJet ai aj aij 0 0 d 0=aij+ai*aj := by
  unfold mixedJet
  ring

theorem mixed_jet_exponential (ai aj aij d norm : ℝ) :
    mixedJet ai aj aij (-ai) (-aj) d (-norm)=aij+3*ai*aj-d*norm := by
  unfold mixedJet
  ring

theorem inverse_lapse_curvature (q qi qj qij : ℝ) :
    (1/q)*(2*qi*qj/q^3-qij/q^2)=2*qi*qj/q^4-qij/q^3 := by
  by_cases h : q=0
  · simp [h]
  · field_simp [h] <;> ring

/-- Contraction of the three-dimensional log-scale Ricci jet. -/
theorem spatial_ricci_trace (lap norm : ℝ) :
    -lap+norm-3*(lap+norm)= -4*lap-2*norm := by ring

theorem hessian_trace (lapA normA dot : ℝ) :
    lapA+normA-2*dot+3*dot=lapA+normA+dot := by ring

def scalarJet (lapA lapB normA normB dot : ℝ) : ℝ :=
  -4*lapB-2*normB-2*lapA-2*normA-2*dot

theorem einstein_time_jet (lapA lapB normA normB dot : ℝ) :
    lapA+normA+dot+scalarJet lapA lapB normA normB dot/2 =
      -2*lapB-normB := by
  unfold scalarJet
  ring

theorem exponential_scalar_jet (lap norm : ℝ) :
    scalarJet lap (-lap) norm norm (-norm)=2*(lap-norm) := by
  unfold scalarJet
  ring

theorem exponential_spatial_ricci_jet (ai aj aij d lap norm : ℝ) :
    aij+ai*aj-d*(-lap+norm)-
      mixedJet ai aj aij (-ai) (-aj) d (-norm)=d*lap-2*ai*aj := by
  unfold mixedJet
  ring

theorem exponential_time_jet (lap norm : ℝ) :
    lap+norm-norm=lap := by ring

theorem exponential_einstein_jet (lap norm : ℝ) :
    -2*(-lap)-norm=2*lap-norm := by ring

theorem harmonic_exponential_nonvacuum (A norm : ℝ)
    (hA : 0 < A) (hn : 0 < norm) :
    A^2*scalarJet 0 0 norm norm (-norm) < 0 := by
  have h : 0 < 2*A^2*norm := by positivity
  unfold scalarJet
  nlinarith

theorem exponential_B_from_speed (A : ℝ) (hA : A ≠ 0) :
    A^2/(A^2)^2=1/A^2 := by
  field_simp [hA] <;> ring

theorem spatial_diffusion_second_moment (eps : ℝ) :
    (1/2)*eps^2*(1/3)=eps^2/6 := by ring

end SSZPaper.MetricV9

#print axioms SSZPaper.MetricV9.centered_tetra_positive
#print axioms SSZPaper.MetricV9.tetra_affine_span
#print axioms SSZPaper.MetricV9.tetra_first_order_symbol
#print axioms SSZPaper.MetricV9.pauli_det_scalar
#print axioms SSZPaper.MetricV9.cone_drift_expand
#print axioms SSZPaper.MetricV9.cone_conformal_invariance
#print axioms SSZPaper.MetricV9.null_opposite_test
#print axioms SSZPaper.MetricV9.null_offdiagonal_test
#print axioms SSZPaper.MetricV9.comoving_clock_square
#print axioms SSZPaper.MetricV9.isotropic_B_reconstruction
#print axioms SSZPaper.MetricV9.isotropic_B_positive
#print axioms SSZPaper.MetricV9.clock_local_speed
#print axioms SSZPaper.MetricV9.clock_factorization
#print axioms SSZPaper.MetricV9.lapse_square_uniqueness
#print axioms SSZPaper.MetricV9.diagonal_metric_determinant
#print axioms SSZPaper.MetricV9.mixed_jet_symmetric
#print axioms SSZPaper.MetricV9.mixed_jet_flat_space
#print axioms SSZPaper.MetricV9.mixed_jet_exponential
#print axioms SSZPaper.MetricV9.inverse_lapse_curvature
#print axioms SSZPaper.MetricV9.spatial_ricci_trace
#print axioms SSZPaper.MetricV9.hessian_trace
#print axioms SSZPaper.MetricV9.einstein_time_jet
#print axioms SSZPaper.MetricV9.exponential_scalar_jet
#print axioms SSZPaper.MetricV9.exponential_spatial_ricci_jet
#print axioms SSZPaper.MetricV9.exponential_time_jet
#print axioms SSZPaper.MetricV9.exponential_einstein_jet
#print axioms SSZPaper.MetricV9.harmonic_exponential_nonvacuum
#print axioms SSZPaper.MetricV9.exponential_B_from_speed
#print axioms SSZPaper.MetricV9.spatial_diffusion_second_moment
