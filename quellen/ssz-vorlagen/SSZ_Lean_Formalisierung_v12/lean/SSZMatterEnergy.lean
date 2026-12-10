import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Scalar reductions of the fixed-charge variational analysis.
    The infinite-dimensional compactness theorem is not assumed here. -/
def chargeTerm (Q I : ℝ) : ℝ := Q^2/(4*I)
def energyParts (Q I T V : ℝ) : ℝ := chargeTerm Q I+T+V

theorem charge_lower_bound (Q I m : ℝ) (hI : 0 < I) :
    m*Q ≤ chargeTerm Q I + m^2*I := by
  have h : 0 ≤ (Q-2*m*I)^2/(4*I) := by positivity
  have he : (Q-2*m*I)^2/(4*I) =
      chargeTerm Q I+m^2*I-m*Q := by
    unfold chargeTerm
    field_simp [ne_of_gt hI]
    ring
  linarith

theorem matter_coercivity (Q I T V m : ℝ)
    (hI : 0 < I) (hT : 0 ≤ T) (hV : m^2*I ≤ V) :
    m*Q ≤ energyParts Q I T V := by
  have h := charge_lower_bound Q I m hI
  unfold energyParts
  linarith

theorem no_binding_small_norm (Q I T G m a : ℝ)
    (hI : 0 < I) (hT : 0 ≤ T) (ha : a ≤ 1) (hG : G ≤ a*T) :
    m*Q ≤ energyParts Q I T (m^2*I-G) := by
  have h := charge_lower_bound Q I m hI
  have hb : G ≤ T := hG.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr ha) hT])
  unfold energyParts
  linarith

theorem proportional_charge_split (Q I J : ℝ) (hI : 0 < I) (hJ : 0 < J) :
    chargeTerm Q (I+J) =
      chargeTerm (Q*I/(I+J)) I + chargeTerm (Q*J/(I+J)) J := by
  have hsum : I+J ≠ 0 := by positivity
  unfold chargeTerm
  field_simp [ne_of_gt hI,ne_of_gt hJ,hsum]
  ring

theorem scale_energy (Q I T V L : ℝ)
    (hI : I ≠ 0) (hL : L ≠ 0) :
    energyParts (L^3*Q) (L^3*I) (L*T) (L^3*V) =
      L^3*energyParts Q I T V-(L^3-L)*T := by
  unfold energyParts chargeTerm
  field_simp [hI,hL]
  ring

theorem strict_subadditivity_of_ratio (e : ℝ → ℝ) (Q q : ℝ)
    (hq : 0 < q) (hr : 0 < Q-q)
    (h1 : e Q/Q < e q/q) (h2 : e Q/Q < e (Q-q)/(Q-q)) :
    e Q < e q + e (Q-q) := by
  have hQ : 0 < Q := by linarith
  have h₁ := (lt_div_iff₀ hq).1 h1
  have h₂ := (lt_div_iff₀ hr).1 h2
  have hsum : e Q/Q*q + e Q/Q*(Q-q)=e Q := by
    field_simp [ne_of_gt hQ]
    ring
  linarith

theorem virial_energy (K T V : ℝ) (h : T+3*V=3*K) :
    K+T+V=2*K+2*T/3 := by linarith

theorem integrated_trace (K T V : ℝ) (h : T+3*V=3*K) :
    -(2*K-2*T-4*V)=K+T+V := by linarith

theorem rest_frequency_energy (w I T V Q : ℝ)
    (hQ : Q=2*w*I) (hI : 0 < I) (hw : 0 < w)
    (hv : T+3*V=3*w^2*I) :
    (w^2*I+T+V)/Q=w+T/(3*w*I) := by
  have hV : V = w^2*I-T/3 := by linarith
  rw [hQ,hV]
  field_simp [ne_of_gt hI,ne_of_gt hw]
  ring

theorem critical_gradient (m w I T V : ℝ)
    (hv : T+3*V=3*w^2*I)
    (hE : w^2*I+T+V=m*(2*w*I)) :
    T=3*w*(m-w)*I := by
  linear_combination (3/2:ℝ)*hE-(1/2:ℝ)*hv

theorem critical_attraction (m w I T V : ℝ)
    (hv : T+3*V=3*w^2*I)
    (hE : w^2*I+T+V=m*(2*w*I)) :
    m^2*I-V=(m-w)*(m+2*w)*I := by
  linear_combination (1/2:ℝ)*hE-(1/2:ℝ)*hv

theorem threshold_kink_test (m w : ℝ) (hw : w < m)
    (right left : ℝ) (hl : left=m) (hr : right≤w) :
    right < left := by linarith

end SSZPaper

#print axioms SSZPaper.charge_lower_bound
#print axioms SSZPaper.matter_coercivity
#print axioms SSZPaper.no_binding_small_norm
#print axioms SSZPaper.proportional_charge_split
#print axioms SSZPaper.scale_energy
#print axioms SSZPaper.strict_subadditivity_of_ratio
#print axioms SSZPaper.virial_energy
#print axioms SSZPaper.integrated_trace
#print axioms SSZPaper.rest_frequency_energy
#print axioms SSZPaper.critical_gradient
#print axioms SSZPaper.critical_attraction
#print axioms SSZPaper.threshold_kink_test
