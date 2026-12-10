import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Static identities derived from the indicated virial and flux equations.
    The existence of a regular stationary field configuration, justification
    of integrations by parts, and covariance are separate obligations. -/

theorem stationary_trace_mass (K T V E : ℝ)
    (hE : E=K+T+V) (hv : -3*K+T+3*V=0) :
    -(2*K-2*T-4*V)=E := by linarith

theorem general_static_mass_difference (K T V W nu J M E : ℝ)
    (hE : E=K+T+V+W)
    (hv : -3*K+T+3*V+W=0)
    (hM : M=2*W+(1-3*nu)*K+(1+nu)*T+(1+3*nu)*V+J) :
    M-E=(1-nu)*W+J := by
  linear_combination hM - hE + nu*hv

theorem canonical_mass_ppn_conflict (W nu M E gamma : ℝ)
    (hW : 0 < W)
    (hM : M-E=(1-nu)*W)
    (hg : gamma = -nu) :
    ¬ (M=E ∧ gamma=1) := by
  rintro ⟨hm,hg1⟩
  have hn : nu = -1 := by linarith
  rw [hm, hn] at hM
  linarith

theorem mass_matching_weighted (W nu M E J : ℝ)
    (hM : M-E=(1-nu)*W+J) (hJ : J=(nu-1)*W) :
    M=E := by
  rw [hJ] at hM
  nlinarith

theorem exponential_static_mass (K T V W M E : ℝ)
    (hE : E=K+T+V+W)
    (hv : -3*K+T+3*V+W=0)
    (hM : M=4*K-2*V) :
    M=E := by linarith

theorem quartic_static_mass (K T V W2 W4 M E : ℝ)
    (hE : E=K+T+V+W2+W4)
    (hv : -3*K+T+3*V+W2-W4=0)
    (hM : M=4*K-2*V+2*W4) :
    M=E := by linarith

theorem unweighted_quartic_mass_defect (K T V W2 W4 M E : ℝ)
    (hE : E=K+T+V+W2+W4)
    (hv : -3*K+T+3*V+W2-W4=0)
    (hM : M=4*K-2*V) :
    M-E= -2*W4 := by linarith

theorem bounded_variation_mass_defect (K T V W M E R : ℝ)
    (hE : E=K+T+V+W)
    (hv : -3*K+T+3*V+W=0)
    (hM : M=4*K-2*V-R) :
    M-E= -R := by linarith

theorem minimal_scalar_reciprocal_obstruction
    (r G B A omega f fp : ℝ)
    (hr : 0 < r) (hG : 0 < G) (hB : 0 < B) (hA : 0 < A)
    (hw : omega ≠ 0) (hf : f ≠ 0) :
    16*Real.pi*G*r*(B*omega^2*f^2/A+fp^2) > 0 := by
  have hp : 0 < omega^2 := sq_pos_of_ne_zero hw
  have hfp : 0 < f^2 := sq_pos_of_ne_zero hf
  have hpos : 0 < B*omega^2*f^2/A := by positivity
  positivity

theorem optical_lapse_factor (chi : ℝ) (hc : chi ≠ 0) :
    (1/chi)/chi = 1/chi^2 := by
  field_simp [hc]

theorem exponential_optical_factor (y : ℝ) :
    Real.exp (-2*y)=(Real.exp (-y))^2 := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

theorem ppn_optical_second_order_difference (u : ℝ) :
    (1+2*u+2*u^2)-(1+2*u+(7/4:ℝ)*u^2)=u^2/4 := by ring

theorem deflection_second_order_difference (eps : ℝ) :
    (4*eps+4*Real.pi*eps^2)-
      (4*eps+15*Real.pi/4*eps^2)=Real.pi/4*eps^2 := by ring

end SSZPaper

#print axioms SSZPaper.stationary_trace_mass
#print axioms SSZPaper.general_static_mass_difference
#print axioms SSZPaper.canonical_mass_ppn_conflict
#print axioms SSZPaper.mass_matching_weighted
#print axioms SSZPaper.exponential_static_mass
#print axioms SSZPaper.quartic_static_mass
#print axioms SSZPaper.unweighted_quartic_mass_defect
#print axioms SSZPaper.bounded_variation_mass_defect
#print axioms SSZPaper.minimal_scalar_reciprocal_obstruction
#print axioms SSZPaper.optical_lapse_factor
#print axioms SSZPaper.exponential_optical_factor
#print axioms SSZPaper.ppn_optical_second_order_difference
#print axioms SSZPaper.deflection_second_order_difference
