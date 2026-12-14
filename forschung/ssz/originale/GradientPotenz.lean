import GradientRand

/-! Classical SSZ IVP for any real exponent. For p ≠ 1 write q = 1 - p.
For p = 1 the power substitution is singular and is replaced by log. -/
noncomputable section
namespace SszItem9
open Real Set
variable {M C r r₀ x p q : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}

def powerC (q M s x : ℝ) := (1+x)^q - q*M/s
def powerDomain (q M C : ℝ) := {s : ℝ | 0 < s ∧ 0 < C + q*M/s}
def powerValue (q M C s : ℝ) := (C+q*M/s)^q⁻¹ - 1

theorem domain_rescale (q M C : ℝ) :
    powerDomain q M C = domain (-(q*M)/2) C := by
  ext s
  rw [domain, powerDomain, mem_ofPred, mem_ofPred, show 2 * (-(q*M)/2) = -(q*M) by ring,
      neg_div, sub_neg_eq_add]

theorem power_initial_mem (q M : ℝ) (hr : 0 < r₀) (hx : 0 < 1+x) :
    r₀ ∈ powerDomain q M (powerC q M r₀ x) := by
  refine ⟨hr, ?_⟩
  rw [powerC, sub_add_cancel]
  exact Real.rpow_pos_of_pos hx _

theorem power_initial (M r₀ : ℝ) (hq : q ≠ 0) (hx : 0 < 1+x) :
    powerValue q M (powerC q M r₀ x) r₀ = x := by
  rw [powerValue, powerC, sub_add_cancel, Real.rpow_rpow_inv hx.le hq]
  ring

theorem power_constant (hc : IsPreconnected I) (h : ClassicalOn (1-q) M f I)
    (h₀ : r₀ ∈ I) (hr : r ∈ I) : powerC q M r (f r) = powerC q M r₀ (f r₀) := by
  refine constant_on_interval (f := fun s => powerC q M s (f s)) hc ?_ h₀ hr
  intro s hs
  obtain ⟨hs', hy, hd⟩ := h s hs
  have he := (hd.const_add 1).rpow_const (p:=q) (Or.inl hy.ne')
  refine (he.sub (derivative_over_radius (q*M) hs')).congr_deriv ?_
  have hi : (1 + f s)^(1-q) * (1 + f s)^(q-1) = 1 := by
    rw [← Real.rpow_add hy, show (1-q)+(q-1) = 0 by ring, Real.rpow_zero]
  linear_combination -(M / s^2) * q * hi

theorem power_solution (M C : ℝ) (hq : q ≠ 0) :
    ClassicalOn (1-q) M (powerValue q M C) (powerDomain q M C) := by
  intro s hs
  have hd := (hasDerivAt_const s C).add (derivative_over_radius (q*M) hs.1)
  have he : 1 + powerValue q M C s = (C+q*M/s)^q⁻¹ := by unfold powerValue; ring
  refine ⟨hs.1, he.symm ▸ (Real.rpow_pos_of_pos hs.2 _), ?_⟩
  rw [he, ← Real.rpow_mul hs.2.le, show q⁻¹ * (1-q) = q⁻¹ - 1 by field_simp]
  refine ((hd.rpow_const (p:=q⁻¹) (Or.inl hs.2.ne')).sub_const 1).congr_deriv ?_
  simp only [Pi.add_apply, zero_add]
  field_simp

theorem power_classification (hc : IsPreconnected I) (hq : q ≠ 0)
    (h : ClassicalOn (1-q) M f I) (h₀ : r₀ ∈ I) (hx : f r₀ = x) :
    I ⊆ powerDomain q M (powerC q M r₀ x) ∧ EqOn f (powerValue q M (powerC q M r₀ x)) I := by
  subst x
  constructor
  · intro s hs
    rw [← power_constant hc h h₀ hs]
    exact power_initial_mem _ _ (h s hs).1 (h s hs).2.1
  · intro s hs
    rw [← power_constant hc h h₀ hs]
    exact (power_initial M s hq (h s hs).2.1).symm

def logC (M s x : ℝ) := log (1+x) - M/s
def logValue (M C s : ℝ) := exp (C+M/s)-1

theorem log_constant (hc : IsPreconnected I) (h : ClassicalOn 1 M f I)
    (h₀ : r₀ ∈ I) (hr : r ∈ I) : logC M r (f r) = logC M r₀ (f r₀) := by
  refine constant_on_interval (f := fun s => logC M s (f s)) hc ?_ h₀ hr
  intro s hs
  obtain ⟨hs', hy, hd⟩ := h s hs
  refine (((hd.const_add 1).log hy.ne').sub (derivative_over_radius M hs')).congr_deriv ?_
  rw [Real.rpow_one]
  field_simp
  ring

theorem log_initial (M r₀ : ℝ) (hx : 0 < 1+x) :
    logValue M (logC M r₀ x) r₀ = x := by
  rw [logValue, logC, sub_add_cancel, exp_log hx]
  ring

theorem log_solution (M C : ℝ) : ClassicalOn 1 M (logValue M C) (Ioi 0) := by
  intro s hs
  have hd := (hasDerivAt_const s C).add (derivative_over_radius M hs)
  have he : 1 + logValue M C s = exp (C + M/s) := by unfold logValue; ring
  refine ⟨hs, he.symm ▸ exp_pos _, ?_⟩
  rw [he, Real.rpow_one]
  refine (hd.exp.sub_const 1).congr_deriv ?_
  simp only [Pi.add_apply]
  ring

theorem log_classification (hc : IsPreconnected I)
    (h : ClassicalOn 1 M f I) (h₀ : r₀ ∈ I) (hx : f r₀ = x) :
    I ⊆ Ioi 0 ∧ EqOn f (logValue M (logC M r₀ x)) I := by
  subst x
  refine ⟨fun s hs => (h s hs).1, ?_⟩
  intro s hs
  rw [← log_constant hc h h₀ hs]
  exact (log_initial M s (h s hs).2.1).symm

theorem maximal_ivp_real (p M : ℝ) (h₀ : 0 < r₀) (hx : 0 < 1+x) :
    ∃ (J : Set ℝ) (F : ℝ → ℝ), IsOpen J ∧ IsPreconnected J ∧ r₀ ∈ J ∧
      F r₀ = x ∧ ClassicalOn p M F J ∧
      ∀ (I : Set ℝ) (g : ℝ → ℝ), IsPreconnected I → r₀ ∈ I →
        g r₀ = x → ClassicalOn p M g I → I ⊆ J ∧ EqOn g F I := by
  by_cases hp : p = 1
  · subst p
    exact ⟨Ioi 0, logValue M (logC M r₀ x), isOpen_Ioi, isPreconnected_Ioi, h₀,
      log_initial M r₀ hx, log_solution _ _, fun _ _ hc hi he h => log_classification hc h hi he⟩
  · let q := 1 - p
    have hq : q ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
    rw [show p = 1-q by unfold q; ring]
    exact ⟨powerDomain q M (powerC q M r₀ x), powerValue q M (powerC q M r₀ x),
      by rw [domain_rescale]; exact domain_open,
      by rw [domain_rescale]; exact domain_connected,
      power_initial_mem _ _ h₀ hx, power_initial M r₀ hq hx, power_solution _ _ hq,
      fun _ _ hc hi he h => power_classification hc hq h hi he⟩

theorem uniqueness_real (hc : IsPreconnected I) (hf : ClassicalOn p M f I)
    (hg : ClassicalOn p M g I) (h₀ : r₀ ∈ I) (hx : f r₀ = g r₀) : EqOn f g I := by
  obtain ⟨_,_,_,_,_,_,_,h⟩ := maximal_ivp_real p M (hf r₀ h₀).1 (hg r₀ h₀).2.1
  exact (h I f hc h₀ hx hf).2.trans (h I g hc h₀ rfl hg).2.symm

end SszItem9

#print axioms SszItem9.domain_rescale
#print axioms SszItem9.power_initial_mem
#print axioms SszItem9.power_initial
#print axioms SszItem9.power_constant
#print axioms SszItem9.power_solution
#print axioms SszItem9.power_classification
#print axioms SszItem9.log_constant
#print axioms SszItem9.log_initial
#print axioms SszItem9.log_solution
#print axioms SszItem9.log_classification
#print axioms SszItem9.maximal_ivp_real
#print axioms SszItem9.uniqueness_real
