import XiCenter

/-!
Sign gate for the actual centered ξ. The gate is conditional. The derivative
of the squared modulus is defined even at a zero, with no division by X.
-/
noncomputable section
namespace RHPhaseParity
open Complex Set Filter
open scoped ComplexConjugate Topology

/-- Transverse numerator, with x and t in the centered coordinates. -/
def P (x t : ℝ) : ℝ := (deriv X (x + t*I) * conj (X (x + t*I))).re

theorem X_deriv_neg (z : ℂ) : deriv X (-z) = -deriv X z := by
  have h := (X_entire (-z)).hasDerivAt.comp z (hasDerivAt_id' z).neg
  simp only [Function.comp_def, X_neg, mul_neg, mul_one] at h
  exact neg_eq_iff_eq_neg.mp (h.unique (X_entire z).hasDerivAt)

theorem X_deriv_conj (z : ℂ) : deriv X (conj z) = conj (deriv X z) := by
  have h := (X_entire z).hasDerivAt.conj_conj
  simp only [Function.comp_def, X_conj, starRingEnd_self_apply] at h
  exact h.deriv

theorem P_height (x t : ℝ) : P x (-t) = P x t := by
  have he : (x:ℂ) + ↑(-t)*I = conj (x+t*I) := by simp
  rw [P, P, he, X_deriv_conj, X_conj, ← map_mul, conj_re]

theorem P_horizontal (x t : ℝ) : P (-x) t = -P x t := by
  rw [← P_height (-x) t, P, P, ofReal_neg, ofReal_neg, neg_mul, ← neg_add,
    X_deriv_neg, X_neg, neg_mul, neg_re]

theorem P_axis (t : ℝ) : P 0 t = 0 := by
  have h := P_horizontal 0 t
  rw [neg_zero] at h
  linarith

theorem P_ratio (x t : ℝ) (_hne : X (x + t*I) ≠ 0) :
    P x t / ‖X (x + t*I)‖^2 = (deriv X (x + t*I) / X (x + t*I)).re := by
  rw [P, Complex.div_re, Complex.sq_norm, mul_re, conj_re, conj_im, mul_neg,
    sub_neg_eq_add, add_div]

theorem X_horizontal (x t : ℝ) : HasDerivAt (fun u : ℝ => X (u + t*I))
    (deriv X (x + t*I)) x := by
  have hl := ((hasDerivAt_id' (x:ℂ)).add_const (t*I)).comp_ofReal
  simpa only [Function.comp_def, mul_one] using (X_entire (x+t*I)).hasDerivAt.comp x hl

theorem normSq_horizontal (x t : ℝ) :
    HasDerivAt (fun u : ℝ => ‖X (u+t*I)‖^2) (2*P x t) x :=
  (X_horizontal x t).norm_sq

theorem P_monoOn {t R : ℝ} (h : ∀ x : ℝ, 0 < x → x < R → 0 ≤ P x t) :
    MonotoneOn (fun u : ℝ => ‖X (u+t*I)‖^2) (Ioo 0 R) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => 2 * P x t)
    (convex_Ioo 0 R) (fun u _ => (normSq_horizontal u t).continuousAt.continuousWithinAt)
    (fun u _ => (normSq_horizontal u t).hasDerivWithinAt)
  intro x hx
  obtain ⟨hl,hr⟩ := interior_subset hx
  exact mul_nonneg (by norm_num) (h x hl hr)

/-- A zero in the open interval forces a zero segment, hence the entire
function would vanish by the identity theorem, contrary to X(0) ≠ 0. -/
theorem X_nonzero_of_P {t R a : ℝ} (ha : 0 < a) (har : a < R)
    (h : ∀ x : ℝ, 0 < x → x < R → 0 ≤ P x t) :
    X (a + t*I) ≠ 0 := by
  intro hz
  have hlim : Tendsto (fun u : ℝ => (u:ℂ) + t*I) (𝓝[>] 0) (𝓝[≠] (t*I)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [ofReal_zero, zero_add] using
        (continuous_ofReal.continuousAt (x := 0)).tendsto.add_const (t*I)
          |>.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact show (u:ℂ) + t*I ≠ t*I by simp [(mem_Ioi.mp hu).ne']
  have hf : ∃ᶠ z in 𝓝[≠] (t*I), X z = (0:ℂ) := by
    apply hlim.frequently
    apply Eventually.frequently
    filter_upwards [Ioc_mem_nhdsGT ha] with u hu
    have hu' := P_monoOn h (show u ∈ Ioo 0 R from ⟨hu.1,hu.2.trans_lt har⟩)
      ⟨ha,har⟩ hu.2
    dsimp only at hu'
    rw [hz, norm_zero, zero_pow (by decide)] at hu'
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero (le_antisymm hu' (sq_nonneg _)))
  have hall := (analyticOnNhd_univ_iff_differentiable.mpr X_entire).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := (0:ℂ))) isPreconnected_univ (mem_univ _) hf
  exact X_zero_ne (hall (mem_univ 0))

/-- The extra domain restrictions are discharged using the archive's explicit
height estimate and exact equivalence with Mathlib's global RH statement. -/
theorem rh_of_P_region
    (h : ∀ x t : ℝ, 0 < x → x < 1/2 → 1/5 < t → 0 ≤ P x t) : RiemannHypothesis := by
  apply RiemannChallengeAdapter.rh_iff_halfXi_above_one_fifth.mpr
  intro s hh hs ht hz
  apply X_nonzero_of_P (t := s.im) (R := 1/2) (a := s.re - 1/2)
    (by linarith) (by linarith) (fun x hx hr => h x s.im hx hr ht)
  rw [X, show (1:ℂ)/2 + (↑(s.re-1/2) + s.im*I) = s by
    rw [ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]
    linear_combination re_add_im s]
  exact mul_eq_zero_of_right _ hz

/-- The requested full half-plane gate. The sign hypothesis remains open. -/
theorem rh_of_P (h : ∀ x t : ℝ, 0 < x → 0 ≤ P x t) : RiemannHypothesis :=
  rh_of_P_region (fun x t hx _ _ => h x t hx)

end RHPhaseParity
#print axioms RHPhaseParity.X_deriv_neg
#print axioms RHPhaseParity.X_deriv_conj
#print axioms RHPhaseParity.P_height
#print axioms RHPhaseParity.P_horizontal
#print axioms RHPhaseParity.P_axis
#print axioms RHPhaseParity.P_ratio
#print axioms RHPhaseParity.X_horizontal
#print axioms RHPhaseParity.normSq_horizontal
#print axioms RHPhaseParity.P_monoOn
#print axioms RHPhaseParity.X_nonzero_of_P
#print axioms RHPhaseParity.rh_of_P_region
#print axioms RHPhaseParity.rh_of_P
