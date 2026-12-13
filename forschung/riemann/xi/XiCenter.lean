import Mathlib
import RiemannXiKernel

/-!
The archived Mellin extension equals one half of Riemann's entire ξ.
Center on s = 1/2, retaining the nontrivial zeros with their orders.
-/
noncomputable section
namespace RHPhaseParity
open Complex Set Filter ThetaXiContinuation ThetaMellinXi
open scoped ComplexConjugate Topology

/-- Entire ξ. At both poles of the completed zeta this has value 1/2. -/
def xi (s : ℂ) : ℂ := 2 * mellinExtension s

/-- Centered entire function. The imaginary axis in z is the critical line in s. -/
def X (z : ℂ) : ℂ := xi (1/2 + z)

theorem xi_entire : Differentiable ℂ xi :=
  mellinExtension_entire.const_mul 2

theorem X_entire : Differentiable ℂ X :=
  xi_entire.comp (show Differentiable ℂ (fun z : ℂ => 1/2+z) by fun_prop)

theorem xi_at_poles : xi 0 = 1/2 ∧ xi 1 = 1/2 := by norm_num [xi]

theorem xi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s * (s-1) / 2 * completedRiemannZeta s := by
  rw [xi, mellinExtension_eq_completed s h0 h1]
  ring

theorem xi_eq_zeta {s : ℂ} (h0 : 0 < s.re) (h1 : s ≠ 1) :
    xi s = s * (s-1) / 2 * Gammaℝ s * riemannZeta s := by
  rw [xi, mellinExtension_eq_zeta s h0 h1]
  ring

theorem xi_one_sub (s : ℂ) : xi (1 - s) = xi s := by
  simp only [xi, mellinExtension_one_sub]

theorem X_neg (z : ℂ) : X (-z) = X z := by
  rw [X, X, show (1:ℂ)/2 + -z = 1 - (1/2 + z) by ring, xi_one_sub]

theorem X_conj (z : ℂ) : X (conj z) = conj (X z) := by
  have hc := ThetaMellinHeight.thetaSeries_mellin_conj (1/2 + z)
  rw [thetaSeries_mellin_eq_extension] at hc
  simp only [X, xi, map_mul, map_ofNat, ← hc, map_add, map_div₀, map_one]

theorem X_real_pos (x : ℝ) : 0 < (X x).re := by
  have h := ThetaMellinRealAxis.thetaSeries_mellin_re_pos_ofReal (1/2 + x)
  rw [thetaSeries_mellin_eq_extension, ofReal_add, ofReal_div, ofReal_one, ofReal_ofNat] at h
  simp only [X, xi, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero]
  exact mul_pos (by norm_num) h

theorem X_zero_ne : X 0 ≠ 0 := by
  have h := X_real_pos 0
  intro he
  simp [he] at h

theorem xi_nonzero_right {s : ℂ} (h : 1 ≤ s.re) : xi s ≠ 0 := by
  by_cases h1 : s = 1
  · rw [h1, xi_at_poles.2]
    norm_num
  have h0 : 0 < s.re := zero_lt_one.trans_le h
  have hs : s ≠ 0 := by rintro rfl; simp at h0
  rw [xi_eq_zeta h0 h1]
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hs (sub_ne_zero.mpr h1)) two_ne_zero)
    (Gammaℝ_ne_zero_of_re_pos h0)) (riemannZeta_ne_zero_of_one_le_re h)

theorem xi_zero_strip {s : ℂ} (hz : xi s = 0) : 0 < s.re ∧ s.re < 1 := by
  constructor
  · by_contra! h
    apply xi_nonzero_right (s := 1-s) (by rw [sub_re, one_re]; linarith)
    exact (xi_one_sub s).trans hz
  · exact lt_of_not_ge (fun h => xi_nonzero_right h hz)

theorem xi_zero_iff_nontrivial (s : ℂ) :
    xi s = 0 ↔ riemannZeta s = 0 ∧ (¬ ∃ n : ℕ, s = -2 * (n + 1)) ∧ s ≠ 1 := by
  constructor
  · intro hz
    obtain ⟨hl, hr⟩ := xi_zero_strip hz
    refine ⟨(mellinExtension_zero_iff_zeta s hl hr).mp ?_, ?_, ?_⟩
    · exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
    · rintro ⟨n, rfl⟩
      simp [mul_re] at hl
      linarith [Nat.cast_nonneg (α := ℝ) n]
    · rintro rfl
      simp at hr
  · rintro ⟨hz, htriv, h1⟩
    have h0 : s ≠ 0 := by rintro rfl; norm_num [riemannZeta_zero] at hz
    have hg : Gammaℝ s ≠ 0 := by
      intro h
      obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp h
      cases n with
      | zero => exact h0 (by simpa using hn)
      | succ n => exact htriv ⟨n, hn.trans (by rw [Nat.cast_succ]; ring)⟩
    rw [riemannZeta_def_of_ne_zero h0] at hz
    rw [xi_eq_completed h0 h1, (div_eq_zero_iff.mp hz).resolve_right hg, mul_zero]

theorem rh_iff_X : RiemannHypothesis ↔ ∀ z : ℂ, X z = 0 → z.re = 0 := by
  constructor
  · intro rh z hz
    obtain ⟨ha,hb,hc⟩ := (xi_zero_iff_nontrivial _).mp hz
    have h := rh _ ha hb hc
    simp at h
    exact h
  · intro h s ha hb hc
    have hz : X (s-1/2) = 0 := by
      rw [X, add_sub_cancel, xi_zero_iff_nontrivial]
      exact ⟨ha,hb,hc⟩
    simpa [sub_eq_zero] using h _ hz

/-- The order assertion holds throughout the open strip, including multiple zeros. -/
theorem X_order {z : ℂ} (hl : 0 < (1/2 + z).re) (hr : (1/2 + z).re < 1) :
    analyticOrderAt X z = analyticOrderAt riemannZeta (1/2 + z) := by
  let g : ℂ → ℂ := fun z => 1/2 + z
  let s := g z
  have h0 : s ≠ 0 := ne_of_apply_ne re (ne_of_gt hl)
  have h1 : s ≠ 1 := ne_of_apply_ne re (ne_of_lt hr)
  have hh : HasDerivAt g 1 z := (hasDerivAt_id' z).const_add (1/2)
  change analyticOrderAt (xi ∘ g) z = analyticOrderAt riemannZeta s
  rw [analyticOrderAt_comp_of_deriv_ne_zero (show AnalyticAt ℂ g z by unfold g; fun_prop)
    (by rw [hh.deriv]; norm_num)]
  let F : ℂ → ℂ := fun w => w * (w-1) / 2 * Gammaℝ w
  have hg : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hl
  have hGa : AnalyticAt ℂ Gammaℝ s := by
    have h := analyticOnNhd_univ_iff_differentiable.mpr differentiable_Gammaℝ_inv s (mem_univ s)
    change AnalyticAt ℂ (Gammaℝ⁻¹) s at h
    simpa only [inv_inv] using h.inv (inv_ne_zero hg)
  have hF : AnalyticAt ℂ F s :=
    (show AnalyticAt ℂ (fun w : ℂ => w*(w-1)/2) s by fun_prop).mul hGa
  have hFn : F s ≠ 0 := mul_ne_zero
    (div_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1)) two_ne_zero) hg
  have he : xi =ᶠ[𝓝 s] F * riemannZeta := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hl,
      eventually_ne_nhds h1] with w hw hn
    exact xi_eq_zeta hw hn
  change analyticOrderAt xi s = _
  rw [analyticOrderAt_congr he, analyticOrderAt_mul hF (analyticOn_riemannZeta s h1),
    analyticOrderAt_eq_zero.mpr (Or.inr hFn), zero_add]

end RHPhaseParity
#print axioms RHPhaseParity.xi_entire
#print axioms RHPhaseParity.X_entire
#print axioms RHPhaseParity.xi_at_poles
#print axioms RHPhaseParity.xi_eq_completed
#print axioms RHPhaseParity.xi_eq_zeta
#print axioms RHPhaseParity.xi_one_sub
#print axioms RHPhaseParity.X_neg
#print axioms RHPhaseParity.X_conj
#print axioms RHPhaseParity.X_real_pos
#print axioms RHPhaseParity.X_zero_ne
#print axioms RHPhaseParity.xi_nonzero_right
#print axioms RHPhaseParity.xi_zero_strip
#print axioms RHPhaseParity.xi_zero_iff_nontrivial
#print axioms RHPhaseParity.rh_iff_X
#print axioms RHPhaseParity.X_order
