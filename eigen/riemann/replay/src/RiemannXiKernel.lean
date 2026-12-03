import Mathlib
import ThetaMellinXi
import ThetaMellinRealAxis
import RiemannChallengeAdapter
import VolterraCore

open Complex MeasureTheory Set ThetaMellinExchange ThetaXiContinuation

namespace RiemannXiKernel

noncomputable def kernel (x : ℝ) : ℂ := (Real.exp (x/2) : ℂ) * thetaSeries (Real.exp x)
noncomputable def param (α : ℂ) : ℂ := 1/2 + I*α
noncomputable def xiFourier (α : ℂ) : ℂ := ∫ x : ℝ, exp (I*α*x)*kernel x

theorem xi_kernel_positive (x : ℝ) : 0 < (kernel x).re := by
  simpa only [kernel, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using mul_pos (Real.exp_pos (x/2))
    (ThetaMellinRealAxis.thetaSeries_re_pos _ (Real.exp_pos x))

theorem xi_kernel_even (x : ℝ) : kernel (-x) = kernel x := by
  have h : (Real.exp (-x/2) : ℂ) * Real.exp x = (Real.exp (x/2) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, show -x/2+x=x/2 by ring]
  unfold kernel
  rw [Real.exp_neg x, ThetaSeriesDifferentiation.thetaSeries_inv _ (Real.exp_pos x), ← mul_assoc, h]

private theorem integrand_eq (α : ℂ) (x : ℝ) :
    exp (I*α*x)*kernel x = Real.exp x •
      ((Real.exp x : ℂ)^(param α-1) • thetaSeries (Real.exp x)) := by
  have hx : (Real.exp x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos x).ne'
  rw [cpow_def_of_ne_zero hx, ← ofReal_log (Real.exp_pos x).le, Real.log_exp]
  simp only [kernel, Complex.real_smul, smul_eq_mul, Complex.ofReal_exp, ofReal_div, ofReal_ofNat]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 2
  unfold param
  ring

theorem xi_fourier_kernel (α : ℂ) :
    Integrable (fun x : ℝ => exp (I*α*x)*kernel x) ∧ xiFourier α = mellinExtension (param α) := by
  have h := ThetaMellinXi.thetaSeries_hasMellin_all (param α)
  have hi := (integrable_comp_exp (fun t : ℝ => (t : ℂ)^(param α-1) • thetaSeries t)).mpr h.1
  refine ⟨?_, ?_⟩
  · simpa only [← integrand_eq α] using hi
  · unfold xiFourier
    simp_rw [integrand_eq]
    rw [integral_comp_exp (fun t : ℝ => (t : ℂ)^(param α-1) • thetaSeries t)]
    exact h.2

theorem xi_fourier_zero_iff_zeta (α : ℂ) (h0 : 0 < (param α).re) (h1 : (param α).re < 1) :
    xiFourier α = 0 ↔ riemannZeta (param α) = 0 := by
  rw [(xi_fourier_kernel α).2, mellinExtension_zero_iff_zeta _ h0 h1]

theorem matched_xi_states {α : ℂ} (hz : xiFourier α = 0) :
    volterraUminus kernel α = volterraUplus kernel α :=
  funext (volterra_states_equal_at_zero (xi_fourier_kernel α).1 hz)

/-- The precise remaining condition uses the actual Volterra states. It is not established here. -/
theorem rh_from_trace_separation
    (h : ∀ α : ℂ, 0 < α.im → α.im < 1/2 → α.re < -(1/5 : ℝ) →
      ∃ x : ℝ, volterraUminus kernel α x ≠ volterraUplus kernel α x) : RiemannHypothesis := by
  apply RiemannChallengeAdapter.rh_iff_halfXi_above_one_fifth.mpr
  intro s hs hs' ht hz
  let α : ℂ := I*(s-1/2)
  have hr : α.re = -s.im := by simp [α, mul_re, sub_im]
  have hi : α.im = s.re-1/2 := by simp [α, mul_im, sub_re]
  have hp : param α = 1-s := by unfold param α; linear_combination (s-1/2)*I_sq
  have hz' : xiFourier α = 0 := by
    rw [(xi_fourier_kernel α).2, hp, mellinExtension_one_sub]
    exact hz
  obtain ⟨x,hx⟩ := h α (by linarith) (by linarith) (by linarith)
  exact hx (congrFun (matched_xi_states hz') x)

end RiemannXiKernel

#print axioms RiemannXiKernel.xi_kernel_positive
#print axioms RiemannXiKernel.xi_kernel_even
#print axioms RiemannXiKernel.xi_fourier_kernel
#print axioms RiemannXiKernel.xi_fourier_zero_iff_zeta
#print axioms RiemannXiKernel.matched_xi_states
#print axioms RiemannXiKernel.rh_from_trace_separation
