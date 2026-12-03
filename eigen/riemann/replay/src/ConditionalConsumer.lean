import LogPole
import TraceCriterion
import JumpLog

open Complex Filter Set JumpTransfer RiemannXiKernel
open scoped Topology

namespace RHResearch

/-- The outstanding analytic input; this is a definition, not an assertion of its truth. -/
def RightLocalFloor : Prop :=
  ∀ s : ℂ, 1/2 < s.re → s.re < 1 →
    ∃ b : ℝ, ∀ᶠ z in 𝓝 s, J z ≠ 0 → b ≤ (logDeriv J z).re

/-- Conditional only: the input is not discharged here or imported as an axiom. -/
theorem rhOfRightLocalFloor (H : RightLocalFloor) : RiemannHypothesis := by
  have ha : AnalyticOnNhd ℂ J univ := analyticOnNhd_univ_iff_differentiable.mpr J_entire
  have h2 : J (2 : ℂ) ≠ 0 := (JumpLog.expanded (by norm_num : 1 < (2 : ℂ).re)).1
  have hj (s : ℂ) (hlo : 1/2 < s.re) (hhi : s.re < 1) : J s ≠ 0 := by
    have hn : ¬ ∀ᶠ z in 𝓝 s, J z = 0 := by
      intro h
      have he := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ s) h
      exact h2 (he (mem_univ (2 : ℂ)))
    obtain ⟨b, hb⟩ := H s hlo hhi
    exact nonzeroOfLocalLogDerivFloor (ha s (mem_univ s)) hn b hb
  apply VolterraComparison.rh_iff_upper_jump_ne_zero.mpr
  intro α hp hh
  change D α ≠ 0
  rw [← D_reflect α]
  have he : (param (-α)).re = 1/2 + α.im := by simp [param, Complex.mul_re]
  have hneq := hj (param (-α)) (by rw [he]; linarith) (by rw [he]; linarith)
  have hparam : (param (-α) - 1/2) / I = -α := by
    unfold param
    rw [show (1 : ℂ)/2 + I*(-α) - 1/2 = I*(-α) by ring]
    field_simp [I_ne_zero]
  simpa only [J, hparam] using hneq

theorem rightLocalFloorOfRH (h : RiemannHypothesis) : RightLocalFloor := by
  intro s hlo hhi
  let α : ℂ := I * (s - 1/2)
  have he : α.im = s.re - 1/2 := by simp [α, Complex.mul_im, Complex.sub_re]
  have hn := VolterraComparison.rh_iff_upper_jump_ne_zero.mp h α
    (by rw [he]; linarith) (by rw [he]; linarith)
  change D α ≠ 0 at hn
  have harg : (s - 1/2) / I = -α := by
    apply (div_eq_iff I_ne_zero).2
    unfold α
    linear_combination (s - 1/2) * I_mul_I
  have hj : J s ≠ 0 := by
    unfold J
    rw [harg, D_reflect]
    exact hn
  have ha := analyticOnNhd_univ_iff_differentiable.mpr J_entire s (mem_univ s)
  have hc : ContinuousAt (fun z => (logDeriv J z).re) s :=
    continuous_re.continuousAt.comp (ha.deriv.continuousAt.div ha.continuousAt hj)
  refine ⟨(logDeriv J s).re - 1, ?_⟩
  filter_upwards [hc.tendsto.eventually_const_lt (sub_lt_self _ zero_lt_one)] with z hz _
  exact hz.le

theorem rightLocalFloor_iff_RH : RightLocalFloor ↔ RiemannHypothesis :=
  ⟨rhOfRightLocalFloor, rightLocalFloorOfRH⟩

#print axioms rhOfRightLocalFloor
#print axioms rightLocalFloorOfRH
#print axioms rightLocalFloor_iff_RH
end RHResearch
