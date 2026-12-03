import Mathlib

/-! §4 gives the derivative in the reflected coordinate t, not in physical x.
    This file checks the sign and limit algebra; it does not import RH claims. -/

open Filter Set MeasureTheory
open scoped Topology

namespace GreenOrientation

theorem reflected_derivative {M ρ : ℝ → ℝ} {x : ℝ}
    (h : HasDerivAt M (ρ (-x)) (-x)) :
    HasDerivAt (fun y => M (-y)) (-ρ (-x)) x := by
  simpa [Function.comp_def] using h.comp x (hasDerivAt_id x).neg

theorem reflected_finite {M ρ : ℝ → ℝ} {R : ℝ}
    (h : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt M (ρ t) t)
    (hi : IntervalIntegrable ρ volume 0 R) :
    (∫ t in (0 : ℝ)..R, ρ t) = M R - M 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt h hi

theorem physical_left_integral (ρ : ℝ → ℝ) (R : ℝ) :
    (∫ x in (-R)..(0 : ℝ), -ρ (-x)) = -(∫ t in (0 : ℝ)..R, ρ t) := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg]
  simp

theorem outward_limit {M E : ℝ → ℝ}
    (h : ∀ R ≥ 0, E R = M R - M 0) (hM : Tendsto M atTop (𝓝 0)) :
    Tendsto E atTop (𝓝 (-M 0)) := by
  have hx : Tendsto (fun R => M R - M 0) atTop (𝓝 (0 - M 0)) :=
    hM.sub tendsto_const_nhds
  have he : (fun R => M R - M 0) =ᶠ[atTop] E := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (h R hR).symm
  simpa only [zero_sub] using Tendsto.congr' he hx

theorem matched_outward_limits {ML MR EL ER : ℝ → ℝ} {left right : ℝ}
    (hL : ∀ R ≥ 0, EL R = ML R - ML 0) (hR : ∀ R ≥ 0, ER R = MR R - MR 0)
    (hML : Tendsto ML atTop (𝓝 0)) (hMR : Tendsto MR atTop (𝓝 0))
    (hEL : Tendsto EL atTop (𝓝 left)) (hER : Tendsto ER atTop (𝓝 right))
    (matchOrigin : ML 0 = MR 0) : left = right := by
  have hleft := tendsto_nhds_unique hEL (outward_limit hL hML)
  have hright := tendsto_nhds_unique hER (outward_limit hR hMR)
  rw [hleft, hright, matchOrigin]

/-- Nonvacuous control: equal origin traces, vanishing outer traces and
    strictly positive production on both sides coexist with a nonzero sum. -/
theorem positive_sum_counterexample :
    ∃ (M ρ : ℝ → ℝ),
      (∀ t : ℝ, HasDerivAt M (ρ t) t ∧ 0 < ρ t) ∧
      Tendsto M atTop (𝓝 0) ∧ M 0 = -1 ∧
      Tendsto (fun R => ∫ t in (0 : ℝ)..R, ρ t) atTop (𝓝 1) ∧
      (1 : ℝ) + 1 ≠ 0 := by
  let M : ℝ → ℝ := fun t => -Real.exp (-t)
  let ρ : ℝ → ℝ := fun t => Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt M (ρ t) t := by
    change HasDerivAt (-(fun s : ℝ => Real.exp (-s))) (ρ t) t
    simpa [ρ, Function.comp_def] using
      (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).neg)
  have hM : Tendsto M atTop (𝓝 0) := by
    simpa [M, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).neg
  have hz : M 0 = -1 := by simp [M]
  have hρ : Continuous ρ := Real.continuous_exp.comp continuous_neg
  have hl : ∀ R ≥ 0, (∫ t in (0 : ℝ)..R, ρ t) = M R - M 0 :=
    fun R _ => reflected_finite (fun t _ => hd t) (hρ.intervalIntegrable 0 R)
  refine ⟨M, ρ, fun t => ⟨hd t, Real.exp_pos _⟩, hM, hz, ?_, by norm_num⟩
  simpa [hz] using outward_limit hl hM

#print axioms reflected_derivative
#print axioms reflected_finite
#print axioms physical_left_integral
#print axioms outward_limit
#print axioms matched_outward_limits
#print axioms positive_sum_counterexample

end GreenOrientation
