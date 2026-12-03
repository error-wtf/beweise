import ConditionalConsumer
import Mathlib.Analysis.Complex.Convex

open Complex Filter Set JumpTransfer
open scoped Topology

namespace RHResearch.LaguerrePringsheim

noncomputable def toS (w : ℂ) : ℂ := 1/2 + (1+w)/(1-w)
noncomputable def toW (s : ℂ) : ℂ := (s-3/2)/(s+1/2)

theorem toS_zero : toS 0 = 3/2 := by norm_num [toS]

theorem toS_toW (s : ℂ) (hs : 1/2 < s.re) : toS (toW s) = s := by
  have hn : s + 1/2 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hd : 1 - toW s = 2/(s+1/2) := by
    apply (eq_div_iff hn).2
    unfold toW
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hn]
    ring
  have hd0 : 1 - toW s ≠ 0 := hd ▸ div_ne_zero (by norm_num) hn
  have hr : (1+toW s)/(1-toW s) = s-1/2 := by
    apply (div_eq_iff hd0).2
    rw [hd, ← mul_div_assoc]
    apply (eq_div_iff hn).2
    unfold toW
    rw [add_mul, one_mul, div_mul_cancel₀ _ hn]
    ring
  unfold toS
  rw [hr]
  ring

theorem toS_re (w : ℂ) : (toS w).re = 1/2 + (1 - normSq w)/normSq (1-w) := by
  simp only [toS, add_re, Complex.div_re, one_re, sub_re, add_im, one_im, sub_im,
    zero_add, zero_sub, normSq_apply]
  norm_num
  rw [← add_div]
  apply congrArg (fun t : ℝ => t / ((1-w.re)*(1-w.re) + w.im*w.im))
  ring

private theorem normSq_one_sub_pos {w : ℂ} (hw : w ≠ 1) : 0 < normSq (1-w) :=
  normSq_pos.mpr (sub_ne_zero.mpr hw.symm)

theorem toS_inRight_iff (w : ℂ) (hw : w ≠ 1) :
    1/2 < (toS w).re ↔ ‖w‖ < 1 := by
  rw [toS_re, lt_add_iff_pos_right, div_pos_iff_of_pos_right (normSq_one_sub_pos hw),
    sub_pos, normSq_eq_norm_sq]
  constructor <;> intro h <;> nlinarith [norm_nonneg w]

theorem toS_inEuler_iff (w : ℂ) (hw : w ≠ 1) :
    1 < (toS w).re ↔ ‖w-(1/3 : ℂ)‖ < 2/3 := by
  rw [toS_re, show (1 : ℝ) < 1/2 + (1 - normSq w)/normSq (1-w) ↔
    1/2 < (1 - normSq w)/normSq (1-w) by constructor <;> intro h <;> linarith,
    lt_div_iff₀ (normSq_one_sub_pos hw)]
  have he : normSq (w-(1/3 : ℂ)) = (w.re-1/3)^2 + w.im^2 := by
    simp [normSq_apply]; ring
  have hn : ‖w-(1/3 : ℂ)‖ ^ 2 = (w.re-1/3)^2 + w.im^2 := by
    rw [← normSq_eq_norm_sq, he]
  have hsub : normSq (1-w) = (1-w.re)^2 + w.im^2 := by
    simp [normSq_apply]; ring
  rw [hsub, normSq_apply]
  constructor <;> intro h <;> nlinarith [norm_nonneg (w-(1/3 : ℂ))]

theorem toW_toS (w : ℂ) (hw : w ≠ 1) : toW (toS w) = w := by
  have hd : 1-w ≠ 0 := sub_ne_zero.mpr hw.symm
  have he : toS w + 1/2 = 2/(1-w) := by unfold toS; field_simp; ring
  apply (div_eq_iff (he ▸ div_ne_zero (by norm_num) hd)).2
  unfold toS
  field_simp
  ring

theorem toW_inDisk (s : ℂ) (hs : 1/2 < s.re) : ‖toW s‖ < 1 := by
  have hn : s + 1/2 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith
  have hw : toW s ≠ 1 := by
    intro h
    have he := (div_eq_iff hn).1 h
    rw [one_mul] at he
    have ht := congrArg Complex.re he
    simp at ht
    linarith
  apply (toS_inRight_iff _ hw).1
  rwa [toS_toW s hs]

/-- The extension is an explicit hypothesis, not a theorem asserting a disk extension. -/
theorem rhOfDiskExtension {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hg : F =ᶠ[𝓝 0] fun w => logDeriv J (toS w)) : RiemannHypothesis := by
  let U : Set ℂ := {s | 1/2 < s.re}
  have hw (s : ℂ) (hs : s ∈ U) : AnalyticAt ℂ toW s := by
    have hn : s + (1/2 : ℂ) ≠ 0 := by
      intro h
      have he := congrArg Complex.re h
      change 1/2 < s.re at hs
      simp at he
      linarith
    unfold toW
    exact (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hn
  have hj : AnalyticOnNhd ℂ J univ := analyticOnNhd_univ_iff_differentiable.mpr J_entire
  have ha : AnalyticOnNhd ℂ (fun s => F (toW s)) U := by
    intro s hs
    exact (hF (toW s) (by simpa [Metric.mem_ball, dist_zero_right] using toW_inDisk s hs)).comp
      (hw s hs)
  have hm : AnalyticOnNhd ℂ (fun s => F (toW s) * J s) U :=
    fun s hs => (ha s hs).mul (hj s (mem_univ _))
  have hd : AnalyticOnNhd ℂ (deriv J) U := fun s _ => (hj s (mem_univ _)).deriv
  have hcenter : (3/2 : ℂ) ∈ U := by norm_num [U]
  have hto : Tendsto toW (𝓝 (3/2 : ℂ)) (𝓝 0) := by
    simpa [toW] using (hw _ hcenter).continuousAt.tendsto
  have hevent : ∀ᶠ s in 𝓝 (3/2 : ℂ), 1 < s.re :=
    continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
  have heq : (fun s => F (toW s) * J s) =ᶠ[𝓝 (3/2 : ℂ)] deriv J := by
    filter_upwards [hto.eventually hg, hevent] with s h hs
    have hh : 1/2 < s.re := by linarith
    rw [h, toS_toW s hh, logDeriv_apply, div_mul_cancel₀ _ (JumpLog.expanded hs).1]
  have hc := hm.eqOn_of_preconnected_of_eventuallyEq hd
    (convex_halfSpace_re_gt (1/2 : ℝ)).isPreconnected hcenter heq
  apply rhOfRightLocalFloor
  intro s h₁ _
  have hs : s ∈ U := h₁
  have hcont := continuous_re.continuousAt.comp (ha s hs).continuousAt
  refine ⟨(F (toW s)).re - 1, ?_⟩
  filter_upwards [hcont.tendsto.eventually_const_lt (sub_lt_self _ zero_lt_one),
    continuous_re.continuousAt.eventually (Ioi_mem_nhds h₁)] with z hz hzU hjz
  have hval : F (toW z) = logDeriv J z := (eq_div_iff hjz).2 (hc hzU)
  rw [← hval]
  exact hz.le

/-- The convergence-radius target suffices once the actual Taylor germ is bound to J. -/
theorem rhOfTaylorRadius {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hg : HasFPowerSeriesAt (fun w => logDeriv J (toS w)) p 0)
    (hr : 1 ≤ p.radius) : RiemannHypothesis := by
  have hr0 : 0 < p.radius := zero_lt_one.trans_le hr
  have hps := p.hasFPowerSeriesOnBall hr0
  apply rhOfDiskExtension (F := p.sum)
  · intro w hw
    apply hps.analyticAt_of_mem
    have hlt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    apply mem_eball_zero_iff.mpr
    refine lt_of_lt_of_le ?_ hr
    rw [enorm_eq_nnnorm]
    exact_mod_cast hlt
  · filter_upwards [hps.hasFPowerSeriesAt.eventually_hasSum, hg.eventually_hasSum] with w h₁ h₂
    simpa only [zero_add] using h₁.unique h₂

/-- Positive Taylor recentering: a uniform bound for all shifted partial budgets
forces convergence at the enlarged positive argument. The analytic origin of the
budgets is a separate premise, exposed here. -/
theorem summable_of_recenter_budget {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ, (∑ n ∈ Finset.range m, ∑ j ∈ Finset.range (n+1),
      b n * (x^j * y^(n-j) * (n.choose j : ℝ))) ≤ C) :
    Summable (fun n => b n * (x+y)^n) := by
  apply summable_of_sum_le (fun n => mul_nonneg (hb n) (pow_nonneg (add_nonneg hx hy) n))
  intro t
  obtain ⟨m, hm⟩ := Finset.exists_nat_subset_range t
  calc
    _ ≤ ∑ n ∈ Finset.range m, b n * (x+y)^n :=
      Finset.sum_le_sum_of_subset_of_nonneg hm
        (fun n _ _ => mul_nonneg (hb n) (pow_nonneg (add_nonneg hx hy) n))
    _ ≤ C := by simpa only [add_pow, Finset.mul_sum] using h m

#print axioms toS_zero
#print axioms toS_re
#print axioms toS_inRight_iff
#print axioms toS_inEuler_iff
#print axioms toS_toW
#print axioms toW_toS
#print axioms toW_inDisk
#print axioms rhOfDiskExtension
#print axioms rhOfTaylorRadius
#print axioms summable_of_recenter_budget

end RHResearch.LaguerrePringsheim
