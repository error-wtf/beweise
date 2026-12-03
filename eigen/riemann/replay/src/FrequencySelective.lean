import LaguerrePringsheimBridge
import Mathlib.Analysis.Analytic.OfScalars

open Complex Filter Set JumpTransfer
open scoped Topology

namespace RHResearch.FrequencySelective
open LaguerrePringsheim

/-- The multiplier of a Mellin pole in the Cayley coordinate. -/
noncomputable def mode (δ T : ℝ) : ℂ :=
  (⟨1 + δ, T⟩ : ℂ) / ⟨δ - 1, T⟩

theorem mode_normSq (δ T : ℝ) :
    normSq (mode δ T) = ((1+δ)^2+T^2)/((1-δ)^2+T^2) := by
  rw [mode, normSq_div]
  simp only [normSq_apply]
  congr 1 <;> ring

theorem mode_trichotomy (δ T : ℝ) (hδ : δ < 1) :
    (‖mode δ T‖ < 1 ↔ δ < 0) ∧
    (‖mode δ T‖ = 1 ↔ δ = 0) ∧
    (1 < ‖mode δ T‖ ↔ 0 < δ) := by
  have hD : 0 < (1-δ)^2+T^2 := by
    have hp : 0 < (1-δ)^2 := pow_pos (by linarith) _
    positivity
  have h := mode_normSq δ T
  rw [normSq_eq_norm_sq] at h

  have hlt : ‖mode δ T‖ ^ 2 < 1 ↔ δ < 0 := by
    rw [h, div_lt_iff₀ hD, one_mul]
    constructor <;> intro H <;> nlinarith
  have hgt : 1 < ‖mode δ T‖ ^ 2 ↔ 0 < δ := by
    rw [h, lt_div_iff₀ hD, one_mul]
    constructor <;> intro H <;> nlinarith
  have heq : ‖mode δ T‖ ^ 2 = 1 ↔ δ = 0 := by
    rw [h, div_eq_iff hD.ne', one_mul]
    constructor <;> intro H <;> nlinarith
  have hn := norm_nonneg (mode δ T)
  exact ⟨(by constructor <;> intro H
             · exact hlt.mp (by nlinarith)
             · have := hlt.mpr H; nlinarith),
         (by constructor <;> intro H
             · exact heq.mp (by rw [H]; norm_num)
             · have := heq.mpr H; nlinarith),
         (by constructor <;> intro H
             · exact hgt.mp (by nlinarith)
             · have := hgt.mpr H; nlinarith)⟩

theorem mode_detuning (δ T τ : ℝ) :
    normSq (mode δ (T-τ)) = 1 + 4*δ/((1-δ)^2+(T-τ)^2) ∨ (δ = 1 ∧ T = τ) := by
  by_cases h : (1-δ)^2+(T-τ)^2 = 0
  · right
    constructor <;> nlinarith [sq_nonneg (1-δ), sq_nonneg (T-τ)]
  · left
    rw [mode_normSq]
    field_simp
    ring

theorem aligned_w (δ : ℝ) :
    toW ((1/2 : ℂ) + (δ : ℂ)) = (((δ-1)/(δ+1) : ℝ) : ℂ) := by
  push_cast
  unfold toW
  ring_nf

theorem aligned_mode_norm (δ : ℝ) (hlo : 0 < δ) (hhi : δ < 1) :
    ‖mode δ 0‖ = (1+δ)/(1-δ) := by
  have he : mode δ 0 = (((1+δ)/(δ-1) : ℝ) : ℂ) := by
    push_cast
    unfold mode
    apply congrArg₂ (· / ·) <;> (apply Complex.ext <;> simp)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (by linarith),
    abs_of_neg (by linarith : δ-1 < 0)]
  ring_nf

/-- Removal of the affine interpolation at 0 and 1, for an individual pole. -/
theorem mellinPoleInterpolation (s z : ℂ) (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hz : z ≠ 0) (hz1 : z ≠ 1) (hsz : s ≠ z) :
    (1/(s-z) - ((1-s)*(1/(-z)) + s*(1/(1-z)))) / (s*(s-1)) =
      1/(z*(z-1)*(s-z)) := by
  have hzs : (1 : ℂ) ≠ z := Ne.symm hz1
  field_simp [hs, hz, sub_ne_zero.mpr hs1, sub_ne_zero.mpr hz1,
    sub_ne_zero.mpr hsz, sub_ne_zero.mpr hzs]
  ring

noncomputable def ordinaryLaguerreCoeff (k j : ℕ) : ℚ :=
  (-1)^j * (k.choose j : ℚ) / (j.factorial : ℚ)

noncomputable def minusOneLaguerreCoeff : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | k+1, j+1 => (-1)^(j+1) * (k.choose j : ℚ) / ((j+1).factorial : ℚ)

/-- Coefficientwise ordinary Laguerre difference, including j=0 and j>k+1. -/
theorem laguerreDifference (k j : ℕ) :
    minusOneLaguerreCoeff (k+1) j = ordinaryLaguerreCoeff (k+1) j - ordinaryLaguerreCoeff k j := by
  cases j with
  | zero => simp [minusOneLaguerreCoeff, ordinaryLaguerreCoeff]
  | succ j =>
    simp only [minusOneLaguerreCoeff, ordinaryLaguerreCoeff, Nat.choose_succ_succ, Nat.cast_add]
    ring

noncomputable def shiftedProduct (τ : ℝ) (z : ℂ) : ℂ :=
  J (z + (τ : ℂ)*I) * J (z - (τ : ℂ)*I)

noncomputable def shiftedH (τ : ℝ) (w : ℂ) : ℂ :=
  (logDeriv J (toS w + (τ : ℂ)*I) + logDeriv J (toS w - (τ : ℂ)*I))/2

private theorem shiftedProduct_analytic (τ : ℝ) (s : ℂ) :
    AnalyticAt ℂ (shiftedProduct τ) s := by
  have hj (z : ℂ) := analyticOnNhd_univ_iff_differentiable.mpr J_entire z (mem_univ z)
  exact ((hj _).comp (analyticAt_id.add analyticAt_const)).mul
    ((hj _).comp (analyticAt_id.sub analyticAt_const))

private theorem shiftedProduct_euler (τ : ℝ) (s : ℂ) (hs : 1 < s.re) :
    shiftedProduct τ s ≠ 0 := by
  unfold shiftedProduct
  exact mul_ne_zero (JumpLog.expanded (by simpa [Complex.mul_re] using hs)).1
    (JumpLog.expanded (by simpa [Complex.mul_re] using hs)).1

theorem shiftedH_eq_logDeriv (τ : ℝ) (w : ℂ)
    (hn : shiftedProduct τ (toS w) ≠ 0) :
    shiftedH τ w = logDeriv (shiftedProduct τ) (toS w) / 2 := by
  let a : ℂ := (τ : ℂ)*I
  let s := toS w
  have hn₁ : J (s+a) ≠ 0 := fun h => hn (by change J (s+a)*J (s-a) = 0; simp [h])
  have hn₂ : J (s-a) ≠ 0 := fun h => hn (by change J (s+a)*J (s-a) = 0; simp [h])
  have ha := ((J_entire (s+a)).hasDerivAt.comp s ((hasDerivAt_id' s).add_const a))
  have hb := ((J_entire (s-a)).hasDerivAt.comp s ((hasDerivAt_id' s).sub_const a))
  have hea : deriv (fun z => J (z+a)) s = deriv J (s+a) := by
    simpa [Function.comp_def] using ha.deriv
  have heb : deriv (fun z => J (z-a)) s = deriv J (s-a) := by
    simpa [Function.comp_def] using hb.deriv
  change (logDeriv J (s+a) + logDeriv J (s-a))/2 =
    logDeriv (fun z => J (z+a)*J (z-a)) s / 2
  rw [logDeriv_fun_mul s hn₁ hn₂ (by simpa [Function.comp_def] using ha.differentiableAt)
    (by simpa [Function.comp_def] using hb.differentiableAt)]
  simp only [logDeriv_apply, hea, heb]

/-- For each fixed frequency, an actual disk extension of the genuine germ excludes every right zero. -/
theorem rhOfShiftedDiskExtension (τ : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hg : F =ᶠ[𝓝 0] shiftedH τ) : RiemannHypothesis := by
  let U : Set ℂ := {s | 1/2 < s.re}
  let G := shiftedProduct τ
  have hG : AnalyticOnNhd ℂ G univ := fun z _ => shiftedProduct_analytic τ z
  have hw (s : ℂ) (hs : s ∈ U) : AnalyticAt ℂ toW s := by
    have hn : s + (1/2 : ℂ) ≠ 0 := by
      intro h
      have he := congrArg Complex.re h
      change 1/2 < s.re at hs
      simp at he
      linarith
    exact (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hn
  have ha : AnalyticOnNhd ℂ (fun s => 2 * F (toW s)) U := by
    intro s hs
    have hs' : toW s ∈ Metric.ball 0 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using toW_inDisk s hs
    exact analyticAt_const.mul ((hF (toW s) hs').comp (hw s hs))
  have hm : AnalyticOnNhd ℂ (fun s => (2 * F (toW s)) * G s) U :=
    fun s hs => (ha s hs).mul (hG s (mem_univ _))
  have hd : AnalyticOnNhd ℂ (deriv G) U := fun s _ => (hG s (mem_univ _)).deriv
  have hcenter : (3/2 : ℂ) ∈ U := by norm_num [U]
  have hto : Tendsto toW (𝓝 (3/2 : ℂ)) (𝓝 0) := by
    simpa [toW] using (hw _ hcenter).continuousAt.tendsto
  have hevent : ∀ᶠ s in 𝓝 (3/2 : ℂ), 1 < s.re :=
    continuous_re.continuousAt.eventually (Ioi_mem_nhds (by norm_num))
  have heq : (fun s => (2 * F (toW s)) * G s) =ᶠ[𝓝 (3/2 : ℂ)] deriv G := by
    filter_upwards [hto.eventually hg, hevent] with s h hs
    have hh : 1/2 < s.re := by linarith
    have hne : G s ≠ 0 := shiftedProduct_euler τ s hs
    rw [h, shiftedH_eq_logDeriv _ _ (by rwa [toS_toW s hh]), toS_toW s hh]
    change (2 * (logDeriv G s / 2)) * G s = deriv G s
    rw [show (2 : ℂ) * (logDeriv G s / 2) = logDeriv G s by ring,
      logDeriv_apply, div_mul_cancel₀ _ hne]
  have hc := hm.eqOn_of_preconnected_of_eventuallyEq hd
    (convex_halfSpace_re_gt (1/2 : ℝ)).isPreconnected hcenter heq
  have hnon (s : ℂ) (hs : s ∈ U) : G s ≠ 0 := by
    have hn : ¬ ∀ᶠ z in 𝓝 s, G z = 0 := by
      intro h
      have hg0 := hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ s) h
      exact shiftedProduct_euler τ 2 (by norm_num) (hg0 (mem_univ (2 : ℂ)))
    apply nonzeroOfLocalLogDerivFloor (hG s (mem_univ _)) hn ((2 * F (toW s)).re - 1)
    have hcont := continuous_re.continuousAt.comp (ha s hs).continuousAt
    have hs' : 1/2 < s.re := hs
    filter_upwards [hcont.tendsto.eventually_const_lt (sub_lt_self _ zero_lt_one),
      continuous_re.continuousAt.eventually (Ioi_mem_nhds hs')]
      with z hz hzU hjz
    have hval : 2 * F (toW z) = logDeriv G z := (eq_div_iff hjz).2 (hc hzU)
    rw [← hval]
    exact hz.le
  apply rhOfRightLocalFloor
  intro s h₁ _
  have hzero (z : ℂ) (hz : 1/2 < z.re) : J z ≠ 0 := by
    intro h
    have hh := hnon (z - (τ : ℂ)*I) (by change 1/2 < (z - (τ : ℂ)*I).re; simpa [Complex.mul_re] using hz)
    apply hh
    change J (z - (τ : ℂ)*I + (τ : ℂ)*I) * J (z - (τ : ℂ)*I - (τ : ℂ)*I) = 0
    rw [sub_add_cancel, h, zero_mul]
  have hj := analyticOnNhd_univ_iff_differentiable.mpr J_entire s (mem_univ s)
  have hcont : ContinuousAt (fun z => (logDeriv J z).re) s :=
    continuous_re.continuousAt.comp (hj.deriv.continuousAt.div hj.continuousAt (hzero s h₁))
  refine ⟨(logDeriv J s).re - 1, ?_⟩
  filter_upwards [hcont.tendsto.eventually_const_lt (sub_lt_self _ zero_lt_one)] with z hz _
  exact hz.le

theorem rhOfShiftedTaylorRadius (τ : ℝ) {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hg : HasFPowerSeriesAt (shiftedH τ) p 0) (hr : 1 ≤ p.radius) : RiemannHypothesis := by
  have hps := p.hasFPowerSeriesOnBall (zero_lt_one.trans_le hr)
  apply rhOfShiftedDiskExtension τ (F := p.sum)
  · intro w hw
    apply hps.analyticAt_of_mem
    have hlt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    apply mem_eball_zero_iff.mpr
    refine lt_of_lt_of_le ?_ hr
    rw [enorm_eq_nnnorm]
    exact_mod_cast hlt
  · filter_upwards [hps.hasFPowerSeriesAt.eventually_hasSum, hg.eventually_hasSum] with w h₁ h₂
    simpa using h₁.unique h₂

#print axioms mode_normSq
#print axioms mode_trichotomy
#print axioms mode_detuning
#print axioms aligned_w
#print axioms aligned_mode_norm
#print axioms mellinPoleInterpolation
#print axioms laguerreDifference
#print axioms shiftedH_eq_logDeriv
#print axioms rhOfShiftedDiskExtension
#print axioms rhOfShiftedTaylorRadius
end RHResearch.FrequencySelective
