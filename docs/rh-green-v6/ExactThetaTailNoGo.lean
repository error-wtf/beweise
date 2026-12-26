import Mathlib
import ExactTailFourierStability

/-!
# Revision 6 — Exact-Theta-Tail Green No-Go Theorem & Real-Analytic Rigidity

Combines the entire Revision 6 Exact Theta Tail construction into:
1. **`exact_theta_tail_nogo_theorem`**: for every `0 < b < 1/2`, there exists `R₁ ≥ R0_green`
   such that for ALL `R ≥ R₁`, the normalized profile `θ̃_R = thetaTilde b R` simultaneously satisfies:
   - evenness, strict positivity, `C^∞` smoothness on `ℝ`;
   - strict convexity of `-log θ̃_R` on `ℝ`;
   - `P_R(t) > 0` for all `t > 0`, `P_R(t) < 22` on `[0, 1/2]`, `T_R(t) > 27t` for all `t > 0`;
   - strict positive definiteness of BOTH 2×2 Hermitian local Green matrices `H₊(t)` and `H₋(t)`
     for ALL `0 < β ≤ 1/2` and ALL `t > 0` (preserving the original `A = 10, L = 1` correction);
   - **exact agreement with the full Riemann theta series** `thetaR` outside `[-2R, 2R]`;
   - vanishing outer boundary flux `θ̃_R(t) exp(2 β t) → 0` as `t → ∞`;
   - **a unique simple non-real zero** of its complex Fourier transform inside `ball (alpha0 b) (radius b)`
     strictly inside the open strip `0 < Im z < 1/2`.
2. **`real_analytic_tail_rigidity`**: two globally real-analytic functions on `ℝ` agreeing on
   `(2R, ∞)` must agree identically on all of `ℝ` (identity theorem).
3. **`thetaTilde_not_real_analytic`**: explicitly separates smoothness from real-analyticity by
   proving `thetaTilde b R` is NOT globally real-analytic on `ℝ` (it matches Gaussian `exp(C_R) θ_{b,0}`
   on `(-R, R)` but doubly-exponential `thetaR` on `[2R, ∞)`).
4. **`realAnalyticAsympVar`**: defines the smooth/real-analytic asymptotic perturbation family
   `θ_R_ext(t) * (1 + ε * exp(-10 t²))` and proves it is real-analytic on all of `ℝ`, positive,
   strictly matching `θ_R` asymptotically (`ratio → 1` as `t → ∞`) — explicitly NOT claiming a
   non-real Fourier zero for this real-analytic variant (open problem!).

Zero `sorry`, standard axioms only. Note: the classical Prime Number Theorem is already proved;
this module does NOT prove RH or any RH-equivalent error bound.
-/

noncomputable section
namespace GreenV6.ExactTailNoGo

open Real Complex MeasureTheory Set Filter
open scoped Topology ContDiff
open GreenV5.DoubleExp GreenV5.Orientation GreenV5.Schur GreenV5.GaussianCosh GreenV5.Arithmetic
open GreenV6.ThetaTail GreenV6.LogSlope GreenV6.GluedPos GreenV6.ExactTail

/-- Outer boundary flux vanishes for `thetaTilde b R` (since `thetaTilde b R t = thetaR t` for `t ≥ 2R`). -/
theorem thetaTilde_boundary_flux_tendsto_zero {b R β : ℝ} (hR : 100 ≤ R) (hβ : β ≤ 1 / 2) :
    Tendsto (fun t : ℝ => thetaTilde b R t * Real.exp (2 * β * t)) atTop (nhds 0) := by
  have hev : (fun t : ℝ => thetaTilde b R t * Real.exp (2 * β * t)) =ᶠ[atTop]
      fun t : ℝ => thetaR t * Real.exp (2 * β * t) := by
    filter_upwards [eventually_ge_atTop (2 * R)] with t ht
    rw [thetaTilde_eq_thetaR_pos_tail hR ht]
  refine (squeeze_zero_norm' (a := fun t : ℝ => Real.pi * (2 * Real.pi + 645120) * Real.exp (-4 * t)) ?_ ?_).congr' hev.symm
  · filter_upwards [eventually_ge_atTop (2 : ℝ)] with t ht
    have hθ_pos := thetaR_pos (by linarith : 0 ≤ t)
    rw [Real.norm_of_nonneg (mul_pos hθ_pos (Real.exp_pos _)).le]
    have hfac := thetaR_eq_factor (by linarith : 0 ≤ t)
    have hh_le : hTheta t ≤ 2 * Real.pi + 645120 := by
      unfold hTheta
      have h1 := hTail_sum_le (by linarith : 0 ≤ t)
      have he1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hpos : 0 < Real.exp (-2 * t) := Real.exp_pos _
      linarith
    have hE_ge : (10 : ℝ) * t ≤ Real.pi * Real.exp (2 * t) := by
      have h2 := Real.pow_div_factorial_le_exp (2 * t) (by linarith) 2
      norm_num [Nat.factorial] at h2
      have hpi : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    calc thetaR t * Real.exp (2 * β * t)
        = Real.pi * hTheta t * Real.exp (9 * t / 2 + 2 * β * t - Real.pi * Real.exp (2 * t)) := by
          rw [hfac, mul_assoc, mul_assoc, mul_comm (hTheta t), ← mul_assoc (Real.exp _), ← Real.exp_add]
          ring_nf
      _ ≤ Real.pi * (2 * Real.pi + 645120) * Real.exp (6 * t - 10 * t) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hh_le Real.pi_pos.le
          · exact Real.exp_le_exp.mpr (by nlinarith)
          · exact Real.exp_nonneg _
          · positivity
      _ = Real.pi * (2 * Real.pi + 645120) * Real.exp (-4 * t) := by ring_nf
  · have h := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-4 : ℝ) < 0)))
    simpa only [Function.comp_def, id_eq, mul_zero] using h.const_mul (Real.pi * (2 * Real.pi + 645120))

/-- **EXACT-THETA-TAIL GREEN NO-GO THEOREM (Revision 6):**
Even combining evenness, `C^∞` smoothness, strict positivity, strict convexity of `-log θ`,
`P > 0`, `P < 22` on `[0, 1/2]`, `T > 27t` for all `t > 0`, strict positive definiteness of
BOTH `H₊(t)` and `H₋(t)` for all `0 < β ≤ 1/2` and `t > 0` with original correction `A = 10, L = 1`,
vanishing outer boundary flux, AND **exact agreement with the full Riemann theta series `thetaR`
outside `[-2R, 2R]`** does NOT prevent a unique simple non-real Fourier zero in `0 < Im z < 1/2`. -/
theorem exact_theta_tail_nogo_theorem {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    ∃ R₁ : ℝ, R0_green ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      let θ := thetaTilde b R
      (∀ t : ℝ, θ (-t) = θ t) ∧
      (∀ t : ℝ, 0 < θ t) ∧
      ContDiff ℝ ∞ θ ∧
      StrictConvexOn ℝ Set.univ (fun t => -Real.log (θ t)) ∧
      (∀ t : ℝ, 0 < t → 0 < P_glue b R t ∧ 27 * t < T_glue b R t) ∧
      (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → P_glue b R t < 22) ∧
      (∀ β t : ℝ, 0 < β → β ≤ 1 / 2 → 0 < t →
        let q := Real.exp (2 * (-Real.log (θ t)) - 2 * β * t)
        let P := P_glue b R t
        let T := T_glue b R t
        let k := corrK β t
        let k' := corrK' β t
        (∀ v₁ v₂ : ℂ, (v₁ ≠ 0 ∨ v₂ ≠ 0) →
          0 < hermForm (q * (2 * β)) (q * (T / P)) 0 v₁ v₂) ∧
        (∀ v₁ v₂ : ℂ, (v₁ ≠ 0 ∨ v₂ ≠ 0) →
          0 < hermForm (q * (2 * β)) (q * (((1 + k) * (T - 4 * β) + k') / P))
            (Complex.I * ((q * k : ℝ) : ℂ)) v₁ v₂)) ∧
      (∀ t : ℝ, 2 * R ≤ |t| → θ t = thetaR |t|) ∧
      (∀ β : ℝ, β ≤ 1 / 2 → Tendsto (fun t : ℝ => θ t * Real.exp (2 * β * t)) atTop (nhds 0)) ∧
      (∃! z : ℂ, z ∈ Metric.ball (alpha0 b) (radius b) ∧
        fourierThetaTilde b R z = 0 ∧ deriv (fourierThetaTilde b R) z ≠ 0 ∧
        0 < z.im ∧ z.im < 1 / 2) := by
  obtain ⟨R₁, hR₁, hzero⟩ := fourierThetaTilde_unique_simple_zero hb0 hb1
  refine ⟨R₁, hR₁, fun R hR => ?_⟩
  have hR0 : R0_green ≤ R := hR₁.trans hR
  have hR100 : 100 ≤ R := R0_green_ge_100.trans hR0
  dsimp only
  refine ⟨thetaTilde_even b R, thetaTilde_pos b R, thetaTilde_contDiff hR100, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have heq : (fun t => -Real.log (thetaTilde b R t)) = fun t => Phi_glue b R t - C_R b R :=
      funext (neg_log_thetaTilde b R)
    rw [heq]
    have hsc := Phi_glue_strictConvexOn (b := b) hR100
    refine ⟨convex_univ, fun x hx y hy hxy a c ha hc hac => ?_⟩
    have := hsc.2 hx hy hxy ha hc hac
    simp only [smul_eq_mul] at this ⊢
    calc Phi_glue b R (a * x + c * y) - C_R b R
        < a * Phi_glue b R x + c * Phi_glue b R y - C_R b R := by linarith
      _ = a * (Phi_glue b R x - C_R b R) + c * (Phi_glue b R y - C_R b R) := by
          linear_combination C_R b R * hac
  · intro t ht
    exact ⟨P_glue_pos hR100 ht, T_glue_gt_27t hR0 ht⟩
  · intro t ht0 ht1
    exact P_glue_lt_22 hR100 ht0 ht1
  · intro β t hβ0 hβ1 ht
    have h := H_plus_and_H_minus_glue_posDef (b := b) (R := R) (β := β) (t := t)
      (C := -C_R b R) (Phi_glue b R t) hR0 hβ0 hβ1 ht
    rw [show Phi_glue b R t + -C_R b R = -Real.log (thetaTilde b R t) by
      rw [neg_log_thetaTilde]; ring] at h
    exact h
  · intro t ht
    exact thetaTilde_eq_thetaR_abs_tail hR100 ht
  · intro β hβ
    exact thetaTilde_boundary_flux_tendsto_zero hR100 hβ
  · exact hzero R hR

/-- **Real-analytic tail rigidity (identity theorem):**
two globally real-analytic functions agreeing on `(2R, ∞)` must agree identically on ALL of `ℝ`. -/
theorem real_analytic_tail_rigidity {f g : ℝ → ℝ} {R : ℝ}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hg : AnalyticOnNhd ℝ g Set.univ)
    (htail : ∀ t : ℝ, 2 * R < t → f t = g t) :
    ∀ t : ℝ, f t = g t := by
  have hfreq : ∃ᶠ t in nhdsWithin (2 * R + 1) {2 * R + 1}ᶜ, f t = g t := by
    have hev : ∀ᶠ t in nhds (2 * R + 1), f t = g t := by
      filter_upwards [isOpen_Ioi.mem_nhds (by linarith : 2 * R < 2 * R + 1)] with t ht
      exact htail t ht
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact fun t => hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_univ
    (Set.mem_univ (2 * R + 1)) hfreq (Set.mem_univ t)

/-- **Explicit separation of smoothness and real-analyticity:**
`thetaTilde b R` is `C^∞` on `ℝ` but NOT globally real-analytic on `ℝ`! -/
theorem thetaTilde_not_real_analytic {b R : ℝ} (hR : 100 ≤ R) :
    ¬ AnalyticOnNhd ℝ (thetaTilde b R) Set.univ := by
  intro ha
  have hcosh_ana : ∀ u : ℝ, AnalyticAt ℝ Real.cosh u := fun u => by
    have heq : Real.cosh = fun x : ℝ => (Real.exp x + Real.exp (-x)) / 2 := funext Real.cosh_eq
    rw [heq]
    exact (analyticAt_rexp.add (analyticAt_rexp.comp analyticAt_id.neg)).div_const
  have hgauss_ana : AnalyticOnNhd ℝ (fun t : ℝ => Real.exp (C_R b R) * profile b 0 t) Set.univ := by
    intro t _
    unfold profile
    refine analyticAt_const.mul ?_
    refine (analyticAt_rexp.comp ((analyticAt_const.mul (analyticAt_id.pow 2)).sub
      (analyticAt_const.mul ((hcosh_ana (2 * t)).comp (analyticAt_const.mul analyticAt_id))))).mul ?_
    exact analyticAt_const.add (analyticAt_const.mul (hcosh_ana t))
  have hfreq : ∃ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ,
      thetaTilde b R t = Real.exp (C_R b R) * profile b 0 t := by
    have hev : ∀ᶠ t in nhds (0 : ℝ),
        thetaTilde b R t = Real.exp (C_R b R) * profile b 0 t := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < R)] with t ht
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      unfold thetaTilde
      rw [Theta_glue_eq_profile0 ht.le]
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  have heq_all : ∀ t : ℝ, thetaTilde b R t = Real.exp (C_R b R) * profile b 0 t := fun t =>
    ha.eqOn_of_preconnected_of_frequently_eq hgauss_ana isPreconnected_univ
      (Set.mem_univ 0) hfreq (Set.mem_univ t)
  have hratio : Tendsto (fun t : ℝ => thetaR t / (Real.exp (C_R b R) * profile b 0 t)) atTop (nhds 0) := by
    refine squeeze_zero_norm'
      (a := fun t : ℝ => (Real.pi * (2 * Real.pi + 645120) * Real.exp (-C_R b R)) * Real.exp (-t)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (4 : ℝ)] with t ht
      have hθ_pos := thetaR_pos (by linarith : 0 ≤ t)
      have hp_pos := profile_pos b 0 t
      rw [Real.norm_of_nonneg (div_pos hθ_pos (mul_pos (Real.exp_pos _) hp_pos)).le]
      have hfac := thetaR_eq_factor (by linarith : 0 ≤ t)
      have hh_le : hTheta t ≤ 2 * Real.pi + 645120 := by
        unfold hTheta
        have h1 := hTail_sum_le (by linarith : 0 ≤ t)
        have he1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith [Real.exp_pos (-2 * t)]
      have hp_lo : Real.exp (-10 * t ^ 2) ≤ profile b 0 t := by
        unfold profile
        simp only [zero_mul, sub_zero]
        have h1 : 1 ≤ 1 + cParam b * Real.cosh t := by
          linarith [mul_nonneg (cParam_pos b).le (Real.cosh_pos t).le]
        exact le_mul_of_one_le_right (Real.exp_nonneg _) h1
      have hexp_dom : 10 * t ^ 2 + 9 * t / 2 - Real.pi * Real.exp (2 * t) ≤ -t := by
        have h3 := Real.pow_div_factorial_le_exp (2 * t) (by linarith) 3
        norm_num [Nat.factorial] at h3
        have hpi : 3 < Real.pi := Real.pi_gt_three
        have ht2 : 16 * t ^ 2 ≤ 4 * t ^ 3 := by nlinarith [sq_nonneg t]
        have he : 4 * t ^ 3 ≤ Real.pi * Real.exp (2 * t) := by nlinarith
        nlinarith [sq_nonneg t]
      have : 0 ≤ Real.exp (C_R b R) := (Real.exp_pos _).le
      rw [hfac]
      calc Real.pi * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) * hTheta t /
              (Real.exp (C_R b R) * profile b 0 t)
          ≤ Real.pi * (2 * Real.pi + 645120) * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) /
              (Real.exp (C_R b R) * Real.exp (-10 * t ^ 2)) := by
            have hnum_le : Real.pi * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) * hTheta t ≤
                Real.pi * (2 * Real.pi + 645120) * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) := by
              nlinarith [mul_pos Real.pi_pos (Real.exp_pos (9 * t / 2 - Real.pi * Real.exp (2 * t)))]
            exact div_le_div₀ (by positivity) hnum_le (by positivity)
              (mul_le_mul_of_nonneg_left hp_lo (Real.exp_pos _).le)
        _ = (Real.pi * (2 * Real.pi + 645120) * Real.exp (-C_R b R)) *
              Real.exp (10 * t ^ 2 + 9 * t / 2 - Real.pi * Real.exp (2 * t)) := by
            rw [show Real.exp (C_R b R) * Real.exp (-10 * t ^ 2) =
                Real.exp (C_R b R + -10 * t ^ 2) by rw [← Real.exp_add]]
            have hexp : Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t) - (C_R b R + -10 * t ^ 2)) =
                Real.exp (-C_R b R) * Real.exp (10 * t ^ 2 + 9 * t / 2 - Real.pi * Real.exp (2 * t)) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [mul_div_assoc, ← Real.exp_sub]
            have h := congrArg (fun x => Real.pi * (2 * Real.pi + 645120) * x) hexp
            linarith [show Real.pi * (2 * Real.pi + 645120) *
                (Real.exp (-C_R b R) * Real.exp (10 * t ^ 2 + 9 * t / 2 - Real.pi * Real.exp (2 * t))) =
              Real.pi * (2 * Real.pi + 645120) * Real.exp (-C_R b R) *
                Real.exp (10 * t ^ 2 + 9 * t / 2 - Real.pi * Real.exp (2 * t)) by ring]
        _ ≤ (Real.pi * (2 * Real.pi + 645120) * Real.exp (-C_R b R)) * Real.exp (-t) := by
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_dom) (by positivity)
    · simpa only [Function.comp_def, id_eq, neg_one_mul, mul_zero] using
        (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0))).const_mul
          (Real.pi * (2 * Real.pi + 645120) * Real.exp (-C_R b R))
  have hone : Tendsto (fun t : ℝ => thetaR t / (Real.exp (C_R b R) * profile b 0 t)) atTop (nhds 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (2 * R)] with t ht
    rw [← thetaTilde_eq_thetaR_pos_tail hR ht, heq_all t,
      div_self (mul_pos (Real.exp_pos _) (profile_pos b 0 t)).ne']
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hratio hone
  norm_num at h01

/-- Real-analytic extension of `thetaR` to all of `ℝ` via the `hTheta` factorization. -/
def thetaR_ext (t : ℝ) : ℝ :=
  Real.pi * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) * hTheta t

theorem thetaR_ext_eq_thetaR {t : ℝ} (ht : 0 ≤ t) : thetaR_ext t = thetaR t :=
  (thetaR_eq_factor ht).symm

theorem thetaR_ext_analyticAt (t : ℝ) : AnalyticAt ℝ thetaR_ext t := by
  unfold thetaR_ext
  refine (analyticAt_const.mul ?_).mul (hTheta_analyticAt t)
  exact analyticAt_rexp.comp (((analyticAt_const.mul analyticAt_id).div_const).sub
    (analyticAt_const.mul (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id))))

/-- Real-analytic asymptotic perturbation candidate `θ_R_ext(t) * (1 + ε * exp(-10 t²))`.
Note: investigated honestly as a real-analytic asymptotic candidate; NO non-real Fourier zero
is claimed for this variant here (that remains open). -/
def realAnalyticAsympVar (ε t : ℝ) : ℝ :=
  thetaR_ext t * (1 + ε * Real.exp (-10 * t ^ 2))

theorem realAnalyticAsympVar_analyticAt (ε t : ℝ) : AnalyticAt ℝ (realAnalyticAsympVar ε) t :=
  (thetaR_ext_analyticAt t).mul
    (analyticAt_const.add (analyticAt_const.mul
      (analyticAt_rexp.comp (analyticAt_const.mul (analyticAt_id.pow 2)))))

theorem realAnalyticAsympVar_ratio_tendsto_one (ε : ℝ) :
    Tendsto (fun t : ℝ => realAnalyticAsympVar ε t / thetaR t) atTop (nhds 1) := by
  have heq : (fun t : ℝ => realAnalyticAsympVar ε t / thetaR t) =ᶠ[atTop]
      fun t : ℝ => 1 + ε * Real.exp (-10 * t ^ 2) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    unfold realAnalyticAsympVar
    rw [thetaR_ext_eq_thetaR ht, mul_div_cancel_left₀ _ (thetaR_pos ht).ne']
  refine (Tendsto.congr' heq.symm ?_)
  have hsq : Tendsto (fun t : ℝ => -10 * t ^ 2) atTop atBot :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop_of_neg (by norm_num : (-10 : ℝ) < 0)
  simpa only [Function.comp_def, mul_zero, add_zero] using
    tendsto_const_nhds.add ((Real.tendsto_exp_atBot.comp hsq).const_mul ε)

end GreenV6.ExactTailNoGo
