import Mathlib
import A11DirectClosure
import SmoothMellinFactorization
import SmoothBSplineExactIBP

/-!
# SmoothLandauClosure — Full Analytic Landau Continuation & RH Bridge for Smooth Windows (Revision 8 Audit Fix)

Resolves **Audit Defect V8-2** (`LargeDivisorNoGoAndBridge.lean:180`) and **Priorität 3**
of the Revision 8 mandatory audit correction (zero `sorry`, standard axioms only):

In the defective draft, `riemannZeta_ne_zero_of_inf_product` assumed the product identity on the
entire extended half-plane `Re z > -1/2 + ε` (which is only proved directly on `Re z > 0`).
Here we **actually prove** the analytic continuation via Landau's theorem, generalizing
`RH.A11.Closure.product_identity_of_elem_producer` (`A11DirectClosure.lean:463`):

1. **`mellinWOf W z := ∫ y in (1 : ℝ)..2, (W y : ℂ) * (y : ℂ) ^ (z - 1)`** is **entire** on `ℂ`
   for any continuous window `W : ℝ → ℝ` supported in `(1, 2)`.
2. **`product_identity_of_smooth_producer`:**
   For ANY continuous window `W` supported in `(1, 2)`, any `-1/2 < a < 0`, and any `C : ℝ`,
   assuming **ONLY** the one-sided arithmetic producer bound
   `∀ X ≥ 1, -C * X ^ a ≤ prodTW W X`, we **prove** (no extended-strip `hprod` assumed!):
   `∃ F : ℂ → ℂ, ∀ s : ℂ, a < s.re → zetaJ s * (F s - C / (s - a)) = (s - zetaJ s) * mellinWOf W s`.
3. **`riemannHypothesis_of_smooth_producer`:**
   Given a continuous window `W` supported in `(1, 2)` with `∀ z, z.re ≠ 0 → mellinWOf W z ≠ 0`,
   the one-sided arithmetic producer `∀ ε ∈ (0, 1/2), ∃ C, ∀ X ≥ 1, -C * X^(-1/2 + ε) ≤ prodTW W X`
   implies Mathlib's `RiemannHypothesis` — with zero hidden analytic hypotheses.
4. **`riemannHypothesis_of_bspline_producer`:**
   Concrete instantiation for the Revision 7/8 cubic B-spline producer `BwC X / X`
   (using `SmoothBSplineExactIBP.BwC_div_X_eq_prodTW`, `mellin_Wsm_eq_mellinFactorM4`, and
   `SmoothMellinFactorization.mellinFactorM_ne_zero`).
   The ONLY open hypothesis is `∀ ε ∈ (0, 1/2), ∃ C, ∀ X ≥ 1, -C * X^(-1/2 + ε) ≤ BwC X / X`.

Zero `sorry`, standard axioms only. The arithmetic producers (`BwC X / X`, `T_*(X)`, `R_∞(X)`)
and `RiemannHypothesis` remain strictly **OPEN**.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Nat
open Finset MeasureTheory Set Real Complex Filter Metric

namespace GreenV8.SmoothLandau

open RH.A11 RH.A11.Closure RH.A11.Zeta RH.A11.Continuation RH.A11.EtaExt
open GreenV8.SmoothMellin GreenV8.BSplineIBP

/-- Mellin transform `Ŵ(z) = ∫_1^2 W(y) y^{z-1} dy` of a window `W` supported in `(1, 2)`. -/
noncomputable def mellinWOf (W : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ y in (1 : ℝ)..2, (W y : ℂ) * (y : ℂ) ^ (z - 1)

/-- Auxiliary right-hand quotient `Q_W(C, a, s) = ((s - J(s)) Ŵ(s)) / J(s) + C / (s - a)`. -/
noncomputable def smoothQ (W : ℝ → ℝ) (C a : ℝ) (s : ℂ) : ℂ :=
  ((s - zetaJ s) * mellinWOf W s) / zetaJ s + (C : ℂ) / (s - (a : ℂ))

/-- `mellinWOf W` is an **entire function** on `ℂ` for any continuous `W : ℝ → ℝ`. -/
theorem mellinWOf_differentiable {W : ℝ → ℝ} (hcont : Continuous W) :
    Differentiable ℂ (mellinWOf W) := by
  intro s
  have h12 : (1 : ℝ) ≤ 2 := by norm_num
  have hW_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc (1 : ℝ) 2, |W y| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Set.Icc (1 : ℝ) 2)
    refine ⟨max M 0, le_max_right _ _, fun y hy => ?_⟩
    have : |W y| ≤ M := by simpa [Real.norm_eq_abs] using hM y hy
    exact this.trans (le_max_left _ _)
  obtain ⟨M, hM0, hM⟩ := hW_bound
  let F : ℂ → ℝ → ℂ := fun w y => (W y : ℂ) * (y : ℂ) ^ (w - 1)
  let F' : ℂ → ℝ → ℂ := fun w y => (W y : ℂ) * ((y : ℂ) ^ (w - 1) * Complex.log (y : ℂ))
  have hrew : mellinWOf W = fun w => ∫ y in Ioc (1 : ℝ) 2, F w y := by
    ext w; unfold mellinWOf; rw [intervalIntegral.integral_of_le h12]
  rw [hrew]
  let hbound_val : ℝ := M * (2 : ℝ) ^ (|s.re| + 1) * Real.log 2
  have hF_meas : ∀ᶠ w in nhds s, AEStronglyMeasurable (F w) (volume.restrict (Ioc (1 : ℝ) 2)) := by
    refine Filter.Eventually.of_forall fun w => ?_
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    intro y hy
    have hyp : 0 < y := by linarith [hy.1]
    exact ((Complex.continuous_ofReal.comp hcont).continuousAt.mul
      ((continuousAt_cpow_const (Or.inl (by simp [hyp]))).comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hF_int : Integrable (F s) (volume.restrict (Ioc (1 : ℝ) 2)) := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_ |>.mono_set Ioc_subset_Icc_self
    intro y hy
    have hyp : 0 < y := by linarith [hy.1]
    exact ((Complex.continuous_ofReal.comp hcont).continuousAt.mul
      ((continuousAt_cpow_const (Or.inl (by simp [hyp]))).comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  have hF'_meas : AEStronglyMeasurable (F' s) (volume.restrict (Ioc (1 : ℝ) 2)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
    refine ContinuousOn.congr
      (f := fun y : ℝ => (W y : ℂ) * ((y : ℂ) ^ (s - 1) * ((Real.log y : ℝ) : ℂ))) ?_
      (fun y hy => by dsimp [F']; rw [Complex.ofReal_log (by linarith [hy.1])])
    intro y hy
    have hyp : 0 < y := by linarith [hy.1]
    exact ((Complex.continuous_ofReal.comp hcont).continuousAt.mul
      (((continuousAt_cpow_const (Or.inl (by simp [hyp]))).comp Complex.continuous_ofReal.continuousAt).mul
        ((Complex.continuous_ofReal.continuousAt).comp (Real.continuousAt_log hyp.ne')))).continuousWithinAt
  have h_bound : ∀ᵐ y ∂(volume.restrict (Ioc (1 : ℝ) 2)), ∀ w ∈ ball s 1, ‖F' w y‖ ≤ hbound_val := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy w hw
    have hyp : 0 < y := by linarith [hy.1]
    have hlog_nn : 0 ≤ Real.log y := Real.log_nonneg hy.1.le
    have hlog_le : Real.log y ≤ Real.log 2 := Real.log_le_log hyp hy.2
    have hdist : |w.re - s.re| ≤ ‖w - s‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s)
    have hlt : ‖w - s‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hre_le : w.re - 1 ≤ |s.re| + 1 := by linarith [(abs_lt.mp (lt_of_le_of_lt hdist hlt)).2, le_abs_self s.re]
    have hpow_le : y ^ (w.re - 1) ≤ (2 : ℝ) ^ (|s.re| + 1) := by
      calc y ^ (w.re - 1) ≤ y ^ (|s.re| + 1) := Real.rpow_le_rpow_of_exponent_le hy.1.le hre_le
        _ ≤ (2 : ℝ) ^ (|s.re| + 1) := Real.rpow_le_rpow hyp.le hy.2 (by positivity)
    dsimp [F']
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hyp, ← Complex.ofReal_log hyp.le,
      Complex.norm_real, Real.norm_of_nonneg hlog_nn,
      show (w - 1).re = w.re - 1 by simp]
    calc |W y| * (y ^ (w.re - 1) * Real.log y)
        ≤ M * ((2 : ℝ) ^ (|s.re| + 1) * Real.log 2) :=
          mul_le_mul (hM y ⟨hy.1.le, hy.2⟩)
            (mul_le_mul hpow_le hlog_le hlog_nn (by positivity))
            (by positivity) hM0
      _ = hbound_val := by dsimp [hbound_val]; ring
  have hbound_int : Integrable (fun _ : ℝ => hbound_val) (volume.restrict (Ioc (1 : ℝ) 2)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)
  have h_diff : ∀ᵐ y ∂(volume.restrict (Ioc (1 : ℝ) 2)), ∀ w ∈ ball s 1,
      HasDerivAt (fun z : ℂ => F z y) (F' w y) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy w _
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hy.1] : y ≠ 0)
    have h1 : HasDerivAt (fun z : ℂ => z - 1) 1 w := (hasDerivAt_id w).sub_const 1
    have h2 : HasDerivAt (fun z : ℂ => (y : ℂ) ^ (z - 1))
        ((y : ℂ) ^ (w - 1) * Complex.log (y : ℂ) * 1) w := h1.const_cpow (Or.inl hyc)
    simpa [F, F'] using h2.const_mul (W y : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s one_pos)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

theorem smoothQ_differentiableAt {W : ℝ → ℝ} (hcont : Continuous W) {C a : ℝ} {s : ℂ}
    (hsa : a < s.re) (hJ : zetaJ s ≠ 0) :
    DifferentiableAt ℂ (smoothQ W C a) s := by
  unfold smoothQ
  have hnum : DifferentiableAt ℂ (fun w : ℂ => (w - zetaJ w) * mellinWOf W w) s :=
    (differentiableAt_id.sub (zetaJ_differentiable s)).mul (mellinWOf_differentiable hcont s)
  have h1 := hnum.div (zetaJ_differentiable s) hJ
  have hne : s - (a : ℂ) ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have h2 := (differentiableAt_const (C : ℂ)).div
    (differentiableAt_id.sub (differentiableAt_const (a : ℂ))) hne
  exact h1.add h2

/-- Measurability of `u ↦ prodTW W (exp u)` on `Ioi 0`. -/
theorem prodTW_exp_aestronglyMeasurable {W : ℝ → ℝ} (hcont : Continuous W) :
    AEStronglyMeasurable (fun u : ℝ => prodTW W (Real.exp u)) (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable (fun u : ℝ => prodTW W (Real.exp u)) := by
    unfold prodTW
    refine Measurable.tsum fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ite_false]
      exact measurable_const.mul (hcont.measurable.comp (measurable_const.div Real.continuous_exp.measurable))
  exact hm.aestronglyMeasurable

/-- Uniform boundedness `|prodTW W X| ≤ M` for any continuous window supported in `(1, 2)` and `X > 0`
(since at most `X` integers `n ∈ (X, 2X)` contribute, each with weight `≤ M / X`). -/
theorem prodTW_abs_le {W : ℝ → ℝ} (hcont : Continuous W)
    (hsupp : ∀ y : ℝ, (y ≤ 1 ∨ 2 ≤ y) → W y = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℝ, 1 ≤ X → |prodTW W X| ≤ 3 * M := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Set.Icc (1 : ℝ) 2)
  set M := max M0 0
  have hMnn : 0 ≤ M := le_max_right _ _
  have hW_bd : ∀ y : ℝ, |W y| ≤ M := fun y => by
    by_cases h : y ∈ Set.Icc (1 : ℝ) 2
    · have : |W y| ≤ M0 := by simpa [Real.norm_eq_abs] using hM0 y h
      exact this.trans (le_max_left _ _)
    · simp only [Set.mem_Icc, not_and_or, not_le] at h
      rw [hsupp y (by rcases h with h1 | h2; exact Or.inl h1.le; exact Or.inr h2.le), abs_zero]; exact hMnn
  refine ⟨M, hMnn, fun X hX => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  set S : Finset ℕ := Finset.Ico ⌊X⌋₊ ⌈2 * X⌉₊
  have hfin : prodTW W X = ∑ n ∈ S,
      if n = 0 then 0 else ((ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) * W ((n : ℝ) / X) := by
    unfold prodTW
    refine tsum_eq_sum fun n hn => ?_
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ite_false]
      simp only [S, Finset.mem_Ico, not_and_or, not_lt] at hn
      have hnot : (n : ℝ) / X ≤ 1 ∨ 2 ≤ (n : ℝ) / X := by
        rcases hn with hlo | hhi
        · left; rw [div_le_one hX0]
          exact (by exact_mod_cast (by omega : n ≤ ⌊X⌋₊) : (n : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le hX0.le)
        · right; rw [le_div_iff₀ hX0]
          exact (Nat.le_ceil _).trans (by exact_mod_cast hhi)
      rw [hsupp _ hnot, mul_zero]
  rw [hfin]
  have hcard : (S.card : ℝ) ≤ 3 * X := by
    have hnat : S.card = ⌈2 * X⌉₊ - ⌊X⌋₊ := by simp [S, Nat.card_Ico]
    have hle : ⌊X⌋₊ ≤ ⌈2 * X⌉₊ := by
      have hfl : (⌊X⌋₊ : ℝ) ≤ (⌈2 * X⌉₊ : ℝ) :=
        (Nat.floor_le hX0.le).trans (by linarith [Nat.le_ceil (2 * X)])
      exact_mod_cast hfl
    have hc : (S.card : ℝ) = (⌈2 * X⌉₊ : ℝ) - (⌊X⌋₊ : ℝ) := by rw [hnat, Nat.cast_sub hle]
    have h2 : (⌈2 * X⌉₊ : ℝ) < 2 * X + 1 := Nat.ceil_lt_add_one (by linarith)
    have h3 : X - 1 < (⌊X⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one X]
    linarith
  have hterm : ∀ n ∈ S,
      |if n = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) * W ((n : ℝ) / X)| ≤ M / X := by
    intro n hn
    by_cases h0 : n = 0
    · simp only [h0, ite_true, abs_zero]; positivity
    · simp only [h0, ite_false]
      by_cases hle : (n : ℝ) ≤ X
      · rw [hsupp _ (Or.inl ((div_le_one hX0).mpr hle)), mul_zero, abs_zero]; positivity
      · push Not at hle
        rw [abs_mul, abs_div, abs_of_pos (by linarith : (0 : ℝ) < (n : ℝ))]
        have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
        calc |(ArithmeticFunction.moebius n : ℝ)| / (n : ℝ) * |W ((n : ℝ) / X)|
            ≤ (1 / X) * M := mul_le_mul
              ((div_le_div_of_nonneg_right hμ (by linarith)).trans (div_le_div_of_nonneg_left zero_le_one hX0 hle.le))
              (hW_bd _) (abs_nonneg _) (by positivity)
          _ = M / X := by ring
  calc |∑ n ∈ S, if n = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) * W ((n : ℝ) / X)|
      ≤ ∑ n ∈ S, |if n = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) * W ((n : ℝ) / X)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ S, M / X := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (M / X) := by simp
    _ ≤ (3 * X) * (M / X) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 3 * M := by field_simp [hX0.ne']

/-- Change of variables `X = exp u`: `laplaceC (u ↦ prodTW W (exp u)) z = ∫_1^∞ prodTW W X * X^{-z-1} dX`. -/
theorem laplaceC_prodTW_eq_mellin {W : ℝ → ℝ} (z : ℂ) :
    laplaceC (fun u => prodTW W (Real.exp u)) z =
      ∫ X in Ioi (1 : ℝ), (prodTW W X : ℂ) * (X : ℂ) ^ (-z - 1) := by
  unfold laplaceC
  have himg : Real.exp '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
    ext X; simp only [Set.mem_image, Set.mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact Real.one_lt_exp_iff.mpr hu
    · intro hX; exact ⟨Real.log X, Real.log_pos hX, Real.exp_log (by linarith)⟩
  have hcv := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Ioi (0 : ℝ)) measurableSet_Ioi
    (f := Real.exp) (f' := Real.exp)
    (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
    (fun _ _ _ _ h => Real.exp_injective h)
    (fun X : ℝ => (prodTW W X : ℂ) * (X : ℂ) ^ (-z - 1))
  rw [himg] at hcv
  rw [hcv]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  rw [abs_of_pos (Real.exp_pos u), Complex.real_smul]
  have hpow : ((Real.exp u : ℝ) : ℂ) ^ (-z - 1) = Complex.exp ((-z - 1) * (u : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos u).ne'),
      ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp]; ring_nf
  rw [hpow, Complex.ofReal_exp]
  dsimp only
  symm
  calc Complex.exp (u : ℂ) * ((prodTW W (Real.exp u) : ℂ) * Complex.exp ((-z - 1) * (u : ℂ)))
      = (prodTW W (Real.exp u) : ℂ) * (Complex.exp (u : ℂ) * Complex.exp ((-z - 1) * (u : ℂ))) := by ring
    _ = (prodTW W (Real.exp u) : ℂ) * Complex.exp (-z * (u : ℂ)) := by
        rw [← Complex.exp_add]; congr 2; ring

theorem prodTW_laplace_integrableOn {W : ℝ → ℝ} (hcont : Continuous W)
    (hsupp : ∀ y : ℝ, (y ≤ 1 ∨ 2 ≤ y) → W y = 0) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => (prodTW W (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))) (Ioi (0 : ℝ)) := by
  obtain ⟨M, hMnn, hM⟩ := prodTW_abs_le hcont hsupp
  refine ((integrableOn_exp_mul_Ioi (a := -s.re) (by linarith) 0).const_mul (3 * M)).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable (prodTW_exp_aestronglyMeasurable hcont)).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
    show (-s * (u : ℂ)).re = -s.re * u by simp]
  exact mul_le_mul_of_nonneg_right (hM (Real.exp u) (Real.one_le_exp (le_of_lt hu))) (Real.exp_nonneg _)

/-- On `0 < Re s`, `laplaceC g s = smoothQ W C a s` unconditionally. -/
theorem laplaceC_eq_smoothQ_of_re_pos {W : ℝ → ℝ} (hcont : Continuous W)
    (hsupp : ∀ y : ℝ, (y ≤ 1 ∨ 2 ≤ y) → W y = 0) (C a : ℝ) (ha : a < 0)
    {s : ℂ} (hs : 0 < s.re) :
    laplaceC (fun u => prodTW W (Real.exp u) + C * Real.exp (a * u)) s = smoothQ W C a s := by
  have h1 := prodTW_laplace_integrableOn hcont hsupp hs
  have h2 : IntegrableOn (fun u : ℝ => ((C * Real.exp (a * u) : ℝ) : ℂ) *
      Complex.exp (-s * (u : ℂ))) (Ioi (0 : ℝ)) := by
    have hrew : (fun u : ℝ => ((C * Real.exp (a * u) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ))) =
        fun u : ℝ => (C : ℂ) * Complex.exp (-(s - (a : ℂ)) * (u : ℂ)) := by
      funext u; rw [Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hrew]
    exact (integrableOn_exp_mul_complex_Ioi (a := -(s - (a : ℂ))) (by simp; linarith) 0).const_mul _
  unfold laplaceC
  have hsplit : (fun u : ℝ => ((prodTW W (Real.exp u) + C * Real.exp (a * u) : ℝ) : ℂ) *
      Complex.exp (-s * (u : ℂ))) =
      fun u : ℝ => (prodTW W (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) +
               ((C * Real.exp (a * u) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) := by
    funext u; push_cast; ring
  rw [hsplit, integral_add h1 h2,
    show ∫ u in Ioi (0 : ℝ), (prodTW W (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) =
      laplaceC (fun u => prodTW W (Real.exp u)) s from rfl,
    laplaceC_prodTW_eq_mellin,
    mellin_TW_product_identity hcont hsupp hs,
    laplace_exp_eq_div C a (lt_trans ha hs)]
  unfold smoothQ mellinWOf
  have hs_ne : s ≠ 0 := by rintro rfl; simp at hs
  rw [zetaJ_of_ne_zero hs_ne]
  have hz_ne : riemannZeta (1 + s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  field_simp [hs_ne, hz_ne]

/-- **Audit Defect V8-2 FIXED — Genuine Landau Continuation for Smooth Windows:**
From **ONLY** the one-sided arithmetic producer `∀ X ≥ 1, -C * X^a ≤ prodTW W X` (`-1/2 < a < 0`)
and a continuous window `W` supported in `(1, 2)`, we **prove** the holomorphic product identity
on the entire extended half-plane `a < Re s` (ZERO assumed `hprod`!). -/
theorem product_identity_of_smooth_producer {W : ℝ → ℝ} (hcont : Continuous W)
    (hsupp : ∀ y : ℝ, (y ≤ 1 ∨ 2 ≤ y) → W y = 0)
    {a C : ℝ} (ha_gt : -1 / 2 < a) (ha_lt : a < 0)
    (hprod : ∀ X : ℝ, 1 ≤ X → -C * X ^ a ≤ prodTW W X) :
    ∃ F : ℂ → ℂ, ∀ s : ℂ, a < s.re →
      zetaJ s * (F s - (C : ℂ) / (s - (a : ℂ))) = (s - zetaJ s) * mellinWOf W s := by
  let g : ℝ → ℝ := fun u => prodTW W (Real.exp u) + C * Real.exp (a * u)
  have hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
    (prodTW_exp_aestronglyMeasurable hcont).add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u := by
    intro u hu
    have h := hprod (Real.exp u) (Real.one_le_exp (le_of_lt hu))
    rw [← Real.exp_mul, mul_comm u a] at h
    dsimp only [g]; linarith
  have hQ_eq_on_gt_a : ∀ σ : ℝ, a < σ → σ ≤ 1 →
      IntegrableOn (fun u : ℝ => g u * Real.exp (-σ * u)) (Ioi (0 : ℝ)) := by
    intro σ hσ_gt hσ_le
    let U : Set ℂ := {w : ℂ | a < w.re ∧ zetaJ w ≠ 0}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_compl_singleton.preimage zetaJ_differentiable.continuous)
    have hsub : (fun x : ℝ => (x : ℂ)) '' Icc σ 1 ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simp; linarith [hx.1],
        zetaJ_ne_zero_of_real_gt_neg_one_uncond (by linarith [ha_gt, hx.1])⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := compact_interval_uniform_ball hU_open hsub
    set r : ℝ := min r₀ 1
    have hr_pos : 0 < r := lt_min hr₀_pos zero_lt_one
    have hr_sub : ∀ b ∈ Icc σ 1, ball (b : ℂ) r ⊆ U :=
      fun b hb => (ball_subset_ball (min_le_left _ _)).trans (hr₀_sub b hb)
    have hstep_pos : 0 < r / 4 := by linarith
    let P : ℝ → Prop := fun b =>
      IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - r / 4) * u)) (Ioi (0 : ℝ)) ∧
      (∀ w ∈ ball (b : ℂ) (r / 4), laplaceC g w = smoothQ W C a w)
    have hP0 : P 1 := by
      have hpos_shift : 0 < 1 - r / 4 := by have : r ≤ 1 := min_le_right _ _; linarith
      have hint_t : IntegrableOn (fun u : ℝ => prodTW W (Real.exp u) * Real.exp (-(1 - r / 4) * u))
          (Ioi (0 : ℝ)) := by
        set s0 : ℂ := ((1 - r / 4 : ℝ) : ℂ)
        have hC_int := prodTW_laplace_integrableOn hcont hsupp (s := s0) (by simp [s0, hpos_shift])
        refine hC_int.re.congr_fun (fun u _ => ?_) measurableSet_Ioi
        change (((prodTW W (Real.exp u) : ℂ) * Complex.exp (-s0 * (u : ℂ))).re) = _
        have : Complex.exp (-s0 * (u : ℂ)) = ((Real.exp (-(1 - r / 4) * u) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; simp [s0]
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hint_e : IntegrableOn (fun u : ℝ => (C * Real.exp (a * u)) * Real.exp (-(1 - r / 4) * u))
          (Ioi (0 : ℝ)) := by
        have hrew : (fun u : ℝ => (C * Real.exp (a * u)) * Real.exp (-(1 - r / 4) * u)) =
            fun u => C * Real.exp ((a - (1 - r / 4)) * u) := by
          funext u; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hrew]; exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C
      refine ⟨(hint_t.add hint_e).congr_fun (fun u _ => by dsimp [g]; ring) measurableSet_Ioi, ?_⟩
      intro w hw
      have hw_re : 0 < w.re := by
        have hdist : |w.re - 1| ≤ ‖w - 1‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1)
        have hlt : ‖w - 1‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        linarith [(abs_lt.mp (lt_of_le_of_lt hdist hlt)).1]
      exact laplaceC_eq_smoothQ_of_re_pos hcont hsupp C a ha_lt hw_re
    have hadv : ∀ b ∈ Icc σ 1, P b → P (max σ (b - r / 4)) := by
      intro b hb ⟨hint_b, heq_b⟩
      have hQ_diff : DifferentiableOn ℂ (smoothQ W C a) (ball (b : ℂ) r) := fun w hw =>
        (smoothQ_differentiableAt hcont (hr_sub b hb hw).1 (hr_sub b hb hw).2).differentiableWithinAt
      let R : NNReal := ⟨3 * r / 4, by linarith⟩
      have hR_pos : 0 < R := by exact_mod_cast (by linarith : 0 < 3 * r / 4)
      have hQ_ps : HasFPowerSeriesOnBall (smoothQ W C a)
          (cauchyPowerSeries (smoothQ W C a) (b : ℂ) R) (b : ℂ) R :=
        ((hQ_diff.mono (closedBall_subset_ball (by change 3 * r / 4 < r; linarith))).diffContOnCl_ball Subset.rfl).hasFPowerSeriesOnBall hR_pos
      have hF_ps : HasFPowerSeriesOnBall (laplaceC g)
          (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) (b : ℂ)
          (ENNReal.ofReal (r / 4)) :=
        laplaceC_hasFPowerSeriesOnBall hg_m hg_nn hstep_pos hint_b
      have hQ_ps_eq : HasFPowerSeriesAt (smoothQ W C a)
          (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) (b : ℂ) := by
        refine (hF_ps.congr ?_).hasFPowerSeriesAt
        intro w hw; apply heq_b w
        rw [Metric.mem_eball, edist_dist] at hw; rw [Metric.mem_ball]
        exact (ENNReal.ofReal_lt_ofReal_iff hstep_pos).mp hw
      have hseries_eq :
          cauchyPowerSeries (smoothQ W C a) (b : ℂ) R =
          FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b) :=
        hQ_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries hQ_ps_eq
      have hz_mem : (-(r / 2) : ℂ) ∈ Metric.eball (0 : ℂ) R := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm,
          show (R : ENNReal) = ENNReal.ofReal (3 * r / 4) from
            (ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ 3 * r / 4)).symm]
        refine ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr ?_
        rw [norm_neg, show ((r / 2 : ℂ)) = ((r / 2 : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have hhasSum_half := hQ_ps.hasSum hz_mem
      rw [hseries_eq] at hhasSum_half
      have hsum_half : Summable (fun n : ℕ =>
          ((r / 2) ^ n / (n ! : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) := by
        have hre := Complex.reCLM.summable hhasSum_half.summable
        refine hre.congr fun n => ?_
        change ((FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n (fun _ => (-(r / 2) : ℂ))).re = _
        simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, momentCoeff]
        have hcast : (∫ u in Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) =
            ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := integral_ofReal
        rw [hcast]
        have hsign : (-1 : ℂ) ^ n * (-(r / 2 : ℂ)) ^ n = ((r / 2 : ℝ) : ℂ) ^ n := by
          rw [← mul_pow]; congr 1; push_cast; ring
        have heq_c : ((-1 : ℂ) ^ n / (n ! : ℂ) *
              ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) * (-(r / 2 : ℂ)) ^ n =
            ((((r / 2) ^ n / (n ! : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by
          calc _ = (((-1 : ℂ) ^ n * (-(r / 2 : ℂ)) ^ n) / (n ! : ℂ)) *
                  ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by ring
            _ = (((r / 2 : ℝ) : ℂ) ^ n / (n ! : ℂ)) *
                  ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by rw [hsign]
            _ = _ := by push_cast; rfl
        rw [heq_c, Complex.ofReal_re]
      have hm_int : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ n * g u * Real.exp (-b * u)) (Ioi (0 : ℝ)) :=
        moment_integrableOn_of_laplace_shift hg_m hg_nn hstep_pos hint_b
      have hint_halfC := laplace_step_left hg_m hg_nn (by linarith : 0 ≤ r / 2) hm_int hsum_half
      have hint_halfR : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - r / 2) * u)) (Ioi (0 : ℝ)) := by
        refine hint_halfC.re.congr_fun (fun u _ => ?_) measurableSet_Ioi
        change (((g u : ℂ) * Complex.exp (-((b - r / 2 : ℝ) : ℂ) * (u : ℂ))).re) = _
        have : Complex.exp (-((b - r / 2 : ℝ) : ℂ) * (u : ℂ)) = ((Real.exp (-(b - r / 2) * u) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      set b' : ℝ := max σ (b - r / 4)
      have hb'_le : b - r / 2 ≤ b' - r / 4 := by have := le_max_right σ (b - r / 4); linarith
      have hint_b' : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b' - r / 4) * u)) (Ioi (0 : ℝ)) :=
        hint_halfR.mono'
          (hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
              rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u hu) (Real.exp_nonneg _))]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.out])) (hg_nn u hu))
      have heq_b' : ∀ w ∈ ball (b' : ℂ) (r / 4), laplaceC g w = smoothQ W C a w := by
        let V : Set ℂ := ball (b' : ℂ) (r / 4)
        have hV_sub_U : V ⊆ U := fun w hw =>
          hr_sub b' ⟨le_max_left _ _, max_le (by linarith [hb.1]) (by linarith [hb.2])⟩
            (ball_subset_ball (by linarith : r / 4 ≤ r) hw)
        have hF_ana : AnalyticOnNhd ℂ (laplaceC g) V :=
          (show DifferentiableOn ℂ (laplaceC g) V from fun w hw =>
            (laplaceC_differentiableAt hg_m hg_nn hint_b' (by
              have hdist : |w.re - b'| ≤ ‖w - (b' : ℂ)‖ := by simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - (b' : ℂ))
              have hlt : ‖w - (b' : ℂ)‖ < r / 4 := by simpa [V, Metric.mem_ball, dist_eq_norm] using hw
              linarith [(abs_lt.mp (lt_of_le_of_lt hdist hlt)).1])).differentiableWithinAt).analyticOnNhd isOpen_ball
        have hQ_ana : AnalyticOnNhd ℂ (smoothQ W C a) V :=
          (show DifferentiableOn ℂ (smoothQ W C a) V from fun w hw =>
            (smoothQ_differentiableAt hcont (hV_sub_U hw).1 (hV_sub_U hw).2).differentiableWithinAt).analyticOnNhd isOpen_ball
        set m : ℝ := (b' + b) / 2
        have hb'_ge : b - r / 4 ≤ b' := le_max_right _ _
        have hb'_le_b : b' ≤ b := max_le hb.1 (by linarith)
        have hm_in_b' : (m : ℂ) ∈ V := by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          dsimp [m]; constructor <;> linarith
        have hm_in_b : (m : ℂ) ∈ ball (b : ℂ) (r / 4) := by
          rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          dsimp [m]; constructor <;> linarith
        have hfreq : ∃ᶠ w in nhdsWithin (m : ℂ) {(m : ℂ)}ᶜ, laplaceC g w = smoothQ W C a w :=
          ((Filter.eventually_of_mem (isOpen_ball.mem_nhds hm_in_b) heq_b).filter_mono nhdsWithin_le_nhds).frequently
        exact fun w hw => hF_ana.eqOn_of_preconnected_of_frequently_eq hQ_ana (convex_ball (b' : ℂ) (r / 4)).isPreconnected hm_in_b' hfreq hw
      exact ⟨hint_b', heq_b'⟩
    have hPσ : P σ := laplace_finite_continuation hstep_pos hσ_le hP0 hadv
    exact hPσ.1.mono'
      (hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u hu) (Real.exp_nonneg _))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.out])) (hg_nn u hu))
  have hint_all : ∀ σ : ℝ, a < σ → IntegrableOn (fun u : ℝ => g u * Real.exp (-σ * u)) (Ioi (0 : ℝ)) := by
    intro σ hσ
    by_cases hle1 : σ ≤ 1
    · exact hQ_eq_on_gt_a σ hσ hle1
    · push Not at hle1
      exact (hQ_eq_on_gt_a 1 (by linarith) le_rfl).mono'
        (hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
            rw [Real.norm_of_nonneg (mul_nonneg (hg_nn u hu) (Real.exp_nonneg _))]
            exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hu.out])) (hg_nn u hu))
  refine ⟨laplaceC g, ?_⟩
  intro s hs
  let H : Set ℂ := {w : ℂ | a < w.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conn : IsPreconnected H := Convex.isPreconnected fun x hx y hy t₁ t₂ ht₁ ht₂ ht12 => by
    change a < (t₁ • x + t₂ • y).re
    rw [show (t₁ • x + t₂ • y).re = t₁ * x.re + t₂ * y.re by simp]
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · have ht2 : t₂ = 1 := by linarith
      rw [ht2]; linarith [hy.out]
    · nlinarith [hx.out, hy.out]
  let lhs : ℂ → ℂ := fun w => zetaJ w * (laplaceC g w - (C : ℂ) / (w - (a : ℂ)))
  let rhs : ℂ → ℂ := fun w => (w - zetaJ w) * mellinWOf W w
  have hF_diff : DifferentiableOn ℂ (laplaceC g) H := fun w hw =>
    (laplaceC_differentiableAt hg_m hg_nn (hint_all ((a + w.re) / 2) (by linarith [hw.out]))
      (by linarith [hw.out])).differentiableWithinAt
  have hlhs_diff : DifferentiableOn ℂ lhs H := fun w hw => by
    have hne : w - (a : ℂ) ≠ 0 := fun h => by
      have : w = (a : ℂ) := sub_eq_zero.mp h; rw [this] at hw; exact lt_irrefl a hw
    exact ((zetaJ_differentiable w).mul
      ((hF_diff.differentiableAt (hH_open.mem_nhds hw)).sub
        ((differentiableAt_const (C : ℂ)).div
          (differentiableAt_id.sub (differentiableAt_const (a : ℂ))) hne))).differentiableWithinAt
  have hrhs_diff : DifferentiableOn ℂ rhs H := fun w _ =>
    ((differentiableAt_id.sub (zetaJ_differentiable w)).mul
      (mellinWOf_differentiable hcont w)).differentiableWithinAt
  have h1_mem : (1 : ℂ) ∈ H := by change a < (1 : ℂ).re; simp; linarith
  have hfreq : ∃ᶠ w in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, lhs w = rhs w := by
    have hev : lhs =ᶠ[nhds (1 : ℂ)] rhs := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num : 0 < (1 : ℂ).re)] with w hw
      dsimp only [lhs, rhs]
      rw [laplaceC_eq_smoothQ_of_re_pos hcont hsupp C a ha_lt hw]; unfold smoothQ
      have hJ : zetaJ w ≠ 0 := zetaJ_ne_zero_of_re_nonneg hw.le
      field_simp [hJ]; ring
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact (hlhs_diff.analyticOnNhd hH_open).eqOn_of_preconnected_of_frequently_eq
    (hrhs_diff.analyticOnNhd hH_open) hH_conn h1_mem hfreq hs

/-- **Complete Smooth-Window RH Consumer (NO assumed extended-strip `hprod`!):**
For ANY continuous window `W` supported in `(1, 2)` whose Mellin transform `mellinWOf W` does
not vanish on `-1/2 < Re z < 0`, the one-sided arithmetic producer bound implies `RiemannHypothesis`. -/
theorem riemannHypothesis_of_smooth_producer {W : ℝ → ℝ} (hcont : Continuous W)
    (hsupp : ∀ y : ℝ, (y ≤ 1 ∨ 2 ≤ y) → W y = 0)
    (hW_ne : ∀ z : ℂ, -1 / 2 < z.re → z.re < 0 → mellinWOf W z ≠ 0)
    (hprod : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → -C * X ^ (-1 / 2 + ε) ≤ prodTW W X) :
    RiemannHypothesis := by
  intro ρ hρ htriv hρ1
  have hmem := nontrivial_zero_mem_open_strip hρ htriv hρ1
  -- By functional equation symmetry, it suffices to rule out 1/2 < Re ρ < 1
  by_contra hne_half
  have hzero_right : ∃ s : ℂ, riemannZeta s = 0 ∧ 1 / 2 < s.re ∧ s.re < 1 := by
    rcases lt_or_gt_of_ne hne_half with hlt | hgt
    · refine ⟨1 - ρ, ?_, by simp; linarith, by simp; linarith [hmem.1]⟩
      have hfe := riemannZeta_one_sub (s := ρ) (fun n => by
        intro heq; subst heq; have := hmem.1; simp at this; linarith) hρ1
      rw [hfe, hρ, mul_zero]
    · exact ⟨ρ, hρ, hgt, hmem.2⟩
  obtain ⟨s, hs0, hs_lo, hs_hi⟩ := hzero_right
  set z : ℂ := s - 1
  have hz_lo : -1 / 2 < z.re := by simp [z]; linarith
  have hz_hi : z.re < 0 := by simp [z]; linarith
  set ε : ℝ := (z.re + 1 / 2) / 2
  have hε0 : 0 < ε := by dsimp [ε]; linarith
  have hε1 : ε < 1 / 2 := by dsimp [ε]; linarith
  obtain ⟨C, hC⟩ := hprod ε hε0 hε1
  obtain ⟨F, hF⟩ := product_identity_of_smooth_producer hcont hsupp (a := -1 / 2 + ε) (C := C)
    (by linarith) (by linarith) hC
  have heq := hF z (by dsimp [ε]; linarith)
  have hJz : zetaJ z = 0 := by
    have hz_ne : z ≠ 0 := fun h => by rw [h] at hz_hi; simp at hz_hi
    rw [zetaJ_of_ne_zero hz_ne, show 1 + z = s by simp [z], hs0, mul_zero]
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz_hi; simp at hz_hi
  rw [hJz, zero_mul, sub_zero] at heq
  exact (mul_ne_zero hz_ne (hW_ne z hz_lo hz_hi)) heq.symm

/-- **Concrete Cubic B-Spline RH Closure (ZERO `hIBP`, ZERO assumed `hprod`, ZERO assumed `hW_ne`!):**
The ONLY remaining hypothesis is the open one-sided arithmetic producer bound
`∀ ε ∈ (0, 1/2), ∃ C, ∀ X ≥ 1, -C * X^(-1/2 + ε) ≤ BwC X / X`. -/
theorem riemannHypothesis_of_bspline_producer
    (hprod : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → -C * X ^ (-1 / 2 + ε) ≤ BwC X / X) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_smooth_producer Wsm_continuous (fun y hy => Wsm_eq_zero_outside_1_2 hy) ?_ ?_
  · intro z _ hz_neg
    unfold mellinWOf; rw [mellin_Wsm_eq_mellinFactorM4]
    exact mellinFactorM_ne_zero (by omega) hz_neg.ne
  · intro ε hε0 hε1
    obtain ⟨C, hC⟩ := hprod ε hε0 hε1
    exact ⟨C, fun X hX => by rw [← BwC_div_X_eq_prodTW hX]; exact hC X hX⟩

end GreenV8.SmoothLandau
