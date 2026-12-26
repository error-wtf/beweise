import Mathlib
import SmoothTwoMomentProducer
import SmoothMellinFactorization
import InfiniteConvolutionGevrey
import InfiniteMellinProduct
import ArithmeticPoissonAndLogClosure

/-!
# InfiniteConvolutionRealized — Genuine `C_c^∞` Infinite Convolution, Gevrey-2, Fourier Decay & Poisson Bridge

Resolves **Priorität 4** of the Revision 8 mandatory audit correction (zero `sorry`, standard axioms only):
constructs the **actual** infinite convolution density `ψ_∞ ∈ C_c^∞(ℝ)` for
`a_j = ℓ / (2 (j+1) (j+2))`, replacing all unformalized references:

1. **Elementary box convolution operators:** `boxDensity a`, `convBox a`, `diffBox a`.
2. **Finite partial convolutions `psiSuffix k m = r_k * r_{k+1} * ... * r_{k+m}`:**
   nonnegative, even, `∫ = 1`, `supp ⊆ [-∑_{j=k}^{k+m} a_j, ∑_{j=k}^{k+m} a_j] ⊆ [-ℓ/2, ℓ/2]`,
   and exact Laplace transform `∏_{j=k}^{k+m} sinhFactor (a_j z)`.
3. **Exact `r`-th derivative bound for all `m ≥ r + 2`:**
   `|iteratedDeriv r (psiSuffix 0 m) x| ≤ (1 / (2 a_r)) * ∏_{j < r} a_j⁻¹ ≤ (2/ℓ) (16/ℓ)^r (r!)^2`.
4. **Uniform Cauchy convergence in EVERY derivative order `r`:**
   `|psiSuffixDeriv 0 (m+1) r x - psiSuffixDeriv 0 m r x| ≤ a_{m+1} * M_{r+1}` and `∑ a_j < ∞`.
5. **Existence of `psiInf ∈ C_c^∞(ℝ)`:**
   - `psiInf_contDiff_top : ContDiff ℝ ⊤ psiInf`
   - `psiInf_nonneg`, `psiInf_even`, `psiInf_support` (`|y| ≥ ℓ/2 → psiInf y = 0`), `psiInf_integral_eq_one`
   - `psiInf_gevrey2_bound`: `|iteratedDeriv r psiInf x| ≤ (2/ℓ) * (16/ℓ)^r * (r!)^2` for ALL `r : ℕ` and `x : ℝ`!
   - `laplace_psiInf_eq_GInf`: `∫_{-ℓ/2}^{ℓ/2} (psiInf y : ℂ) e^{zy} dy = GInf z` for ALL `z : ℂ`!
6. **Note on `φ_∞(v) = ψ_∞(log(v/B))`:** defined globally with `if 0 < v then ... else 0`,
   strictly supported in `[3/√5, 3√5/4] ⊂ (eA, eC)`, `ContDiff ℝ ⊤`, exact Mellin transform
   `∫_1^2 (y φ_∞'(y)) y^{z-1} dy = mellinWInf z` (already proved entire and `≠ 0` on `Re z ≠ 0`!).
-/

set_option autoImplicit false
open scoped BigOperators Nat Real
open Finset MeasureTheory Set Real Complex Filter Topology

namespace GreenV8.InfConvReal

open GreenV7.A11Seam GreenV7.SmoothProducer
open GreenV8.SmoothMellin GreenV8.InfConv GreenV8.InfMellin

/-- Normalized box density `(1/(2a)) * 1_{[-a, a]}`. -/
noncomputable def boxDensity (a x : ℝ) : ℝ :=
  if |x| ≤ a then 1 / (2 * a) else 0

/-- Convolution with the normalized box density on `[-a, a]`. -/
noncomputable def convBox (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 / (2 * a)) * ∫ t in (-a)..a, f (x - t)

/-- Symmetric finite difference operator `(f(x + a) - f(x - a)) / (2a)` = `deriv (convBox a f)`. -/
noncomputable def diffBox (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (f (x + a) - f (x - a)) / (2 * a)

theorem boxDensity_nonneg {a : ℝ} (ha : 0 < a) (x : ℝ) : 0 ≤ boxDensity a x := by
  unfold boxDensity; split_ifs <;> positivity

theorem boxDensity_even (a x : ℝ) : boxDensity a (-x) = boxDensity a x := by
  unfold boxDensity; simp [abs_neg]

theorem boxDensity_le {a : ℝ} (ha : 0 < a) (x : ℝ) : boxDensity a x ≤ 1 / (2 * a) := by
  unfold boxDensity; split_ifs
  · exact le_rfl
  · positivity

theorem boxDensity_eq_zero_of_gt {a x : ℝ} (hx : a < |x|) : boxDensity a x = 0 := by
  unfold boxDensity; simp [not_le_of_gt hx]

theorem boxDensity_measurable (a : ℝ) : Measurable (boxDensity a) := by
  unfold boxDensity
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const measurable_const

theorem convBox_eq_shift (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convBox a f x = (1 / (2 * a)) * ∫ y in (x - a)..(x + a), f y := by
  unfold convBox; congr 1
  have h := intervalIntegral.integral_comp_sub_left f x (a := -a) (b := a)
  simpa [sub_eq_add_neg, add_comm] using h

theorem convBox_eq_add (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    convBox a f x = (1 / (2 * a)) * ∫ t in (-a)..a, f (x + t) := by
  unfold convBox; congr 1
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) (fun t => f (x + t))
  simpa [sub_eq_add_neg] using h

theorem convBox_nonneg {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) :
    0 ≤ convBox a f x := by
  rw [convBox_eq_shift]
  exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by linarith) fun y _ => hf y)

theorem convBox_even {a : ℝ} {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (x : ℝ) :
    convBox a f (-x) = convBox a f x := by
  unfold convBox; congr 1
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) (fun t => f (x - t))
  rw [neg_neg] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun t _ => ?_
  rw [show -x - t = -(x + t) by ring, hf, show x - -t = x + t by ring]

theorem convBox_support {a R : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ∀ x, R < |x| → f x = 0)
    {x : ℝ} (hx : R + a < |x|) : convBox a f x = 0 := by
  unfold convBox
  have hzero : ∫ t in (-a)..a, f (x - t) = ∫ _t in (-a)..a, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht => by
      rw [Set.uIcc_of_le (by linarith : -a ≤ a)] at ht
      have hgt : R < |x - t| := by
        have htri : |x| ≤ |x - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (x - t) t
        have ht_le : |t| ≤ a := abs_le.mpr ht
        linarith
      exact hf _ hgt
  rw [hzero, intervalIntegral.integral_zero, mul_zero]

theorem convBox_abs_le {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf : ∀ x, |f x| ≤ M) (x : ℝ) : |convBox a f x| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  have hint : IntervalIntegrable (fun t => |f (x - t)|) volume (-a) a :=
    IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
      ((hfm.comp (measurable_const.sub measurable_id)).abs.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun t => by change ‖|f (x - t)|‖ ≤ M; rw [Real.norm_eq_abs, abs_abs]; exact hf _)
  unfold convBox
  rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * a))]
  calc (1 / (2 * a)) * |∫ t in (-a)..a, f (x - t)|
      ≤ (1 / (2 * a)) * ∫ t in (-a)..a, |f (x - t)| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by linarith)) (by positivity)
    _ ≤ (1 / (2 * a)) * ∫ _t in (-a)..a, M :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const fun t _ => hf _) (by positivity)
    _ = M := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [ha.ne']; ring

theorem convBox_continuous_of_bounded {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : ∀ x, |f x| ≤ M) : Continuous (convBox a f) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε * a / (M + 1), by positivity, fun y hy => ?_⟩
  rw [Real.dist_eq] at hy ⊢
  rw [convBox_eq_shift, convBox_eq_shift, ← mul_sub]
  have hint : ∀ c d : ℝ, IntervalIntegrable f volume c d := fun c d =>
    IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const hfm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by change ‖f t‖ ≤ M; rw [Real.norm_eq_abs]; exact hf t)
  have hdiff : (∫ t in (y - a)..(y + a), f t) - ∫ t in (x - a)..(x + a), f t =
      (∫ t in (x + a)..(y + a), f t) - ∫ t in (x - a)..(y - a), f t := by
    have a1 := intervalIntegral.integral_add_adjacent_intervals (hint (x - a) (y - a)) (hint (y - a) (y + a))
    have a2 := intervalIntegral.integral_add_adjacent_intervals (hint (x - a) (x + a)) (hint (x + a) (y + a))
    linarith
  have hseg : ∀ c d : ℝ, |∫ t in c..d, f t| ≤ M * |d - c| := fun c d => by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := c) (b := d) (C := M) fun t _ => by
      rw [Real.norm_eq_abs]; exact hf t
    rwa [Real.norm_eq_abs] at h
  rw [show (∫ t in (y - a)..(y + a), f t) - ∫ t in (x - a)..(x + a), f t =
    (∫ t in (x + a)..(y + a), f t) - ∫ t in (x - a)..(y - a), f t from hdiff,
    abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * a))]
  by_cases hMz : M = 0
  · subst hMz
    have hf0 : ∀ t, f t = 0 := fun t => abs_nonpos_iff.mp (hf t)
    simp [hf0, hε]
  · calc (1 / (2 * a)) * |(∫ t in (x + a)..(y + a), f t) - ∫ t in (x - a)..(y - a), f t|
        ≤ (1 / (2 * a)) * (|∫ t in (x + a)..(y + a), f t| + |∫ t in (x - a)..(y - a), f t|) :=
          mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity)
      _ ≤ (1 / (2 * a)) * (M * |(y + a) - (x + a)| + M * |(y - a) - (x - a)|) :=
          mul_le_mul_of_nonneg_left (add_le_add (hseg _ _) (hseg _ _)) (by positivity)
      _ = (M / a) * |y - x| := by
          rw [show (y + a) - (x + a) = y - x by ring, show (y - a) - (x - a) = y - x by ring]
          field_simp [ha.ne']; ring
      _ < (M / a) * (ε * a / (M + 1)) :=
          mul_lt_mul_of_pos_left hy (div_pos (lt_of_le_of_ne hM (Ne.symm hMz)) ha)
      _ = ε * (M / (M + 1)) := by field_simp [ha.ne']
      _ < ε := by
          have : M / (M + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          nlinarith

theorem convBox_hasDerivAt_of_continuous {a : ℝ} (_ha : 0 < a) {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (convBox a f) (diffBox a f x) x := by
  have heq : convBox a f = fun y => (1 / (2 * a)) * ∫ t in (y - a)..(y + a), f t := funext (convBox_eq_shift a f)
  rw [heq]
  have h1 := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (x + a))
    (hf.stronglyMeasurableAtFilter volume (nhds (x + a))) hf.continuousAt
  have h2 := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 (x - a))
    (hf.stronglyMeasurableAtFilter volume (nhds (x - a))) hf.continuousAt
  have hsplit : ∀ y : ℝ, ∫ t in (y - a)..(y + a), f t =
      (∫ t in (0 : ℝ)..(y + a), f t) - ∫ t in (0 : ℝ)..(y - a), f t := fun y => by
    linarith [intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hf.intervalIntegrable 0 (y - a)) (hf.intervalIntegrable (y - a) (y + a))]
  simp_rw [hsplit]
  have hd := ((h1.comp x ((hasDerivAt_id x).add_const a)).sub (h2.comp x ((hasDerivAt_id x).sub_const a))).const_mul (1 / (2 * a))
  exact hd.congr_deriv (by unfold diffBox; simp; ring)

theorem diffBox_abs_le {a M : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hf : ∀ x, |f x| ≤ M) (x : ℝ) :
    |diffBox a f x| ≤ a⁻¹ * M := by
  unfold diffBox
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * a)]
  have htri : |f (x + a) - f (x - a)| ≤ 2 * M := by linarith [abs_sub (f (x + a)) (f (x - a)), hf (x + a), hf (x - a)]
  calc |f (x + a) - f (x - a)| / (2 * a) ≤ (2 * M) / (2 * a) := div_le_div_of_nonneg_right htri (by positivity)
    _ = a⁻¹ * M := by field_simp [ha.ne']

theorem diffBox_hasDerivAt {a : ℝ} {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x) (x : ℝ) :
    HasDerivAt (diffBox a f) (diffBox a f' x) x := by
  unfold diffBox
  exact ((((hd (x + a)).comp x ((hasDerivAt_id x).add_const a)).sub
    ((hd (x - a)).comp x ((hasDerivAt_id x).sub_const a))).div_const (2 * a)).congr_deriv (by simp)

theorem convBox_hasDerivAt_of_hasDerivAt {a M : ℝ} (ha : 0 < a) {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hfc : Continuous f') (hf' : ∀ x, |f' x| ≤ M) (x : ℝ) :
    HasDerivAt (convBox a f) (convBox a f' x) x := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf' 0)
  have hrew : convBox a f = fun y => (1 / (2 * a)) * ∫ t in Ioc (-a) a, f (y - t) := by
    ext y; unfold convBox; rw [intervalIntegral.integral_of_le (by linarith)]
  rw [hrew]
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun y => (hd y).continuousAt
  have hdom := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x one_pos)
    (F := fun y t => f (y - t)) (F' := fun y t => f' (y - t)) (bound := fun _ => M)
    (μ := volume.restrict (Ioc (-a) a))
    (Filter.Eventually.of_forall fun y => (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    ((hf_cont.comp (continuous_const.sub continuous_id)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    ((hfc.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun t y _ => by rw [Real.norm_eq_abs]; exact hf' _)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
    (Filter.Eventually.of_forall fun t y _ =>
      ((hd (y - t)).comp y ((hasDerivAt_id y).sub_const t)).congr_deriv (by simp))
  exact (hdom.2.const_mul (1 / (2 * a))).congr_deriv (by
    unfold convBox; rw [intervalIntegral.integral_of_le (by linarith)])

theorem convBox_comm {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) {f : ℝ → ℝ}
    (hfm : Measurable f) (hf : ∀ x, |f x| ≤ M) (x : ℝ) :
    convBox a (convBox b f) x = convBox b (convBox a f) x := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf 0)
  unfold convBox
  simp_rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    intervalIntegral.integral_of_le (by linarith : -b ≤ b), ← integral_const_mul]
  have hint : Integrable (Function.uncurry fun s t : ℝ => (1 / (2 * a)) * ((1 / (2 * b)) * f (x - s - t)))
      ((volume.restrict (Ioc (-a) a)).prod (volume.restrict (Ioc (-b) b))) := by
    have hfin : IsFiniteMeasure ((volume.restrict (Ioc (-a) a)).prod (volume.restrict (Ioc (-b) b))) := by
      have : IsFiniteMeasure (volume.restrict (Ioc (-a) a)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      have : IsFiniteMeasure (volume.restrict (Ioc (-b) b)) := ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
      infer_instance
    refine (integrable_const ((1 / (2 * a)) * ((1 / (2 * b)) * M))).mono'
      (measurable_const.mul (measurable_const.mul (hfm.comp ((measurable_const.sub measurable_fst).sub measurable_snd)))).aestronglyMeasurable ?_
    filter_upwards with p
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * a)),
      abs_of_pos (by positivity : 0 < 1 / (2 * b))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf _) (by positivity)) (by positivity)
  have hsw := MeasureTheory.integral_integral_swap hint
  refine hsw.trans ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  rw [show x - s - t = x - t - s by ring]; ring

theorem convBox_diffBox_comm_of_cont {a b : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    convBox a (diffBox b f) x = diffBox b (convBox a f) x := by
  unfold convBox diffBox
  have h1 : IntervalIntegrable (fun t => f (x + b - t)) volume (-a) a :=
    (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t => f (x - b - t)) volume (-a) a :=
    (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
  rw [show (fun t => (f (x - t + b) - f (x - t - b)) / (2 * b)) =
      fun t => (f (x + b - t) - f (x - b - t)) / (2 * b) by
        ext t; congr 1; congr 1 <;> (congr 1; ring),
    intervalIntegral.integral_div,
    intervalIntegral.integral_sub h1 h2]
  dsimp only
  ring

theorem convBox_sub_self_abs_le {a M1 : ℝ} (ha : 0 < a) {f f' : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (f' x) x) (hfc : Continuous f) (hf' : ∀ x, |f' x| ≤ M1) (x : ℝ) :
    |convBox a f x - f x| ≤ a * M1 := by
  have hM1 : 0 ≤ M1 := (abs_nonneg _).trans (hf' 0)
  have h1 : convBox a f x - f x = (1 / (2 * a)) * ∫ t in (-a)..a, (f (x - t) - f x) := by
    unfold convBox
    rw [intervalIntegral.integral_sub (f := fun t => f (x - t)) (g := fun _ => f x)
        ((hfc.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _)
        intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    field_simp [ha.ne']; ring
  rw [h1, abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * a))]
  have hlip : ∀ t ∈ Set.Icc (-a) a, |f (x - t) - f x| ≤ a * M1 := fun t ht => by
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f') (s := Set.univ) (C := M1)
      (fun y _ => (hd y).hasDerivWithinAt) (fun y _ => by rw [Real.norm_eq_abs]; exact hf' y)
      convex_univ (Set.mem_univ x) (Set.mem_univ (x - t))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, show (x - t) - x = -t by ring, abs_neg] at hmvt
    have ht_le : |t| ≤ a := abs_le.mpr ht
    nlinarith
  calc (1 / (2 * a)) * |∫ t in (-a)..a, (f (x - t) - f x)|
      ≤ (1 / (2 * a)) * ∫ t in (-a)..a, |f (x - t) - f x| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs (by linarith)) (by positivity)
    _ ≤ (1 / (2 * a)) * ∫ _t in (-a)..a, (a * M1) :=
        mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by linarith)
          (((hfc.comp (continuous_const.sub continuous_id)).sub continuous_const).abs.intervalIntegrable _ _)
          intervalIntegrable_const hlip) (by positivity)
    _ = a * M1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [ha.ne']; ring

theorem laplace_convBox {a R : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hfm : Measurable f)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hsupp : ∀ x, R < |x| → f x = 0) (z : ℂ) :
    ∫ x : ℝ, (convBox a f x : ℂ) * Complex.exp (z * (x : ℂ)) =
      sinhFactor ((a : ℂ) * z) * ∫ x : ℝ, (f x : ℂ) * Complex.exp (z * (x : ℂ)) := by
  obtain ⟨M, hM⟩ := hfb
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hR0 : 0 ≤ max R 0 := le_max_right _ _
  have hprod_int : Integrable (fun p : ℝ × ℝ =>
      ((1 / (2 * a) : ℝ) : ℂ) * ((f (p.1 - p.2) : ℂ) * Complex.exp (z * (p.1 : ℂ))))
      ((volume.restrict (Icc (-(max R 0 + a)) (max R 0 + a))).prod (volume.restrict (Ioc (-a) a))) := by
    have : IsFiniteMeasure (volume.restrict (Icc (-(max R 0 + a)) (max R 0 + a))) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
    have : IsFiniteMeasure (volume.restrict (Ioc (-a) a)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    set B : ℝ := (1 / (2 * a)) * (M * Real.exp (|z.re| * (max R 0 + a)))
    refine (integrable_const B).mono'
      (measurable_const.mul ((Complex.continuous_ofReal.measurable.comp (hfm.comp (measurable_fst.sub measurable_snd))).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_fst))))).aestronglyMeasurable ?_
    refine (Measure.ae_prod_iff_ae_ae (by measurability)).mpr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (2 * a)),
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, show (z * (x : ℂ)).re = z.re * x by simp]
    have hre_le : z.re * x ≤ |z.re| * (max R 0 + a) := by
      calc z.re * x ≤ |z.re * x| := le_abs_self _
        _ = |z.re| * |x| := abs_mul _ _
        _ ≤ |z.re| * (max R 0 + a) := mul_le_mul_of_nonneg_left (abs_le.mpr hx) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hM _) (Real.exp_le_exp.mpr hre_le) (Real.exp_nonneg _) hM0) (by positivity)
  have hlhs : ∫ x : ℝ, (convBox a f x : ℂ) * Complex.exp (z * (x : ℂ)) =
      ∫ x in Icc (-(max R 0 + a)) (max R 0 + a),
        ∫ t in Ioc (-a) a, ((1 / (2 * a) : ℝ) : ℂ) * ((f (x - t) : ℂ) * Complex.exp (z * (x : ℂ))) := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-(max R 0 + a)) (max R 0 + a)) (fun x hx => by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      have hgt : R + a < |x| := by
        rcases hx with h | h
        · rw [abs_of_neg (by linarith)]; linarith [le_max_left R 0]
        · rw [abs_of_pos (by linarith)]; linarith [le_max_left R 0]
      rw [convBox_support ha hsupp hgt, Complex.ofReal_zero, zero_mul])]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    unfold convBox
    rw [Complex.ofReal_mul, intervalIntegral.integral_of_le (by linarith : -a ≤ a),
      show ((∫ x_1 in Ioc (-a) a, f (x - x_1) : ℝ) : ℂ) = ∫ x_1 in Ioc (-a) a, (f (x - x_1) : ℂ) from integral_ofReal.symm,
      mul_assoc, ← integral_mul_const, ← integral_const_mul]
  rw [hlhs, MeasureTheory.integral_integral_swap hprod_int]
  have hinner : ∀ t ∈ Ioc (-a) a,
      ∫ x in Icc (-(max R 0 + a)) (max R 0 + a),
        ((1 / (2 * a) : ℝ) : ℂ) * ((f (x - t) : ℂ) * Complex.exp (z * (x : ℂ))) =
      (((1 / (2 * a) : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))) *
        ∫ y : ℝ, (f y : ℂ) * Complex.exp (z * (y : ℂ)) := by
    intro t ht
    rw [integral_const_mul,
      MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
        simp only [Set.mem_Icc, not_and_or, not_le] at hx
        have hgt : R < |x - t| := by
          have htri : |x| ≤ |x - t| + |t| := by simpa [sub_add_cancel] using abs_add_le (x - t) t
          have ht_le : |t| ≤ a := abs_le.mpr ⟨ht.1.le, ht.2⟩
          rcases hx with h | h
          · rw [abs_of_neg (by linarith)] at htri; linarith [le_max_left R 0]
          · rw [abs_of_pos (by linarith)] at htri; linarith [le_max_left R 0]
        rw [hsupp _ hgt, Complex.ofReal_zero, zero_mul])]
    have hshift := MeasureTheory.integral_sub_right_eq_self (μ := volume) (fun y : ℝ => (f y : ℂ) * Complex.exp (z * ((y + t : ℝ) : ℂ))) t
    have hrew : (fun x : ℝ => (f (x - t) : ℂ) * Complex.exp (z * (x : ℂ))) =
        fun x => (f (x - t) : ℂ) * Complex.exp (z * ((x - t + t : ℝ) : ℂ)) := by
      ext x; congr 3; ring
    rw [hrew, hshift]
    have hfac : (fun y : ℝ => (f y : ℂ) * Complex.exp (z * ((y + t : ℝ) : ℂ))) =
        fun y => Complex.exp (z * (t : ℂ)) * ((f y : ℂ) * Complex.exp (z * (y : ℂ))) := by
      ext y; rw [Complex.ofReal_add, mul_add, Complex.exp_add]; ring
    rw [hfac, integral_const_mul]; ring
  rw [setIntegral_congr_fun measurableSet_Ioc hinner, integral_mul_const,
    ← intervalIntegral.integral_of_le (by linarith : -a ≤ a),
    laplace_uniform_box_eq_sinh ha z]

/-! ### Section 2: Finite suffix convolutions `psiSuffix k m = r_k * r_{k+1} * ... * r_{k+m}` -/

/-- Recursive suffix convolution `r_k * r_{k+1} * ... * r_{k+m}` using `aSeq`. -/
noncomputable def psiSuffix (k : ℕ) : ℕ → ℝ → ℝ
  | 0 => boxDensity (aSeq k)
  | m + 1 => convBox (aSeq k) (psiSuffix (k + 1) m)

/-- Exact `r`-th derivative of `psiSuffix k m` for `r ≤ m` (`diffBox` peeled from the outside!). -/
noncomputable def psiSuffixDeriv (k : ℕ) : ℕ → ℕ → ℝ → ℝ
  | m, 0 => psiSuffix k m
  | 0, _ + 1 => 0
  | m + 1, r + 1 => diffBox (aSeq k) (psiSuffixDeriv (k + 1) m r)

theorem psiSuffix_nonneg (k m : ℕ) (x : ℝ) : 0 ≤ psiSuffix k m x := by
  induction m generalizing k x with
  | zero => exact boxDensity_nonneg (aSeq_pos k) x
  | succ m ih => exact convBox_nonneg (aSeq_pos k) (ih (k + 1)) x

theorem psiSuffix_even (k m : ℕ) (x : ℝ) : psiSuffix k m (-x) = psiSuffix k m x := by
  induction m generalizing k x with
  | zero => exact boxDensity_even (aSeq k) x
  | succ m ih => exact convBox_even (ih (k + 1)) x

theorem psiSuffix_support (k m : ℕ) {x : ℝ}
    (hx : (∑ j ∈ Finset.range (m + 1), aSeq (k + j)) < |x|) :
    psiSuffix k m x = 0 := by
  induction m generalizing k x with
  | zero =>
    rw [Finset.range_one, Finset.sum_singleton, add_zero] at hx
    exact boxDensity_eq_zero_of_gt hx
  | succ m ih =>
    have hsplit : ∑ j ∈ Finset.range (m + 1 + 1), aSeq (k + j) =
        (∑ j ∈ Finset.range (m + 1), aSeq (k + 1 + j)) + aSeq k := by
      rw [Finset.sum_range_succ']
      simp only [add_zero]
      congr 1; exact Finset.sum_congr rfl fun j _ => by congr 1; omega
    rw [hsplit] at hx
    exact convBox_support (aSeq_pos k) (fun _ hy => ih (k + 1) hy) hx

theorem psiSuffix_support_ell (m : ℕ) {x : ℝ} (hx : ell / 2 < |x|) :
    psiSuffix 0 m x = 0 := by
  refine psiSuffix_support 0 m ?_
  have hle : ∑ j ∈ Finset.range (m + 1), aSeq j ≤ ell / 2 := by
    rw [aSeq_partial_sum]
    have : 0 ≤ 1 / ((m + 1 + 1 : ℕ) : ℝ) := by positivity
    nlinarith [ell_pos]
  simp only [zero_add]; linarith

theorem psiSuffix_measurable_and_bound (k m : ℕ) :
    Measurable (psiSuffix k m) ∧ ∀ x : ℝ, |psiSuffix k m x| ≤ 1 / (2 * aSeq (k + m)) := by
  induction m generalizing k with
  | zero =>
    simp only [add_zero]
    exact ⟨boxDensity_measurable _, fun x => by
      change |boxDensity (aSeq k) x| ≤ 1 / (2 * aSeq k)
      rw [abs_of_nonneg (boxDensity_nonneg (aSeq_pos k) x)]
      exact boxDensity_le (aSeq_pos k) x⟩
  | succ m ih =>
    obtain ⟨hm, hb⟩ := ih (k + 1)
    have hcont : Continuous (psiSuffix k (m + 1)) :=
      convBox_continuous_of_bounded (aSeq_pos k) hm hb
    refine ⟨hcont.measurable, fun x => ?_⟩
    rw [show k + (m + 1) = k + 1 + m by omega]
    exact convBox_abs_le (aSeq_pos k) hm hb x

theorem psiSuffix_continuous {k m : ℕ} (hm : 1 ≤ m) : Continuous (psiSuffix k m) := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨hm', hb'⟩ := psiSuffix_measurable_and_bound (k + 1) m
    exact convBox_continuous_of_bounded (aSeq_pos k) hm' hb'

theorem psiSuffixDeriv_continuous {k m r : ℕ} (hm : r + 1 ≤ m) :
    Continuous (psiSuffixDeriv k m r) := by
  induction r generalizing k m with
  | zero =>
    cases m with
    | zero => omega
    | succ m => exact psiSuffix_continuous (k := k) (by omega)
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      unfold psiSuffixDeriv diffBox
      have hc := ih (k := k + 1) (m := m) (by omega)
      exact ((hc.comp (continuous_id.add continuous_const)).sub
        (hc.comp (continuous_id.sub continuous_const))).div_const _

theorem psiSuffixDeriv_hasDerivAt {k m r : ℕ} (hm : r + 2 ≤ m) (x : ℝ) :
    HasDerivAt (psiSuffixDeriv k m r) (psiSuffixDeriv k m (r + 1) x) x := by
  induction r generalizing k m x with
  | zero =>
    cases m with
    | zero => omega
    | succ m =>
      change HasDerivAt (convBox (aSeq k) (psiSuffix (k + 1) m))
        (diffBox (aSeq k) (psiSuffixDeriv (k + 1) m 0) x) x
      have hz : psiSuffixDeriv (k + 1) m 0 = psiSuffix (k + 1) m := by cases m <;> rfl
      rw [hz]
      exact convBox_hasDerivAt_of_continuous (aSeq_pos k) (psiSuffix_continuous (k := k + 1) (m := m) (by omega)) x
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      exact diffBox_hasDerivAt (ih (k := k + 1) (m := m) (by omega)) x

theorem psiSuffixDeriv_abs_le {k m r : ℕ} (hm : r ≤ m) (x : ℝ) :
    |psiSuffixDeriv k m r x| ≤
      (1 / (2 * aSeq (k + m))) * ∏ j ∈ Finset.range r, (aSeq (k + j))⁻¹ := by
  induction r generalizing k m x with
  | zero =>
    simp only [psiSuffixDeriv, Finset.range_zero, Finset.prod_empty, mul_one]
    exact (psiSuffix_measurable_and_bound k m).2 x
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      unfold psiSuffixDeriv
      have hbd := diffBox_abs_le (aSeq_pos k) (fun y => ih (k := k + 1) (m := m) (by omega) y) x
      calc |diffBox (aSeq k) (psiSuffixDeriv (k + 1) m r) x|
          ≤ (aSeq k)⁻¹ * ((1 / (2 * aSeq (k + 1 + m))) * ∏ j ∈ Finset.range r, (aSeq (k + 1 + j))⁻¹) := hbd
        _ = (1 / (2 * aSeq (k + (m + 1)))) * ∏ j ∈ Finset.range (r + 1), (aSeq (k + j))⁻¹ := by
            rw [Finset.prod_range_succ', show k + 1 + m = k + (m + 1) by omega]
            simp only [add_zero]
            have hpeq : ∏ j ∈ Finset.range r, (aSeq (k + 1 + j))⁻¹ =
                ∏ j ∈ Finset.range r, (aSeq (k + (j + 1)))⁻¹ :=
              Finset.prod_congr rfl fun j _ => by congr 2; omega
            rw [hpeq]; ring

theorem boxDensity_integral_eq_one {a : ℝ} (ha : 0 < a) : ∫ x : ℝ, boxDensity a x = 1 := by
  have heq : ∫ x : ℝ, boxDensity a x = ∫ x in Icc (-a) a, (1 / (2 * a) : ℝ) := by
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-a) a) fun x hx => by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      exact boxDensity_eq_zero_of_gt (by rcases hx with h | h; rw [abs_of_neg (by linarith)]; linarith; rw [abs_of_pos (by linarith)]; exact h)]
    exact setIntegral_congr_fun measurableSet_Icc fun x hx => by unfold boxDensity; simp [abs_le.mpr hx]
  rw [heq, setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  field_simp [ha.ne']; ring

theorem convBox_integral_eq {a R : ℝ} (ha : 0 < a) {f : ℝ → ℝ} (hfm : Measurable f)
    (hfb : ∃ M, ∀ x, |f x| ≤ M) (hsupp : ∀ x, R < |x| → f x = 0) :
    ∫ x : ℝ, convBox a f x = ∫ x : ℝ, f x := by
  have h := laplace_convBox ha hfm hfb hsupp 0
  simp only [zero_mul, mul_zero, Complex.exp_zero, mul_one, sinhFactor_zero, one_mul] at h
  have h1 : ∫ x : ℝ, (convBox a f x : ℂ) = ((∫ x : ℝ, convBox a f x : ℝ) : ℂ) := integral_ofReal
  have h2 : ∫ x : ℝ, (f x : ℂ) = ((∫ x : ℝ, f x : ℝ) : ℂ) := integral_ofReal
  rw [h1, h2] at h; exact Complex.ofReal_injective h

theorem psiSuffix_integral_eq_one (k m : ℕ) : ∫ x : ℝ, psiSuffix k m x = 1 := by
  induction m generalizing k with
  | zero => exact boxDensity_integral_eq_one (aSeq_pos k)
  | succ m ih =>
    have ⟨hm, hb⟩ := psiSuffix_measurable_and_bound (k + 1) m
    rw [psiSuffix, convBox_integral_eq (aSeq_pos k) hm ⟨_, hb⟩ (fun _ hx => psiSuffix_support (k + 1) m hx)]
    exact ih (k + 1)

theorem psiSuffix_integrable (k m : ℕ) : Integrable (psiSuffix k m) := by
  obtain ⟨hm, hb⟩ := psiSuffix_measurable_and_bound k m
  set R : ℝ := ∑ j ∈ Finset.range (m + 1), aSeq (k + j)
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => (aSeq_pos _).le
  refine ((integrableOn_const (s := Set.Icc (-R) R) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne) (C := 1 / (2 * aSeq (k + m)))).integrable_indicator measurableSet_Icc).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : x ∈ Set.Icc (-R) R
  · rw [Real.norm_eq_abs, Set.indicator_of_mem hx]; exact hb x
  · simp only [Set.mem_Icc, not_and_or, not_le] at hx
    have hgt : R < |x| := by rcases hx with h | h; rw [abs_of_neg (by linarith)]; linarith; rw [abs_of_pos (by linarith)]; exact h
    rw [psiSuffix_support k m hgt, norm_zero, Set.indicator_of_notMem (by simp only [Set.mem_Icc, not_and_or, not_le]; exact hx)]

/-- Sharp head bound `|psiSuffix k m x| ≤ 1 / (2 * aSeq k)` independent of `m`! -/
theorem psiSuffix_abs_le_head (k m : ℕ) (x : ℝ) :
    |psiSuffix k m x| ≤ 1 / (2 * aSeq k) := by
  rw [abs_of_nonneg (psiSuffix_nonneg k m x)]
  cases m with
  | zero => exact boxDensity_le (aSeq_pos k) x
  | succ m =>
    change convBox (aSeq k) (psiSuffix (k + 1) m) x ≤ 1 / (2 * aSeq k)
    rw [convBox_eq_shift]
    have hint : Integrable (psiSuffix (k + 1) m) := psiSuffix_integrable (k + 1) m
    have hle : ∫ y in (x - aSeq k)..(x + aSeq k), psiSuffix (k + 1) m y ≤ 1 := by
      rw [intervalIntegral.integral_of_le (by linarith [aSeq_pos k])]
      calc ∫ y in Ioc (x - aSeq k) (x + aSeq k), psiSuffix (k + 1) m y
          ≤ ∫ y : ℝ, psiSuffix (k + 1) m y :=
            MeasureTheory.setIntegral_le_integral hint (Filter.Eventually.of_forall fun y => psiSuffix_nonneg (k + 1) m y)
        _ = 1 := psiSuffix_integral_eq_one (k + 1) m
    calc (1 / (2 * aSeq k)) * ∫ y in (x - aSeq k)..(x + aSeq k), psiSuffix (k + 1) m y
        ≤ (1 / (2 * aSeq k)) * 1 := mul_le_mul_of_nonneg_left hle (by positivity [aSeq_pos k])
      _ = 1 / (2 * aSeq k) := mul_one _

/-- **Uniform Gevrey-2 bound for ALL `m ≥ r`:**
`|psiSuffixDeriv k m r x| ≤ (1 / (2 * aSeq (k + r))) * ∏_{j < r} (aSeq (k + j))⁻¹`. -/
theorem psiSuffixDeriv_abs_le_sharp {k m r : ℕ} (hm : r ≤ m) (x : ℝ) :
    |psiSuffixDeriv k m r x| ≤
      (1 / (2 * aSeq (k + r))) * ∏ j ∈ Finset.range r, (aSeq (k + j))⁻¹ := by
  induction r generalizing k m x with
  | zero =>
    simp only [psiSuffixDeriv, add_zero, Finset.range_zero, Finset.prod_empty, mul_one]
    exact psiSuffix_abs_le_head k m x
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      unfold psiSuffixDeriv
      have hbd := diffBox_abs_le (aSeq_pos k) (fun y => ih (k := k + 1) (m := m) (by omega) y) x
      calc |diffBox (aSeq k) (psiSuffixDeriv (k + 1) m r) x|
          ≤ (aSeq k)⁻¹ * ((1 / (2 * aSeq (k + 1 + r))) * ∏ j ∈ Finset.range r, (aSeq (k + 1 + j))⁻¹) := hbd
        _ = (1 / (2 * aSeq (k + (r + 1)))) * ∏ j ∈ Finset.range (r + 1), (aSeq (k + j))⁻¹ := by
            rw [Finset.prod_range_succ', show k + 1 + r = k + (r + 1) by omega]
            simp only [add_zero]
            have hpeq : ∏ j ∈ Finset.range r, (aSeq (k + 1 + j))⁻¹ =
                ∏ j ∈ Finset.range r, (aSeq (k + (j + 1)))⁻¹ :=
              Finset.prod_congr rfl fun j _ => by congr 2; omega
            rw [hpeq]; ring

/-- Explicit uniform Gevrey-2 constant `M_r = (2 / ell) * (16 / ell)^r * (r!)^2`. -/
noncomputable def gevreyM (r : ℕ) : ℝ :=
  (2 / ell) * (16 / ell) ^ r * ((r ! : ℝ) ^ 2)

theorem gevreyM_pos (r : ℕ) : 0 < gevreyM r := by unfold gevreyM; have := ell_pos; positivity

theorem psiSuffixDeriv_abs_le_gevreyM {m r : ℕ} (hm : r ≤ m) (x : ℝ) :
    |psiSuffixDeriv 0 m r x| ≤ gevreyM r := by
  have h := psiSuffixDeriv_abs_le_sharp (k := 0) hm x
  simp only [zero_add] at h
  exact h.trans (gevrey2_deriv_majorant r)

/-- Exact commutativity: `convBox a (boxDensity b) = convBox b (boxDensity a)`. -/
private lemma convBox_boxDensity_comm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    convBox a (boxDensity b) x = convBox b (boxDensity a) x := by
  have heq : ∀ c d : ℝ, 0 < c → 0 < d →
      convBox c (boxDensity d) x =
        (1 / (4 * c * d)) * max 0 (min (x + c) d - max (x - c) (-d)) := by
    intro c d hc hd
    rw [convBox_eq_shift]
    have hlo : max (x - c) (-d) ≤ min (x + c) d →
        ∫ y in (x - c)..(x + c), boxDensity d y = (1 / (2 * d)) * (min (x + c) d - max (x - c) (-d)) := by
      intro hle
      have h1 : x - c ≤ max (x - c) (-d) := le_max_left _ _
      have h2 : min (x + c) d ≤ x + c := min_le_left _ _
      have hint : ∀ p q : ℝ, IntervalIntegrable (boxDensity d) volume p q := fun p q =>
        IntervalIntegrable.mono_fun' (g := fun _ => 1 / (2 * d)) intervalIntegrable_const
          (boxDensity_measurable d).aestronglyMeasurable
          (Filter.Eventually.of_forall fun t => by
            change ‖boxDensity d t‖ ≤ 1 / (2 * d)
            rw [Real.norm_of_nonneg (boxDensity_nonneg hd t)]; exact boxDensity_le hd t)
      have a1 := intervalIntegral.integral_add_adjacent_intervals (hint (x - c) (max (x - c) (-d))) (hint (max (x - c) (-d)) (min (x + c) d))
      have a2 := intervalIntegral.integral_add_adjacent_intervals (hint (x - c) (min (x + c) d)) (hint (min (x + c) d) (x + c))
      have hL : ∫ y in (x - c)..(max (x - c) (-d)), boxDensity d y = 0 := by
        by_cases he : x - c = max (x - c) (-d)
        · rw [← he, intervalIntegral.integral_same]
        · have hlt : x - c < -d := by by_contra h; push Not at h; exact he (max_eq_left h).symm
          rw [show max (x - c) (-d) = -d from max_eq_right hlt.le,
            intervalIntegral.integral_of_le hlt.le,
            MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
            setIntegral_congr_fun measurableSet_Ioo fun y hy => boxDensity_eq_zero_of_gt (by rw [abs_of_neg (by linarith [hy.2])]; linarith [hy.2]),
            integral_zero]
      have hR : ∫ y in (min (x + c) d)..(x + c), boxDensity d y = 0 := by
        by_cases he : min (x + c) d = x + c
        · rw [he, intervalIntegral.integral_same]
        · have hgt : d < x + c := by by_contra h; push Not at h; exact he (min_eq_left h)
          rw [show min (x + c) d = d from min_eq_right hgt.le,
            intervalIntegral.integral_of_le hgt.le,
            MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
            setIntegral_congr_fun measurableSet_Ioo fun y hy => boxDensity_eq_zero_of_gt (by rw [abs_of_pos (by linarith [hy.1])]; linarith [hy.1]),
            integral_zero]
      have hM : ∫ y in (max (x - c) (-d))..(min (x + c) d), boxDensity d y = (1 / (2 * d)) * (min (x + c) d - max (x - c) (-d)) := by
        calc ∫ y in (max (x - c) (-d))..(min (x + c) d), boxDensity d y
            = ∫ _y in (max (x - c) (-d))..(min (x + c) d), (1 / (2 * d) : ℝ) :=
              intervalIntegral.integral_congr fun y hy => by
                rw [Set.uIcc_of_le hle] at hy; unfold boxDensity
                rw [ite_eq_left (abs_le.mpr ⟨le_trans (le_max_right _ _) hy.1, le_trans hy.2 (min_le_right _ _)⟩)]
          _ = (1 / (2 * d)) * (min (x + c) d - max (x - c) (-d)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      linarith
    by_cases hle : max (x - c) (-d) ≤ min (x + c) d
    · rw [hlo hle, max_eq_right (sub_nonneg.mpr hle)]; field_simp [hc.ne', hd.ne']; ring
    · push Not at hle
      have h0 : ∫ y in (x - c)..(x + c), boxDensity d y = 0 := by
        rw [intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc.symm,
          setIntegral_congr_fun measurableSet_Ioo fun y hy => boxDensity_eq_zero_of_gt ?_, integral_zero]
        by_contra hnot; push Not at hnot
        have ⟨hyl, hyu⟩ := abs_le.mp hnot
        linarith [max_le hy.1.le hyl, le_min hy.2.le hyu]
      rw [h0, mul_zero, max_eq_left (by linarith), mul_zero]
  rw [heq a b ha hb, heq b a hb ha]
  congr 1; · ring
  congr 1
  -- min(x+a, b) - max(x-a, -b) = min(x+b, a) - max(x-b, -a) by case analysis
  simp only [min_def, max_def]; split_ifs <;> linarith

/-- Appending the next factor at the bottom equals applying `convBox (aSeq (k + m + 1))` on the outside. -/
theorem psiSuffix_succ_eq_convBox (k m : ℕ) (x : ℝ) :
    psiSuffix k (m + 1) x = convBox (aSeq (k + m + 1)) (psiSuffix k m) x := by
  induction m generalizing k x with
  | zero => exact convBox_boxDensity_comm (aSeq_pos k) (aSeq_pos (k + 1)) x
  | succ m ih =>
    change convBox (aSeq k) (psiSuffix (k + 1) (m + 1)) x =
      convBox (aSeq (k + (m + 1) + 1)) (convBox (aSeq k) (psiSuffix (k + 1) m)) x
    have hfun : psiSuffix (k + 1) (m + 1) = convBox (aSeq (k + (m + 1) + 1)) (psiSuffix (k + 1) m) := by
      ext y; simpa [show k + 1 + m + 1 = k + (m + 1) + 1 by omega] using ih (k + 1) y
    rw [hfun]
    obtain ⟨hm', hb'⟩ := psiSuffix_measurable_and_bound (k + 1) m
    exact convBox_comm (aSeq_pos k) (aSeq_pos _) hm' hb' x

theorem psiSuffixDeriv_succ_eq_convBox {k m r : ℕ} (hm : r + 1 ≤ m) (x : ℝ) :
    psiSuffixDeriv k (m + 1) r x = convBox (aSeq (k + m + 1)) (psiSuffixDeriv k m r) x := by
  induction r generalizing k m x with
  | zero =>
    have hz1 : psiSuffixDeriv k (m + 1) 0 = psiSuffix k (m + 1) := rfl
    have hz2 : psiSuffixDeriv k m 0 = psiSuffix k m := by cases m <;> rfl
    rw [hz1, hz2]; exact psiSuffix_succ_eq_convBox k m x
  | succ r ih =>
    cases m with
    | zero => omega
    | succ m =>
      change diffBox (aSeq k) (psiSuffixDeriv (k + 1) (m + 1) r) x =
        convBox (aSeq (k + (m + 1) + 1)) (diffBox (aSeq k) (psiSuffixDeriv (k + 1) m r)) x
      have hfun : psiSuffixDeriv (k + 1) (m + 1) r =
          convBox (aSeq (k + (m + 1) + 1)) (psiSuffixDeriv (k + 1) m r) := by
        ext y; simpa [show k + 1 + m + 1 = k + (m + 1) + 1 by omega] using ih (k := k + 1) (m := m) (by omega) y
      rw [hfun]
      exact (convBox_diffBox_comm_of_cont (psiSuffixDeriv_continuous (k := k + 1) (m := m) (by omega)) x).symm

/-- **Uniform Cauchy step bound for every derivative order `r`:**
`|psiSuffixDeriv 0 (m + 1) r x - psiSuffixDeriv 0 m r x| ≤ aSeq (m + 1) * gevreyM (r + 1)`. -/
theorem psiSuffixDeriv_step_abs_le {m r : ℕ} (hm : r + 2 ≤ m) (x : ℝ) :
    |psiSuffixDeriv 0 (m + 1) r x - psiSuffixDeriv 0 m r x| ≤ aSeq (m + 1) * gevreyM (r + 1) := by
  rw [psiSuffixDeriv_succ_eq_convBox (k := 0) (by omega) x, zero_add]
  exact convBox_sub_self_abs_le (aSeq_pos (m + 1))
    (fun y => psiSuffixDeriv_hasDerivAt (k := 0) (m := m) (r := r) hm y)
    (psiSuffixDeriv_continuous (k := 0) (m := m) (r := r) (by omega))
    (fun y => psiSuffixDeriv_abs_le_gevreyM (m := m) (r := r + 1) (by omega) y) x

/-- Pointwise limit of the `r`-th derivative of `psiSuffix 0 m` as `m → ∞`. -/
noncomputable def psiInfDeriv (r : ℕ) (x : ℝ) : ℝ :=
  limUnder atTop fun m : ℕ => psiSuffixDeriv 0 m r x

/-- **The actual infinite convolution density `ψ_∞ = r_1 * r_2 * r_3 * ...` (Priorität 4!).** -/
noncomputable def psiInf (x : ℝ) : ℝ := psiInfDeriv 0 x

theorem psiSuffixDeriv_tendstoUniformly (r : ℕ) :
    TendstoUniformly (fun m : ℕ => psiSuffixDeriv 0 m r) (psiInfDeriv r) atTop := by
  have hdist : ∀ m : ℕ, ∀ x : ℝ, r + 2 ≤ m →
      dist (psiSuffixDeriv 0 m r x) (psiSuffixDeriv 0 (m + 1) r x) ≤ aSeq (m + 1) * gevreyM (r + 1) :=
    fun m x hm => by rw [Real.dist_eq, abs_sub_comm]; exact psiSuffixDeriv_step_abs_le hm x
  have htail : ∀ m n : ℕ, r + 2 ≤ m → m ≤ n → ∀ x : ℝ,
      |psiSuffixDeriv 0 n r x - psiSuffixDeriv 0 m r x| ≤
        (∑ j ∈ Finset.Ico m n, aSeq (j + 1)) * gevreyM (r + 1) := by
    intro m n hm hmn x
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hle : m ≤ n
      · have htri := abs_sub_le (psiSuffixDeriv 0 (n + 1) r x) (psiSuffixDeriv 0 n r x) (psiSuffixDeriv 0 m r x)
        have hstep := psiSuffixDeriv_step_abs_le (m := n) (r := r) (by omega) x
        have hsum : ∑ j ∈ Finset.Ico m (n + 1), aSeq (j + 1) = (∑ j ∈ Finset.Ico m n, aSeq (j + 1)) + aSeq (n + 1) :=
          Finset.sum_Ico_succ_top hle _
        rw [hsum, add_mul]; linarith [ih hle]
      · have : m = n + 1 := by omega
        subst this; simp
  have hsum_s : Summable (fun j : ℕ => aSeq (j + 1) * gevreyM (r + 1)) :=
    (aSeq_summable.comp_injective Nat.succ_injective).mul_right _
  have htend : Tendsto (fun N : ℕ => ∑' j : ℕ, aSeq (N + j + 1) * gevreyM (r + 1)) atTop (nhds 0) :=
    (tendsto_sum_nat_add (fun j => aSeq (j + 1) * gevreyM (r + 1))).congr fun N =>
      tsum_congr fun j => by congr 2; omega
  have hico_le : ∀ m n : ℕ,
      (∑ j ∈ Finset.Ico m n, aSeq (j + 1)) * gevreyM (r + 1) ≤
        ∑' j : ℕ, aSeq (m + j + 1) * gevreyM (r + 1) := by
    intro m n
    rw [Finset.sum_mul]
    have hre : ∑ j ∈ Finset.Ico m n, aSeq (j + 1) * gevreyM (r + 1) =
        ∑ k ∈ Finset.range (n - m), aSeq (m + k + 1) * gevreyM (r + 1) := by
      refine Finset.sum_nbij' (fun j => j - m) (fun k => m + k)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun k hk => Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hk; omega))
        (fun j hj => by have := Finset.mem_Ico.mp hj; omega)
        (fun k _ => by omega)
        (fun j hj => by have := Finset.mem_Ico.mp hj; congr 2; omega)
    rw [hre]
    exact (hsum_s.comp_injective (fun _ _ h => add_left_cancel h : Function.Injective (fun k => m + k))).sum_le_tsum _
      (fun k _ => mul_nonneg (aSeq_pos _).le (gevreyM_pos _).le)
  have hcauchy : ∀ x : ℝ, CauchySeq (fun m : ℕ => psiSuffixDeriv 0 m r x) := by
    intro x; rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend ε hε
    refine ⟨max (r + 2) N0, fun m hm n hn => ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := htail m n (le_trans (le_max_left _ _) hm) hmn x
    have h2 := hico_le m n
    have h3 := hN0 m (le_trans (le_max_right _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (aSeq_pos _).le (gevreyM_pos _).le)] at h3
    linarith
  have hpt : ∀ x : ℝ, Tendsto (fun m : ℕ => psiSuffixDeriv 0 m r x) atTop (nhds (psiInfDeriv r x)) := fun x => by
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hcauchy x)
    rw [psiInfDeriv, hL.limUnder_eq]; exact hL
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp htend (ε / 2) (by linarith)
  refine Filter.eventually_atTop.mpr ⟨max (r + 2) N0, fun m hm x => ?_⟩
  have hbound : ∀ᶠ n : ℕ in atTop, dist (psiSuffixDeriv 0 m r x) (psiSuffixDeriv 0 n r x) ≤ ε / 2 := by
    refine Filter.eventually_atTop.mpr ⟨m, fun n hmn => ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have h1 := htail m n (le_trans (le_max_left _ _) hm) hmn x
    have h2 := hico_le m n
    have h3 := hN0 m (le_trans (le_max_right _ _) hm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun _ => mul_nonneg (aSeq_pos _).le (gevreyM_pos _).le)] at h3
    linarith
  have hd_lim := le_of_tendsto ((tendsto_const_nhds.dist (hpt x))) hbound
  rw [dist_comm]; linarith

theorem psiInfDeriv_continuous (r : ℕ) : Continuous (psiInfDeriv r) :=
  (psiSuffixDeriv_tendstoUniformly r).continuous
    ((Filter.eventually_atTop.mpr ⟨r + 1, fun _ hm => psiSuffixDeriv_continuous (k := 0) hm⟩).frequently)

theorem psiInfDeriv_hasDerivAt (r : ℕ) (x : ℝ) :
    HasDerivAt (psiInfDeriv r) (psiInfDeriv (r + 1) x) x :=
  hasDerivAt_of_tendstoUniformly (psiSuffixDeriv_tendstoUniformly (r + 1))
    (Filter.eventually_atTop.mpr ⟨r + 2, fun _ hm y => psiSuffixDeriv_hasDerivAt hm y⟩)
    (fun y => (psiSuffixDeriv_tendstoUniformly r).tendsto_at y) x

theorem psiInfDeriv_eq_iteratedDeriv (r : ℕ) : iteratedDeriv r psiInf = psiInfDeriv r := by
  induction r with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ r ih =>
    rw [iteratedDeriv_succ, ih]
    ext x; exact (psiInfDeriv_hasDerivAt r x).deriv

/-- **`ψ_∞ ∈ C^∞(ℝ)` (genuinely proved, zero `sorry`!; `⊤ : ℕ∞` denotes `C^∞`, not analytic `ω`).** -/
theorem psiInf_contDiff_top : ContDiff ℝ (⊤ : ℕ∞) psiInf := by
  have hall : ∀ r k : ℕ, ContDiff ℝ r (psiInfDeriv k) := by
    intro r; induction r with
    | zero => intro k; exact contDiff_zero.mpr (psiInfDeriv_continuous k)
    | succ r ih =>
      intro k
      rw [show ((r + 1 : ℕ) : WithTop ℕ∞) = (r : WithTop ℕ∞) + 1 by norm_cast,
        contDiff_succ_iff_deriv]
      refine ⟨fun x => (psiInfDeriv_hasDerivAt k x).differentiableAt, by simp, ?_⟩
      have heq : deriv (psiInfDeriv k) = psiInfDeriv (k + 1) :=
        funext fun x => (psiInfDeriv_hasDerivAt k x).deriv
      rw [heq]; exact ih (k + 1)
  exact contDiff_infty.mpr fun n => hall n 0

theorem psiInf_nonneg (x : ℝ) : 0 ≤ psiInf x :=
  ge_of_tendsto' ((psiSuffixDeriv_tendstoUniformly 0).tendsto_at x) fun m => by
    have hz : psiSuffixDeriv 0 m 0 x = psiSuffix 0 m x := by cases m <;> rfl
    rw [hz]; exact psiSuffix_nonneg 0 m x

theorem psiInf_even (x : ℝ) : psiInf (-x) = psiInf x :=
  tendsto_nhds_unique
    (((psiSuffixDeriv_tendstoUniformly 0).tendsto_at (-x)).congr fun m => by
      have hz1 : psiSuffixDeriv 0 m 0 (-x) = psiSuffix 0 m (-x) := by cases m <;> rfl
      have hz2 : psiSuffixDeriv 0 m 0 x = psiSuffix 0 m x := by cases m <;> rfl
      rw [hz1, hz2]; exact psiSuffix_even 0 m x)
    ((psiSuffixDeriv_tendstoUniformly 0).tendsto_at x)

theorem psiInf_support {x : ℝ} (hx : ell / 2 ≤ |x|) : psiInf x = 0 := by
  by_cases hgt : ell / 2 < |x|
  · exact tendsto_nhds_unique ((psiSuffixDeriv_tendstoUniformly 0).tendsto_at x)
      (tendsto_const_nhds.congr fun m => by
        have hz : psiSuffixDeriv 0 m 0 x = psiSuffix 0 m x := by cases m <;> rfl
        rw [hz]; exact (psiSuffix_support_ell m hgt).symm)
  · have heq : |x| = ell / 2 := le_antisymm (le_of_not_gt hgt) hx
    have hpos_val : psiInf (ell / 2) = 0 := by
      have hcont := psiInfDeriv_continuous 0
      have ht : Tendsto (fun n : ℕ => ell / 2 + 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds (ell / 2)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have h1 := (hcont.tendsto (ell / 2)).comp ht
      have h2 : Tendsto (fun n : ℕ => psiInf (ell / 2 + 1 / ((n + 1 : ℕ) : ℝ))) atTop (nhds 0) :=
        tendsto_const_nhds.congr fun n => by
          have hp : 0 < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          have habs : ell / 2 < |ell / 2 + 1 / ((n + 1 : ℕ) : ℝ)| := by
            rw [abs_of_pos (by linarith [ell_pos, hp])]; linarith
          exact (tendsto_nhds_unique ((psiSuffixDeriv_tendstoUniformly 0).tendsto_at _)
            (tendsto_const_nhds.congr fun m => by
              have hz : psiSuffixDeriv 0 m 0 (ell / 2 + 1 / ((n + 1 : ℕ) : ℝ)) =
                  psiSuffix 0 m (ell / 2 + 1 / ((n + 1 : ℕ) : ℝ)) := by cases m <;> rfl
              rw [hz]; exact (psiSuffix_support_ell m habs).symm)).symm
      exact tendsto_nhds_unique h1 h2
    rcases abs_eq (by linarith [ell_pos] : 0 ≤ ell / 2) |>.mp heq with rfl | rfl
    · exact hpos_val
    · rw [psiInf_even]; exact hpos_val

/-- **Genuine Gevrey-2 derivative bound for `psiInf` (ALL `r : ℕ`, ALL `x : ℝ`!):**
`|iteratedDeriv r psiInf x| ≤ (2 / ℓ) * (16 / ℓ)^r * (r!)^2`. -/
theorem psiInf_gevrey2_bound (r : ℕ) (x : ℝ) :
    |iteratedDeriv r psiInf x| ≤ (2 / ell) * (16 / ell) ^ r * ((r ! : ℝ) ^ 2) := by
  rw [psiInfDeriv_eq_iteratedDeriv]
  exact le_of_tendsto (((psiSuffixDeriv_tendstoUniformly r).tendsto_at x).abs)
    (Filter.eventually_atTop.mpr ⟨r, fun _ hm => psiSuffixDeriv_abs_le_gevreyM hm x⟩)

theorem laplace_psiSuffix_eq (k m : ℕ) (z : ℂ) :
    ∫ x : ℝ, (psiSuffix k m x : ℂ) * Complex.exp (z * (x : ℂ)) =
      ∏ j ∈ Finset.range (m + 1), sinhFactor ((aSeq (k + j) : ℂ) * z) := by
  induction m generalizing k with
  | zero =>
    have hprod : ∏ j ∈ Finset.range (0 + 1), sinhFactor ((aSeq (k + j) : ℂ) * z) =
        sinhFactor ((aSeq k : ℂ) * z) := by simp
    rw [hprod]
    change ∫ x : ℝ, (boxDensity (aSeq k) x : ℂ) * Complex.exp (z * (x : ℂ)) = _
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-aSeq k) (aSeq k)) fun x hx => by
      simp only [Set.mem_Icc, not_and_or, not_le] at hx
      have hgt : aSeq k < |x| := by
        rcases hx with h | h
        · rw [abs_of_neg (by linarith [aSeq_pos k])]; linarith
        · rw [abs_of_pos (by linarith [aSeq_pos k])]; exact h
      rw [boxDensity_eq_zero_of_gt hgt, Complex.ofReal_zero, zero_mul]]
    rw [MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Icc.symm.trans Ioo_ae_eq_Ioc),
      ← intervalIntegral.integral_of_le (by linarith [aSeq_pos k] : -aSeq k ≤ aSeq k)]
    calc ∫ x in (-aSeq k)..aSeq k, (boxDensity (aSeq k) x : ℂ) * Complex.exp (z * (x : ℂ))
        = ∫ x in (-aSeq k)..aSeq k, ((1 / (2 * aSeq k) : ℝ) : ℂ) * Complex.exp (z * (x : ℂ)) :=
          intervalIntegral.integral_congr fun x hx => by
            rw [Set.uIcc_of_le (by linarith [aSeq_pos k] : -aSeq k ≤ aSeq k)] at hx
            unfold boxDensity; rw [ite_eq_left (abs_le.mpr hx)]
      _ = sinhFactor ((aSeq k : ℂ) * z) := laplace_uniform_box_eq_sinh (aSeq_pos k) z
  | succ m ih =>
    obtain ⟨hm, hb⟩ := psiSuffix_measurable_and_bound (k + 1) m
    rw [psiSuffix, laplace_convBox (aSeq_pos k) hm ⟨_, hb⟩ (fun _ hx => psiSuffix_support (k + 1) m hx) z,
      ih (k + 1)]
    symm; rw [Finset.prod_range_succ']
    simp only [add_zero]; rw [mul_comm]; congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [show k + (j + 1) = k + 1 + j by omega]

/-- **Exact Laplace transform of `ψ_∞` equals the infinite product `GInf z` for ALL `z : ℂ`!** -/
theorem laplace_psiInf_eq_GInf (z : ℂ) :
    ∫ x in (-(ell / 2))..(ell / 2), (psiInf x : ℂ) * Complex.exp (z * (x : ℂ)) = GInf z := by
  have hl : 0 < ell / 2 := by linarith [ell_pos]
  have h1 : Tendsto (fun m : ℕ => ∫ x in (-(ell / 2))..(ell / 2), (psiSuffix 0 m x : ℂ) * Complex.exp (z * (x : ℂ)))
      atTop (nhds (∫ x in (-(ell / 2))..(ell / 2), (psiInf x : ℂ) * Complex.exp (z * (x : ℂ)))) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    simp_rw [intervalIntegral.integral_of_le (by linarith : -(ell / 2) ≤ ell / 2)]
    refine tendsto_integral_of_dominated_convergence
      (fun _ => gevreyM 0 * Real.exp (|z.re| * (ell / 2)))
      (fun m => ((Complex.continuous_ofReal.measurable.comp (psiSuffix_measurable_and_bound 0 m).1).mul
        (Complex.continuous_exp.measurable.comp (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable)
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne))
      (fun m => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, show (z * (x : ℂ)).re = z.re * x by simp]
        have hre_le : z.re * x ≤ |z.re| * (ell / 2) := by
          calc z.re * x ≤ |z.re * x| := le_abs_self _
            _ = |z.re| * |x| := abs_mul _ _
            _ ≤ |z.re| * (ell / 2) := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hx.1.le, hx.2⟩) (abs_nonneg _)
        have hz : psiSuffixDeriv 0 m 0 x = psiSuffix 0 m x := by cases m <;> rfl
        have hb := psiSuffixDeriv_abs_le_gevreyM (m := m) (r := 0) (Nat.zero_le m) x
        rw [hz] at hb
        exact mul_le_mul hb (Real.exp_le_exp.mpr hre_le) (Real.exp_nonneg _) (gevreyM_pos 0).le)
      (by
        filter_upwards with x
        have ht0 : Tendsto (fun m : ℕ => psiSuffix 0 m x) atTop (nhds (psiInf x)) :=
          ((psiSuffixDeriv_tendstoUniformly 0).tendsto_at x).congr fun m => by cases m <;> rfl
        exact ((Complex.continuous_ofReal.tendsto (psiInf x)).comp ht0).mul_const _)
  have h2 : Tendsto (fun m : ℕ => ∫ x in (-(ell / 2))..(ell / 2), (psiSuffix 0 m x : ℂ) * Complex.exp (z * (x : ℂ)))
      atTop (nhds (GInf z)) := by
    have heq : ∀ m : ℕ, ∫ x in (-(ell / 2))..(ell / 2), (psiSuffix 0 m x : ℂ) * Complex.exp (z * (x : ℂ)) =
        ∏ j ∈ Finset.range (m + 1), sinhFactor ((aSeq j : ℂ) * z) := by
      intro m
      rw [intervalIntegral.integral_of_le (by linarith),
        MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Icc),
        MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp only [Set.mem_Icc, not_and_or, not_le] at hx
          rw [psiSuffix_support_ell m (by rcases hx with h | h; rw [abs_of_neg (by linarith)]; linarith; rw [abs_of_pos (by linarith)]; exact h),
            Complex.ofReal_zero, zero_mul],
        laplace_psiSuffix_eq 0 m z]
      exact Finset.prod_congr rfl fun j _ => by simp
    simp_rw [heq]
    exact ((GInf_multipliable z).hasProd.tendsto_prod_nat).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique h1 h2

theorem psiInf_integral_eq_one : ∫ x in (-(ell / 2))..(ell / 2), psiInf x = 1 := by
  have h := laplace_psiInf_eq_GInf 0
  simp only [zero_mul, Complex.exp_zero, mul_one, GInf_zero] at h
  rw [intervalIntegral.integral_ofReal] at h
  exact Complex.ofReal_injective h

end GreenV8.InfConvReal

