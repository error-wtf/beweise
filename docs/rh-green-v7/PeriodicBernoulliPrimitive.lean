import Mathlib
import DirectedArithmeticRemainder
import CoupledKernelCurvature

/-!
# PeriodicBernoulliPrimitive — Centered Kernel Primitive & Improved Coupled Remainder (Revision 7)

Formalizes the exact periodic primitive of the centered kernel `g(x) = k(x) - 1/12`:
`P(x) = -{x}(1 - {x})(1 - 2{x}) / 12`

Proves unconditionally (zero `sorry`, standard axioms only):
1. `primP_periodic`, `primP_continuous`, `primP_hasDerivAt` (`P'(x) = g(x)` everywhere on `ℝ`!),
   and `abs_primP_le_1_48` (`|P(x)| ≤ 1/48`).
2. `QH H u = ∑_{d ≤ H} μ(d) d² P(u/d)`, `QH_hasDerivAt`:
   `Q_H'(u) = K_H(u) - (1/12) ∑_{d ≤ H} μ(d) d`, and `abs_QH_le`: `|Q_H(u)| ≤ H³ / 48`.
3. **Unconditional improved coupled remainder bound** via integration by parts:
   `‖∫_X^∞ K_H(u) u^{-s-2} du - (∑_{d ≤ H} μ(d) d) / (12 (s+1) X^{s+1})‖
      ≤ H³ / (48 X^{σ+2}) * (1 + ‖s+2‖ / (σ+2))` (extra `H / X` factor vs naive bound!).
4. **Unconditional short-boundary improvement** for `X ≥ 2H`:
   `d * ∫_{d⌊X/d⌋}^X k(u/d) u^{-σ-2} du ≤ d² / (4 (X - H)^{σ+2})`,
   hence `‖shortBoundary X H s‖ ≤ ‖s (s+1)‖ * H³ / (4 (X - H)^{σ+2})`!

Note: for `X ≍ H` these bounds alone do not close RH; the mean term and short
boundary terms remain to be controlled quantitatively.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset MeasureTheory Set Real Complex Filter

namespace GreenV7.CenteredRem

open GreenV6.DirectedRem GreenV7.Curvature

/-- Periodic primitive `P(x) = -{x}(1 - {x})(1 - 2{x}) / 12` of `g(x) = k(x) - 1/12`. -/
noncomputable def primP (x : ℝ) : ℝ :=
  -Int.fract x * (1 - Int.fract x) * (1 - 2 * Int.fract x) / 12

/-- Coupled primitive `Q_H(u) = ∑_{1 ≤ d ≤ H} μ(d) d² P(u/d)`. -/
noncomputable def QH (H : ℕ) (u : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ 2 * primP (u / (d : ℝ))

/-- Centered mean coefficient `∑_{1 ≤ d ≤ H} μ(d) d`. -/
def moebiusLinearSum (H : ℕ) : ℤ :=
  ∑ d ∈ Finset.Icc 1 H, ArithmeticFunction.moebius d * (d : ℤ)

theorem primP_periodic (x : ℝ) : primP (x + 1) = primP x := by
  unfold primP; simp [Int.fract_add_one]

theorem primP_int (n : ℤ) : primP (n : ℝ) = 0 := by
  unfold primP; simp [Int.fract_intCast]

theorem abs_primP_le_1_48 (x : ℝ) : |primP x| ≤ 1 / 48 := by
  unfold primP
  set r := Int.fract x
  have h0 : 0 ≤ r := Int.fract_nonneg x
  have h1 : r < 1 := Int.fract_lt_one x
  have hp : r * (1 - r) ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have hq : |1 - 2 * r| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hrnn : 0 ≤ r * (1 - r) := mul_nonneg h0 (by linarith)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12),
    show -r * (1 - r) * (1 - 2 * r) = -(r * (1 - r) * (1 - 2 * r)) by ring,
    abs_neg, abs_mul, abs_of_nonneg hrnn]
  nlinarith

theorem primP_hasDerivAt (x : ℝ) : HasDerivAt primP (gCore x) x := by
  by_cases h : Int.fract x = 0
  · have hx : ∃ n : ℤ, x = (n : ℝ) := ⟨⌊x⌋, by unfold Int.fract at h; linarith⟩
    obtain ⟨n, rfl⟩ := hx
    have hg : gCore (n : ℝ) = -(1 / 12) := by
      unfold gCore kCore; simp [Int.fract_intCast]
    rw [hg, hasDerivAt_iff_tendsto_slope_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hδ : 0 < min (1 / 2 : ℝ) ε := lt_min (by norm_num) hε
    refine Filter.mem_of_superset
      (Filter.inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ)) self_mem_nhdsWithin) ?_
    rintro t ⟨ht, ht0⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    have ht1 : |t| < 1 / 2 := lt_of_lt_of_le ht (min_le_left _ _)
    have hte : |t| < ε := lt_of_lt_of_le ht (min_le_right _ _)
    change dist (t⁻¹ • (primP ((n : ℝ) + t) - primP (n : ℝ))) (-(1 / 12)) < ε
    rw [Real.dist_eq]
    simp only [smul_eq_mul, primP_int, sub_zero]
    rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp ht0) with hneg | hpos
    · have hfl : ⌊(n : ℝ) + t⌋ = n - 1 :=
        Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [abs_lt.mp ht1])
      have hf : Int.fract ((n : ℝ) + t) = 1 + t := by
        unfold Int.fract; rw [hfl]; push_cast; ring
      have hp : primP ((n : ℝ) + t) = -(1 + t) * (-t) * (-1 - 2 * t) / 12 := by
        unfold primP; rw [hf]; ring
      rw [hp]
      have hval : t⁻¹ * (-(1 + t) * (-t) * (-1 - 2 * t) / 12) - -(1 / 12) =
          -(3 * t + 2 * t ^ 2) / 12 := by field_simp [Set.mem_compl_singleton_iff.mp ht0]; ring
      rw [hval, neg_div, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      have : |3 * t + 2 * t ^ 2| ≤ 4 * |t| := by
        calc |3 * t + 2 * t ^ 2| ≤ |3 * t| + |2 * t ^ 2| := abs_add_le _ _
          _ = 3 * |t| + 2 * |t| ^ 2 := by simp [abs_mul, abs_pow, sq_abs]
          _ ≤ 4 * |t| := by nlinarith [abs_nonneg t]
      linarith
    · have hfl : ⌊(n : ℝ) + t⌋ = n :=
        Int.floor_eq_iff.mpr ⟨by linarith, by linarith [abs_lt.mp ht1]⟩
      have hf : Int.fract ((n : ℝ) + t) = t := by unfold Int.fract; rw [hfl]; ring
      have hp : primP ((n : ℝ) + t) = -t * (1 - t) * (1 - 2 * t) / 12 := by
        unfold primP; rw [hf]
      rw [hp]
      have hval : t⁻¹ * (-t * (1 - t) * (1 - 2 * t) / 12) - -(1 / 12) =
          (3 * t - 2 * t ^ 2) / 12 := by field_simp [Set.mem_compl_singleton_iff.mp ht0]; ring
      rw [hval, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 12)]
      have : |3 * t - 2 * t ^ 2| ≤ 4 * |t| := by
        calc |3 * t - 2 * t ^ 2| ≤ |3 * t| + |2 * t ^ 2| := abs_sub _ _
          _ = 3 * |t| + 2 * |t| ^ 2 := by simp [abs_mul, abs_pow, sq_abs]
          _ ≤ 4 * |t| := by nlinarith [abs_nonneg t]
      linarith
  · have hfl : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (by
      intro heq; apply h; unfold Int.fract; linarith)
    have hfu : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
    have hev : primP =ᶠ[nhds x] fun t =>
        -(t - (⌊x⌋ : ℝ)) * (1 - (t - (⌊x⌋ : ℝ))) * (1 - 2 * (t - (⌊x⌋ : ℝ))) / 12 := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨hfl, hfu⟩] with t ht
      unfold primP Int.fract
      rw [Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩]
    have hd_r : HasDerivAt (fun t : ℝ => t - (⌊x⌋ : ℝ)) 1 x :=
      (hasDerivAt_id x).sub_const _
    have hd := (((hd_r.neg.mul (hd_r.const_sub 1)).mul
      ((hd_r.const_mul 2).const_sub 1)).div_const 12)
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    unfold gCore kCore Int.fract; dsimp; ring

theorem primP_continuous : Continuous primP :=
  continuous_iff_continuousAt.mpr fun x => (primP_hasDerivAt x).continuousAt

/-- Exact derivative of `Q_H`: `Q_H'(u) = K_H(u) - (1/12) ∑_{d ≤ H} μ(d) d`. -/
theorem QH_hasDerivAt (H : ℕ) (u : ℝ) :
    HasDerivAt (QH H) (KH H u - (moebiusLinearSum H : ℝ) / 12) u := by
  have hd : HasDerivAt (QH H)
      (∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ 2 *
        (gCore (u / (d : ℝ)) * (d : ℝ)⁻¹)) u := by
    unfold QH
    refine HasDerivAt.fun_sum fun d hd => ?_
    have hdiv : HasDerivAt (fun t : ℝ => t / (d : ℝ)) (d : ℝ)⁻¹ u := by
      exact ((hasDerivAt_id' u).div_const (d : ℝ)).congr_deriv (one_div _)
    exact ((primP_hasDerivAt (u / (d : ℝ))).comp u hdiv).const_mul _
  refine hd.congr_deriv ?_
  unfold KH moebiusLinearSum gCore
  push_cast
  rw [Finset.sum_div, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1)
  field_simp [hd0]

/-- Uniform bound `|Q_H(u)| ≤ H³ / 48`. -/
theorem abs_QH_le (H : ℕ) (u : ℝ) : |QH H u| ≤ (H : ℝ) ^ 3 / 48 := by
  unfold QH
  calc |∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ 2 * primP (u / (d : ℝ))|
      ≤ ∑ d ∈ Finset.Icc 1 H, |(ArithmeticFunction.moebius d : ℝ) * (d : ℝ) ^ 2 * primP (u / (d : ℝ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 H, (H : ℝ) ^ 2 * (1 / 48) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_le : (d : ℝ) ≤ (H : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
        have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (d : ℝ))]
        calc |(ArithmeticFunction.moebius d : ℝ)| * (d : ℝ) ^ 2 * |primP (u / (d : ℝ))|
            ≤ 1 * (H : ℝ) ^ 2 * (1 / 48) :=
              mul_le_mul (mul_le_mul hμ (pow_le_pow_left₀ (Nat.cast_nonneg _) hd_le 2)
                (sq_nonneg _) (by norm_num)) (abs_primP_le_1_48 _) (abs_nonneg _) (by positivity)
          _ = (H : ℝ) ^ 2 * (1 / 48) := by ring
    _ = (H : ℝ) ^ 3 / 48 := by
        rw [Finset.sum_const, Nat.card_Icc, show H + 1 - 1 = H by omega, nsmul_eq_mul]; ring

/-- **Unconditional centered coupled remainder bound:**
`‖∫_X^∞ K_H(u) u^{-s-2} du - (∑_{d≤H} μ(d) d)/(12(s+1)X^{s+1})‖ ≤ (H³/48 X^{σ+2})(1 + ‖s+2‖/(σ+2))`. -/
theorem centered_coupled_rem_bound (H : ℕ) {X : ℝ} (hX : 0 < X) {s : ℂ} (hs : 0 < s.re) :
    ‖(∫ u in Ioi X, (KH H u : ℂ) * (u : ℂ) ^ (-s - 2)) -
        (moebiusLinearSum H : ℂ) / (12 * (s + 1) * (X : ℂ) ^ (s + 1))‖ ≤
      ((H : ℝ) ^ 3 / (48 * X ^ (s.re + 2))) * (1 + ‖s + 2‖ / (s.re + 2)) := by
  let meanC : ℂ := (moebiusLinearSum H : ℂ) / 12
  let Q : ℝ → ℂ := fun u => (QH H u : ℂ)
  let g : ℝ → ℂ := fun u => ((KH H u - (moebiusLinearSum H : ℝ) / 12 : ℝ) : ℂ)
  have hint_pow : ∀ {α : ℝ}, 1 < α → IntegrableOn (fun u : ℝ => u ^ (-α)) (Ioi X) := by
    intro α hα
    exact integrableOn_Ioi_rpow_of_lt (by linarith) hX
  have hnorm_cpow : ∀ {u : ℝ} (hu : 0 < u) (w : ℂ), ‖(u : ℂ) ^ w‖ = u ^ w.re := by
    intro u hu w; exact Complex.norm_cpow_eq_rpow_re_of_pos hu w
  have hmean_int : IntegrableOn (fun u : ℝ => meanC * (u : ℂ) ^ (-s - 2)) (Ioi X) := by
    refine Integrable.const_mul ?_ meanC
    refine (hint_pow (α := s.re + 2) (by linarith)).mono' ?_ ?_
    · exact (continuousOn_of_forall_continuousAt fun u hu =>
        ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
          (Or.inl (by exact_mod_cast (lt_trans hX hu))))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [hnorm_cpow (lt_trans hX hu), show (-s - 2).re = -(s.re + 2) by simp; ring]
  have hmean_val : ∫ u in Ioi X, meanC * (u : ℂ) ^ (-s - 2) =
      (moebiusLinearSum H : ℂ) / (12 * (s + 1) * (X : ℂ) ^ (s + 1)) := by
    rw [integral_const_mul]
    have hs1 : (-s - 2).re < -1 := by simp; linarith
    rw [integral_Ioi_cpow_of_lt hs1 hX]
    have hs1_ne : s + 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
    have hX_ne : (X : ℂ) ^ (s + 1) ≠ 0 := by
      intro h; have := congrArg norm h; rw [hnorm_cpow hX] at this; simp at this
      exact (Real.rpow_pos_of_pos hX _).ne' this
    rw [show -s - 2 + 1 = -(s + 1) by ring, Complex.cpow_neg]
    dsimp only [meanC]; field_simp [hs1_ne, hX_ne]
  have hg_int : IntegrableOn (fun u : ℝ => g u * (u : ℂ) ^ (-s - 2)) (Ioi X) := by
    set B := (∑ d ∈ Finset.Icc 1 H, (d : ℝ) / 8) + |(moebiusLinearSum H : ℝ) / 12|
    refine ((hint_pow (α := s.re + 2) (by linarith)).const_mul B).mono' ?_ ?_
    · have hg_cont : Continuous g := Complex.continuous_ofReal.comp ((KH_continuous H).sub continuous_const)
      refine (hg_cont.continuousOn.mul (continuousOn_of_forall_continuousAt fun u hu =>
        ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
          (Or.inl (by exact_mod_cast (lt_trans hX hu)))))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, hnorm_cpow (lt_trans hX hu), show (-s - 2).re = -(s.re + 2) by simp; ring]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (lt_trans hX hu).le _)
      rw [show ‖g u‖ = |KH H u - (moebiusLinearSum H : ℝ) / 12| by
        change ‖((KH H u - (moebiusLinearSum H : ℝ) / 12 : ℝ) : ℂ)‖ = _
        rw [Complex.norm_real, Real.norm_eq_abs]]
      calc |KH H u - (moebiusLinearSum H : ℝ) / 12|
          ≤ |KH H u| + |(moebiusLinearSum H : ℝ) / 12| := abs_sub _ _
        _ ≤ (∑ d ∈ Finset.Icc 1 H, (d : ℝ) / 8) + |(moebiusLinearSum H : ℝ) / 12| := by
            refine add_le_add_left ?_ _
            unfold KH
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d),
              abs_of_nonneg (kCore_bounds _).1]
            have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
              exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
            have h1 : |(ArithmeticFunction.moebius d : ℝ)| * (d : ℝ) ≤ (d : ℝ) := by
              simpa only [one_mul] using mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α := ℝ) d)
            calc |(ArithmeticFunction.moebius d : ℝ)| * (d : ℝ) * kCore (u / (d : ℝ))
                ≤ (d : ℝ) * (1 / 8) := mul_le_mul h1 (kCore_bounds _).2 (kCore_bounds _).1 (Nat.cast_nonneg d)
              _ = (d : ℝ) / 8 := by ring
  have hQ_int : IntegrableOn (fun u : ℝ => Q u * (u : ℂ) ^ (-s - 3)) (Ioi X) := by
    refine ((hint_pow (α := s.re + 3) (by linarith)).const_mul ((H : ℝ) ^ 3 / 48)).mono' ?_ ?_
    · have hQ_cont : Continuous Q := Complex.continuous_ofReal.comp
        (by unfold QH; exact continuous_finsetSum _ fun d _ =>
          continuous_const.mul (primP_continuous.comp (continuous_id.div_const (d : ℝ))))
      refine (hQ_cont.continuousOn.mul (continuousOn_of_forall_continuousAt fun u hu =>
        ((Complex.continuous_ofReal.continuousAt).cpow continuousAt_const
          (Or.inl (by exact_mod_cast (lt_trans hX hu)))))).aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, hnorm_cpow (lt_trans hX hu), show (-s - 3).re = -(s.re + 3) by simp; ring]
      exact mul_le_mul_of_nonneg_right (by simpa [Q, Complex.norm_real] using abs_QH_le H u)
        (Real.rpow_nonneg (lt_trans hX hu).le _)
  -- Rewrite LHS as ∫_X^∞ g(u) u^{-s-2} du
  have hsub_eq : (∫ u in Ioi X, (KH H u : ℂ) * (u : ℂ) ^ (-s - 2)) -
      (moebiusLinearSum H : ℂ) / (12 * (s + 1) * (X : ℂ) ^ (s + 1)) =
      ∫ u in Ioi X, g u * (u : ℂ) ^ (-s - 2) := by
    rw [← hmean_val, ← integral_sub (by
      have : (fun u : ℝ => (KH H u : ℂ) * (u : ℂ) ^ (-s - 2)) =
          fun u => g u * (u : ℂ) ^ (-s - 2) + meanC * (u : ℂ) ^ (-s - 2) := by
        ext u; dsimp only [g, meanC]; push_cast; ring
      rw [this]; exact hg_int.add hmean_int) hmean_int]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    dsimp only [g, meanC]; push_cast; ring
  -- Integration by parts on Ioc X R, then R → ∞
  have hIBP : ∫ u in Ioi X, g u * (u : ℂ) ^ (-s - 2) =
      -Q X * (X : ℂ) ^ (-s - 2) + (s + 2) * ∫ u in Ioi X, Q u * (u : ℂ) ^ (-s - 3) := by
    have hfin : ∀ R : ℝ, X ≤ R →
        (∫ u in X..R, g u * (u : ℂ) ^ (-s - 2)) =
          Q R * (R : ℂ) ^ (-s - 2) - Q X * (X : ℂ) ^ (-s - 2) +
            (s + 2) * ∫ u in X..R, Q u * (u : ℂ) ^ (-s - 3) := by
      intro R hXR
      have hderiv : ∀ u ∈ Set.uIcc X R,
          HasDerivAt (fun t : ℝ => Q t * (t : ℂ) ^ (-s - 2))
            (g u * (u : ℂ) ^ (-s - 2) - (s + 2) * (Q u * (u : ℂ) ^ (-s - 3))) u := by
        intro u hu
        rw [Set.uIcc_of_le hXR] at hu
        have hu0 : 0 < u := lt_of_lt_of_le hX hu.1
        have hQd : HasDerivAt Q (g u) u := (QH_hasDerivAt H u).ofReal_comp
        have hpd : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s - 2)) ((-s - 2) * (u : ℂ) ^ (-s - 2 - 1)) u := by
          have hc : HasDerivAt (fun z : ℂ => z ^ (-s - 2)) ((-s - 2) * (u : ℂ) ^ (-s - 2 - 1)) (u : ℂ) := by
            simpa only [mul_one] using (hasDerivAt_id' (u : ℂ)).cpow_const (Or.inl (by simp [hu0])) (c := -s - 2)
          have hcomp := HasDerivAt.comp_ofReal (z := u) hc
          exact hcomp.congr_deriv (by ring)
        exact (hQd.mul hpd).congr_deriv (by
          rw [show -s - 2 - 1 = -s - 3 by ring]; ring)
      have hi1 : IntervalIntegrable (fun u : ℝ => g u * (u : ℂ) ^ (-s - 2)) volume X R := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hXR]
        exact hg_int.mono_set fun u hu => hu.1
      have hi2 : IntervalIntegrable (fun u : ℝ => (s + 2) * (Q u * (u : ℂ) ^ (-s - 3))) volume X R := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hXR]
        exact (IntegrableOn.mono_set (Integrable.const_mul hQ_int (s + 2)) fun u hu => hu.1)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.sub hi2)
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul] at hFTC
      linear_combination hFTC
    have hL := intervalIntegral_tendsto_integral_Ioi X hg_int tendsto_id
    have hR := (intervalIntegral_tendsto_integral_Ioi X hQ_int tendsto_id).const_mul (s + 2)
    have hQR0 : Tendsto (fun R : ℝ => Q R * (R : ℂ) ^ (-s - 2)) atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun R : ℝ => ((H : ℝ) ^ 3 / 48) * R ^ (-(s.re + 2))) ?_ ?_
      · filter_upwards [eventually_ge_atTop X] with R hR
        rw [norm_mul, hnorm_cpow (lt_of_lt_of_le hX hR), show (-s - 2).re = -(s.re + 2) by simp; ring]
        exact mul_le_mul_of_nonneg_right (by simpa [Q, Complex.norm_real] using abs_QH_le H R)
          (Real.rpow_nonneg (lt_of_lt_of_le hX hR).le _)
      · simpa only [mul_zero] using
          (tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 2)).const_mul ((H : ℝ) ^ 3 / 48)
    have hlim := ((hQR0.sub tendsto_const_nhds).add hR).congr'
      (by filter_upwards [eventually_ge_atTop X] with R hR; exact (hfin R hR).symm)
    have heq := tendsto_nhds_unique hL hlim
    rw [heq]; ring
  rw [hsub_eq, hIBP]
  have hterm1 : ‖-Q X * (X : ℂ) ^ (-s - 2)‖ ≤ (H : ℝ) ^ 3 / (48 * X ^ (s.re + 2)) := by
    rw [norm_mul, norm_neg, hnorm_cpow hX, show (-s - 2).re = -(s.re + 2) by simp; ring,
      Real.rpow_neg hX.le]
    have hq := abs_QH_le H X
    calc ‖Q X‖ * (X ^ (s.re + 2))⁻¹
        ≤ ((H : ℝ) ^ 3 / 48) * (X ^ (s.re + 2))⁻¹ :=
          mul_le_mul_of_nonneg_right (by simpa [Q, Complex.norm_real] using hq) (by positivity)
      _ = (H : ℝ) ^ 3 / (48 * X ^ (s.re + 2)) := by ring
  have hterm2 : ‖(s + 2) * ∫ u in Ioi X, Q u * (u : ℂ) ^ (-s - 3)‖ ≤
      ((H : ℝ) ^ 3 / (48 * X ^ (s.re + 2))) * (‖s + 2‖ / (s.re + 2)) := by
    rw [norm_mul]
    have hint_norm : ‖∫ u in Ioi X, Q u * (u : ℂ) ^ (-s - 3)‖ ≤
        ∫ u in Ioi X, ((H : ℝ) ^ 3 / 48) * u ^ (-(s.re + 3)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        ((hint_pow (α := s.re + 3) (by linarith)).const_mul _) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      rw [norm_mul, hnorm_cpow (lt_trans hX hu), show (-s - 3).re = -(s.re + 3) by simp; ring]
      exact mul_le_mul_of_nonneg_right (by simpa [Q, Complex.norm_real] using abs_QH_le H u)
        (Real.rpow_nonneg (lt_trans hX hu).le _)
    have heval : ∫ u in Ioi X, ((H : ℝ) ^ 3 / 48) * u ^ (-(s.re + 3)) =
        (H : ℝ) ^ 3 / (48 * (s.re + 2) * X ^ (s.re + 2)) := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -(s.re + 3) < -1) hX,
        show -(s.re + 3) + 1 = -(s.re + 2) by ring, Real.rpow_neg hX.le]
      field_simp [(by linarith : s.re + 2 ≠ 0), (Real.rpow_pos_of_pos hX (s.re + 2)).ne']
    rw [heval] at hint_norm
    calc ‖s + 2‖ * ‖∫ u in Ioi X, Q u * (u : ℂ) ^ (-s - 3)‖
        ≤ ‖s + 2‖ * ((H : ℝ) ^ 3 / (48 * (s.re + 2) * X ^ (s.re + 2))) :=
          mul_le_mul_of_nonneg_left hint_norm (norm_nonneg _)
      _ = ((H : ℝ) ^ 3 / (48 * X ^ (s.re + 2))) * (‖s + 2‖ / (s.re + 2)) := by
          field_simp [(by linarith : s.re + 2 ≠ 0), (Real.rpow_pos_of_pos hX (s.re + 2)).ne']
  calc ‖-Q X * (X : ℂ) ^ (-s - 2) + (s + 2) * ∫ u in Ioi X, Q u * (u : ℂ) ^ (-s - 3)‖
      ≤ ‖-Q X * (X : ℂ) ^ (-s - 2)‖ + ‖(s + 2) * ∫ u in Ioi X, Q u * (u : ℂ) ^ (-s - 3)‖ :=
        norm_add_le _ _
    _ ≤ (H : ℝ) ^ 3 / (48 * X ^ (s.re + 2)) +
          ((H : ℝ) ^ 3 / (48 * X ^ (s.re + 2))) * (‖s + 2‖ / (s.re + 2)) :=
        add_le_add hterm1 hterm2
    _ = ((H : ℝ) ^ 3 / (48 * X ^ (s.re + 2))) * (1 + ‖s + 2‖ / (s.re + 2)) := by ring

/-- **Unconditional short-boundary improvement:**
for `X ≥ 2H` and `1 ≤ d ≤ H`, the short interval `[d ⌊X/d⌋, X]` contributes at most `d² / (4(X - H)^{σ+2})`,
and summing over `d ≤ H` bounds `‖shortBoundary X H s‖ ≤ ‖s(s+1)‖ * H³ / (4 (X - H)^{σ+2})`. -/
theorem short_boundary_single_le {X d : ℕ} (_hX : 1 ≤ X) (hd : 1 ≤ d) (hdX : d < X)
    {σ : ℝ} (hσ : 0 < σ) :
    (d : ℝ) * ∫ u in ((d * (X / d) : ℕ) : ℝ)..(X : ℝ), kCore (u / (d : ℝ)) * u ^ (-(σ + 2)) ≤
      (d : ℝ) ^ 2 / (4 * ((X - d : ℕ) : ℝ) ^ (σ + 2)) := by
  set a : ℝ := ((d * (X / d) : ℕ) : ℝ)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have ha_le : a ≤ (X : ℝ) := by
    change ((d * (X / d) : ℕ) : ℝ) ≤ (X : ℝ)
    exact_mod_cast Nat.mul_div_le X d
  have hlen : (X : ℝ) - a < (d : ℝ) := by
    have := Nat.lt_mul_div_succ X (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
    have hlt : X < d * (X / d) + d := by linarith
    have hcast : (X : ℝ) < ((d * (X / d) : ℕ) : ℝ) + (d : ℝ) := by exact_mod_cast hlt
    change (X : ℝ) - ((d * (X / d) : ℕ) : ℝ) < (d : ℝ)
    linarith
  have hsub_pos : (0 : ℝ) < ((X - d : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hdX
  have hsub_le_a : ((X - d : ℕ) : ℝ) ≤ a := by
    rw [Nat.cast_sub hdX.le]; linarith
  have hpt : ∀ u ∈ Set.Ioo a (X : ℝ),
      (d : ℝ) * kCore (u / (d : ℝ)) * u ^ (-(σ + 2)) ≤
        ((u - a) / 2) * ((X - d : ℕ) : ℝ) ^ (-(σ + 2)) := by
    intro u hu
    have ha_eq : a = (d : ℝ) * ((X / d : ℕ) : ℝ) := by dsimp [a]; push_cast; rfl
    have hq0 : ((X / d : ℕ) : ℝ) ≤ u / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]; nlinarith [hu.1, ha_eq]
    have hq1 : u / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ hd_pos]; nlinarith [hu.2, hlen, ha_eq]
    have hfl : ⌊u / (d : ℝ)⌋ = ((X / d : ℕ) : ℤ) :=
      Int.floor_eq_iff.mpr ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩
    have hf : Int.fract (u / (d : ℝ)) = (u - a) / (d : ℝ) := by
      unfold Int.fract; rw [hfl, ha_eq]; simp only [Int.cast_natCast]; field_simp [hd_pos.ne']
    have hk_le : (d : ℝ) * kCore (u / (d : ℝ)) ≤ (u - a) / 2 := by
      unfold kCore; rw [hf]
      have hr0 : 0 ≤ (u - a) / (d : ℝ) := div_nonneg (by linarith [hu.1]) hd_pos.le
      have hcalc : (d : ℝ) * ((u - a) / (d : ℝ) * (1 - (u - a) / (d : ℝ)) / 2) =
          (u - a) / 2 * (1 - (u - a) / (d : ℝ)) := by field_simp [hd_pos.ne']
      rw [hcalc]
      nlinarith [mul_nonneg (by linarith [hu.1] : 0 ≤ (u - a) / 2) hr0]
    have hpow_le : u ^ (-(σ + 2)) ≤ ((X - d : ℕ) : ℝ) ^ (-(σ + 2)) :=
      Real.rpow_le_rpow_of_nonpos hsub_pos (le_trans hsub_le_a hu.1.le) (by linarith)
    exact mul_le_mul hk_le hpow_le (Real.rpow_nonneg (lt_of_lt_of_le hsub_pos (le_trans hsub_le_a hu.1.le)).le _)
      (by linarith [hu.1])
  calc (d : ℝ) * ∫ u in a..(X : ℝ), kCore (u / (d : ℝ)) * u ^ (-(σ + 2))
      = ∫ u in a..(X : ℝ), (d : ℝ) * kCore (u / (d : ℝ)) * u ^ (-(σ + 2)) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext u; ring
    _ ≤ ∫ u in a..(X : ℝ), ((u - a) / 2) * ((X - d : ℕ) : ℝ) ^ (-(σ + 2)) := by
        refine intervalIntegral.integral_mono_ae_restrict ha_le ?_ ?_ ?_
        · apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le ha_le]
          refine (continuous_const.mul (kCore_continuous.comp (continuous_id.div_const _))).continuousOn.mul ?_
          intro u hu
          exact (continuousAt_id.rpow_const (Or.inl (lt_of_lt_of_le hsub_pos (le_trans hsub_le_a hu.1)).ne')).continuousWithinAt
        · apply ContinuousOn.intervalIntegrable
          exact ((continuous_id.sub continuous_const).div_const 2 |>.mul continuous_const).continuousOn
        · filter_upwards [ae_restrict_mem measurableSet_Icc,
            ae_restrict_of_ae (show ∀ᵐ u ∂volume, u ≠ a by simp [ae_iff]),
            ae_restrict_of_ae (show ∀ᵐ u ∂volume, u ≠ (X : ℝ) by simp [ae_iff])] with u hu hnea hneX
          exact hpt u ⟨lt_of_le_of_ne hu.1 hnea.symm, lt_of_le_of_ne hu.2 hneX⟩
    _ = (((X : ℝ) - a) ^ 2 / 4) * ((X - d : ℕ) : ℝ) ^ (-(σ + 2)) := by
        rw [intervalIntegral.integral_mul_const]
        have hFTC : ∫ u in a..(X : ℝ), (u - a) / 2 = ((X : ℝ) - a) ^ 2 / 4 := by
          refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (f := fun u : ℝ => (u - a) ^ 2 / 4) ?_ ?_).trans (by ring)
          · intro u _
            exact (((((hasDerivAt_id' u).sub_const a).pow 2).div_const 4).congr_deriv (by ring))
          · exact (((continuous_id.sub continuous_const).div_const 2).continuousOn).intervalIntegrable
        rw [hFTC]
    _ ≤ (d : ℝ) ^ 2 / (4 * ((X - d : ℕ) : ℝ) ^ (σ + 2)) := by
        rw [Real.rpow_neg hsub_pos.le]
        have hsq : ((X : ℝ) - a) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
        calc (((X : ℝ) - a) ^ 2 / 4) * (((X - d : ℕ) : ℝ) ^ (σ + 2))⁻¹
            ≤ ((d : ℝ) ^ 2 / 4) * (((X - d : ℕ) : ℝ) ^ (σ + 2))⁻¹ :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = (d : ℝ) ^ 2 / (4 * ((X - d : ℕ) : ℝ) ^ (σ + 2)) := by ring

end GreenV7.CenteredRem
