import B19TwoThirdSectorClosure
import B19NegativeElemTClosure

/-! B19.28 is equivalent to NegativeElemTBudget. Both remain open.
Research: Carmen Casu and Lino Casu. AI-assisted formalization. ACSL v1.4. -/
open CasuCasu.B19DyadicVaughan CasuCasu.B19TwoThirdSectorClosure
open CasuCasu.B19NegativeElemTClosure CasuCasu.B16NegativeBoundaryClosure
open RH.A11.Dirichlet

namespace CasuCasu.B19BudgetBridge
noncomputable section

def midHigh (Y X : ℝ) : ℝ :=
  b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X +
  b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X

def A (Y : ℝ) := ∫ X in Y..2*Y, max 0 (-elemT X)
def B (Y : ℝ) := ∫ X in Y..2*Y, max 0 (midHigh Y X)
def MidHighBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 4 ≤ Y →
    B Y ≤ C * Y ^ (1 / 2 + ε)

theorem split_at_three_quarters {Y : ℝ} (h : 4 ≤ Y) (X : ℝ) :
    b19V (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) X = midHigh Y X := by
  have h1 : 1 ≤ Y := by linarith
  apply b19V_decomp_mid_high
  · exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num))
  · have hs : 2 ≤ Real.sqrt Y := by
      exact (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
    have ht : Real.sqrt Y + 1 ≤ Real.sqrt (2 * PTATGKernelAndHybridBridge.eC * Y) := by
      unfold PTATGKernelAndHybridBridge.eC
      apply Real.le_sqrt_of_sq_le
      nlinarith [Real.sq_sqrt (show 0 ≤ Y by linarith)]
    have hu : Real.sqrt Y ≤ (dyadicCutoff Y : ℝ) := by
      unfold dyadicCutoff
      linarith [Nat.lt_floor_add_one (Real.sqrt (2 * PTATGKernelAndHybridBridge.eC * Y))]
    have hv : Y ^ ((3 : ℝ)/4) ≤ Y :=
      (Real.rpow_le_rpow_of_exponent_le h1 (by norm_num : (3 : ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one Y)
    have hw : Y ≤ (dyadicCutoff Y : ℝ)^2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ Y by linarith)]
    exact_mod_cast (Nat.floor_le (Real.rpow_nonneg (show 0 ≤ Y by linarith) ((3 : ℝ)/4))).trans (hv.trans hw)

theorem small_interval {Y : ℝ} (h : 1 ≤ Y) (h4 : Y ≤ 4) :
    A Y ≤ (1 + Real.log (25 / 16)) * 4 := by
  have hp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 25 / 16)
  unfold A
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1 + Real.log (25/16)) ?_).trans ?_
  · intro X _
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (by linarith) ((neg_le_abs _).trans (abs_elemT_le X))
  · rw [abs_of_nonneg (by linarith : 0 ≤ 2*Y-Y)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

-- Reuse the private logarithm estimate of B19NegativeElemTClosure, lines 929–957.
private lemma sqrt_mul_one_add_log_pow_four_le {ε : ℝ} (hε : 0 < ε) {Y : ℝ} (hY : 1 ≤ Y) :
    Real.sqrt Y * (1 + Real.log Y) ^ 4 ≤ (1 + 4 / ε) ^ 4 * Y ^ (1 / 2 + ε) := by
  have hY_pos : 0 < Y := by linarith
  set δ : ℝ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hlog_nn : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hlog_le : Real.log Y ≤ (1 / δ) * Y ^ δ := by
    have h1 : Real.log (Y ^ δ) ≤ Y ^ δ := by
      linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hY_pos δ)]
    rw [Real.log_rpow hY_pos] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hδ]
    linarith
  have h1_le : (1 : ℝ) ≤ Y ^ δ := Real.one_le_rpow hY hδ.le
  have hbase : 1 + Real.log Y ≤ (1 + 4 / ε) * Y ^ δ := by
    have hinv : 1 / δ = 4 / ε := by dsimp [δ]; field_simp [hε.ne']
    rw [hinv] at hlog_le
    linarith
  have hpow4 : (1 + Real.log Y) ^ 4 ≤ (1 + 4 / ε) ^ 4 * Y ^ ε := by
    have h := pow_le_pow_left₀ (by linarith) hbase 4
    rw [mul_pow, ← Real.rpow_natCast (Y ^ δ) 4, ← Real.rpow_mul hY_pos.le,
        show δ * ((4 : ℕ) : ℝ) = ε by dsimp [δ]; ring] at h
    exact h
  calc Real.sqrt Y * (1 + Real.log Y) ^ 4
      ≤ Real.sqrt Y * ((1 + 4 / ε) ^ 4 * Y ^ ε) :=
        mul_le_mul_of_nonneg_left hpow4 (Real.sqrt_nonneg Y)
    _ = (1 + 4 / ε) ^ 4 * (Y ^ ((1 : ℝ) / 2) * Y ^ ε) := by
        rw [Real.sqrt_eq_rpow]; ring
    _ = (1 + 4 / ε) ^ 4 * Y ^ (1 / 2 + ε) := by
        rw [← Real.rpow_add hY_pos]

theorem error_budget (ε : ℝ) (he : 0 < ε) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ Y : ℝ, 4 ≤ Y → |A Y - B Y| ≤ D * Y ^ (1/2 + ε) := by
  obtain ⟨K,hK,hr⟩ := b19_pos_part_reduction
  refine ⟨K * (1 + 4/ε)^4, by positivity, fun Y hY => ?_⟩
  have r := hr Y hY
  simp only [split_at_three_quarters hY] at r
  unfold A B
  refine r.trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sqrt_mul_one_add_log_pow_four_le he (by linarith)) hK.le

theorem budget_iff : MidHighBudget ↔ NegativeElemTBudget := by
  constructor
  · intro hb ε he
    obtain ⟨C,hC,hb'⟩ := hb ε he
    obtain ⟨D,hD,hd⟩ := error_budget ε he
    have hp := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 25 / 16)
    refine ⟨max (C+D) ((1 + Real.log (25/16))*4), le_max_of_le_left (by linarith), fun Y hY => ?_⟩
    change A Y ≤ _
    rcases le_total 4 Y with h|h
    · refine le_trans (b := (C+D)*Y^(1/2+ε)) ?_ (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
      linarith [(abs_le.mp (hd Y h)).2, hb' Y h]
    · exact (small_interval hY h).trans (le_mul_of_one_le_right
        (show 0 ≤ (1 + Real.log (25/16))*4 by linarith)
        (Real.one_le_rpow hY (by positivity)) |>.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by linarith) _)))
  · intro ha ε he
    obtain ⟨C,hC,ha'⟩ := ha ε he
    obtain ⟨D,hD,hd⟩ := error_budget ε he
    refine ⟨C+D, by linarith, fun Y h => ?_⟩
    have hh : A Y ≤ C * Y ^ (1/2+ε) := ha' Y (by linarith)
    linarith [(abs_le.mp (hd Y h)).1]

theorem rh_of_mid_high (h : MidHighBudget) : RiemannHypothesis :=
  rh_of_negative_elemT_budget (budget_iff.mp h)

/-! ### One-way mid/high decomposition of the open budget (non-circular refinement)

`MidHighBudget` (B19.28) is open. `MidBandBudget` and `HighBandBudget` below are open as well.
Only the **one-way** implication `MidBandBudget → HighBandBudget → MidHighBudget` is proved.
The converse is not claimed (pointwise `max 0 u ≤ max 0 (u + v)` fails when `v < 0`). The theorem
is conditional on both sub-budgets: it proves neither of them and does not prove `MidHighBudget`
unconditionally; it only decomposes the open target into two smaller open targets. -/

open MeasureTheory
open CasuCasu.B15ProductCompression CasuCasu.B19SawtoothKernel
open PTATGCoupledPairAndPlateaus PTATGKernelAndHybridBridge

/-- Open sub-target: dyadic `Y^(1/2+ε)` positive-part budget for the **mid** band alone. -/
def MidBandBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 4 ≤ Y →
    (∫ X in Y..2*Y, max 0 (b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X)) ≤
      C * Y ^ (1 / 2 + ε)

/-- Open sub-target: dyadic `Y^(1/2+ε)` positive-part budget for the **high** band alone. -/
def HighBandBudget : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 4 ≤ Y →
    (∫ X in Y..2*Y, max 0 (b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X)) ≤
      C * Y ^ (1 / 2 + ε)

/-- Pointwise `max 0 (u + v) ≤ max 0 u + max 0 v`. -/
private lemma max_zero_add_le (u v : ℝ) : max 0 (u + v) ≤ max 0 u + max 0 v := by
  by_cases h : 0 ≤ u + v
  · rw [max_eq_right h]
    exact add_le_add (le_max_right _ _) (le_max_right _ _)
  · rw [max_eq_left (by linarith : u + v ≤ 0)]
    exact add_nonneg (le_max_left _ _) (le_max_left _ _)

/-- Measurability of a finite compressed Vaughan sum `X ↦ ∑_{n∈S} (c_H(n)/n) · K_*(n/X)`. -/
private lemma measurable_vaughanSum {Y : ℝ} (S : Finset ℕ) :
    Measurable (fun X => ∑ n ∈ S, (vaughanCoeff (dyadicCutoff Y) n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)) :=
  Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (elemKStar_measurable.comp (measurable_const.div measurable_id))

/-- Interval integrability on `[Y, 2Y]` of a finite compressed Vaughan sum.
Pattern of `b19_pos_part_reduction` (`B19TwoThirdSectorClosure.lean:2090-2114`). -/
private lemma intervalIntegrable_vaughanSum {Y : ℝ} (hY_pos : 0 < Y) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) :
    IntervalIntegrable (fun X => ∑ n ∈ S, (vaughanCoeff (dyadicCutoff Y) n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X))
      volume Y (2 * Y) := by
  have hY_le : Y ≤ 2 * Y := by linarith
  let M : ℝ := ∑ n ∈ S, (n.divisors.card : ℝ) * (3 / (2 * Y))
  refine (intervalIntegrable_const (c := M)).mono_fun (measurable_vaughanSum S).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with X hX
  rw [Set.uIoc_of_le hY_le] at hX
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hS n hn
  have hX_pos : 0 < X := lt_trans hY_pos hX.1
  rw [abs_mul, abs_div, abs_of_pos hn_pos]
  calc |(vaughanCoeff (dyadicCutoff Y) n : ℝ)| / (n : ℝ) * |elemKStar ((n : ℝ) / X)|
      ≤ (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X)) :=
        mul_le_mul (div_le_div_of_nonneg_right (vaughanCoeff_abs_le_divisors (dyadicCutoff Y) n) hn_pos.le)
          (elemKStar_abs_le_three_halves_mul (div_pos hn_pos hX_pos)) (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hn_pos.le)
    _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by
          have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
          calc (n.divisors.card : ℝ) / (n : ℝ) * ((3 / 2) * ((n : ℝ) / X))
              = (n.divisors.card : ℝ) * ((n : ℝ) / (n : ℝ)) * (3 / (2 * X)) := by ring
            _ = (n.divisors.card : ℝ) * (3 / (2 * X)) := by rw [div_self hn_ne, mul_one]
    _ ≤ (n.divisors.card : ℝ) * (3 / (2 * Y)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (mul_pos (by norm_num) hY_pos) (by linarith [hX.1])) (Nat.cast_nonneg _)

/-- Interval integrability on `[Y, 2Y]` of the positive part of a finite compressed Vaughan sum. -/
private lemma intervalIntegrable_max_zero_vaughanSum {Y : ℝ} (hY_pos : 0 < Y) (S : Finset ℕ) (hS : ∀ n ∈ S, 1 ≤ n) :
    IntervalIntegrable (fun X => max 0 (∑ n ∈ S, (vaughanCoeff (dyadicCutoff Y) n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)))
      volume Y (2 * Y) :=
  (intervalIntegrable_vaughanSum hY_pos S hS).norm.mono_fun
    (measurable_const.max (measurable_vaughanSum S)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun X => by
      dsimp only
      rw [Real.norm_eq_abs, norm_norm, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by
        linarith [le_max_left 0 (∑ n ∈ S, (vaughanCoeff (dyadicCutoff Y) n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X)),
          abs_nonneg (∑ n ∈ S, (vaughanCoeff (dyadicCutoff Y) n : ℝ) / (n : ℝ) * elemKStar ((n : ℝ) / X))],
        max_le (abs_nonneg _) (le_abs_self _)⟩)

/-- **One-way conditional refinement.** Separate dyadic positive-part budgets for the mid
and high bands imply `MidHighBudget`, with constant `C₁ + C₂`. Both sub-budgets are explicit
hypotheses and remain open; the theorem proves neither of them, and the converse is not claimed. -/
theorem midHighBudget_of_mid_and_high (hM : MidBandBudget) (hH : HighBandBudget) : MidHighBudget := by
  intro ε he
  obtain ⟨C₁, hC₁, hMbd⟩ := hM ε he
  obtain ⟨C₂, hC₂, hHbd⟩ := hH ε he
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun Y hY => ?_⟩
  have hY_pos : 0 < Y := by linarith
  have hY_le : Y ≤ 2 * Y := by linarith
  have hSmid : ∀ n ∈ Finset.Ioc (Nat.floor (Y ^ ((2 : ℝ)/3))) (Nat.floor (Y ^ ((3 : ℝ)/4))), 1 ≤ n :=
    fun _ hn => Nat.one_le_iff_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
  have hShigh : ∀ n ∈ Finset.Ioc (Nat.floor (Y ^ ((3 : ℝ)/4))) ((dyadicCutoff Y) ^ 2), 1 ≤ n :=
    fun _ hn => Nat.one_le_iff_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
  have hIntMid : IntervalIntegrable (fun X => b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X) volume Y (2 * Y) := by
    unfold b19V_mid
    exact intervalIntegrable_vaughanSum hY_pos _ hSmid
  have hIntHigh : IntervalIntegrable (fun X => b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X) volume Y (2 * Y) := by
    unfold b19V_high
    exact intervalIntegrable_vaughanSum hY_pos _ hShigh
  have hmeasMid : Measurable (fun X => b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X) := by
    unfold b19V_mid
    exact measurable_vaughanSum _
  have hmeasHigh : Measurable (fun X => b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X) := by
    unfold b19V_high
    exact measurable_vaughanSum _
  have hImaxMid : IntervalIntegrable (fun X => max 0 (b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X)) volume Y (2 * Y) := by
    unfold b19V_mid
    exact intervalIntegrable_max_zero_vaughanSum hY_pos _ hSmid
  have hImaxHigh : IntervalIntegrable (fun X => max 0 (b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X)) volume Y (2 * Y) := by
    unfold b19V_high
    exact intervalIntegrable_max_zero_vaughanSum hY_pos _ hShigh
  have hImaxAdd : IntervalIntegrable (fun X => max 0 (b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X) +
      max 0 (b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X)) volume Y (2 * Y) :=
    hImaxMid.add hImaxHigh
  have hImaxSum : IntervalIntegrable (fun X => max 0 (b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X +
      b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X)) volume Y (2 * Y) :=
    (hIntMid.add hIntHigh).norm.mono_fun
      (measurable_const.max (hmeasMid.add hmeasHigh)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun X => by
        dsimp only
        rw [Real.norm_eq_abs, norm_norm, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by
          linarith [le_max_left 0 (b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X +
            b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X),
            abs_nonneg (b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X +
              b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X)],
          max_le (abs_nonneg _) (le_abs_self _)⟩)
  calc
    B Y = ∫ X in Y..2*Y, max 0 (b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X +
      b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X) := rfl
    _ ≤ ∫ X in Y..2*Y, (max 0 (b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X) +
      max 0 (b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X)) :=
      intervalIntegral.integral_mono_on hY_le hImaxSum hImaxAdd (fun X _ => max_zero_add_le _ _)
    _ = (∫ X in Y..2*Y, max 0 (b19V_mid (dyadicCutoff Y) (Y ^ ((2 : ℝ)/3)) (Y ^ ((3 : ℝ)/4)) X)) +
      (∫ X in Y..2*Y, max 0 (b19V_high (dyadicCutoff Y) (Y ^ ((3 : ℝ)/4)) X)) :=
      intervalIntegral.integral_add hImaxMid hImaxHigh
    _ ≤ C₁ * Y ^ (1 / 2 + ε) + C₂ * Y ^ (1 / 2 + ε) :=
      add_le_add (hMbd Y hY) (hHbd Y hY)
    _ = (C₁ + C₂) * Y ^ (1 / 2 + ε) := by ring

end
end CasuCasu.B19BudgetBridge
