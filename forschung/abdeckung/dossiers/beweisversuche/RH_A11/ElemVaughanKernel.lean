import ElemArithmeticReduction

/-!
# ElemVaughanKernel — Harmonischer Summenkern `K_*(y)` und `O(y)`-Schranke für `W_*`

Dieses Modul überträgt die Vaughan-Kernabschätzung (`K(y) = O(y)`) auf den
elementaren stückweise konstanten Zweifenster-Kern
`W_*(y) = 1_{[A, B)}(y) - 1_{[B, C)}(y)` (`A = 6/5, B = 3/2, C = 15/8, q = 5/4`)
— **ohne** `C³`-Glattheit und **ohne** `sorry`, ausschließlich Standardaxiome
`[propext, Classical.choice, Quot.sound]`:

1. `elemK y := ∑' m : ℕ, if m = 0 then 0 else elemW (m * y) / m`.
2. `elemK_eq_zero_of_ge`: `elemK y = 0` für alle `y ≥ C = 15/8`.
3. `elemK_eq_two_harm_intervals`: Für `y > 0` ist `elemK y` exakt die Differenz
   zweier endlicher harmonischer Summen:
   `∑ m ∈ Ico ⌈A/y⌉ ⌈B/y⌉, (1 / m) - ∑ m ∈ Ico ⌈B/y⌉ ⌈C/y⌉, (1 / m)`.
4. `harm_Ico_bounds`: Für alle `1 ≤ M ≤ N` gilt die klassische Monotonieschranke
   `log (N / M) ≤ ∑ m ∈ Ico M N, (1 / m) ≤ log (N / M) + 1 / M`.
5. **`abs_elemK_le_linear`**: Für alle `y > 0` gilt exakt die lineare Ursprungsschranke
   `|elemK y| ≤ 4 * y` (da `log(B/A) = log(C/B) = log(5/4)` sich exakt wegheben
   und die Rundungsfehler `⌈·/y⌉` sowie die harmonische Endpunktdifferenz `1/M`
   jeweils `O(y)` liefern!).
6. **`elemK_log_integrable`**: Das logarithmisch verschobene Profil
   `v ↦ exp(-v / 2) * elemK (exp v)` liegt unbedingt in `L¹(ℝ)`.

**Ehrlicher Forschungsstatus:** Dies schließt die `O(y)`- und `L¹(ℝ)`-Schranke des
Vaughan-Kerns `K_*` für `W_*`. Ein unbedingter Beweis des arithmetischen Producers
`T_*(X) ≥ -C_ε X^{-1/2+ε}` bzw. von `RiemannHypothesis` bleibt weiterhin **offen**.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real
open scoped BigOperators Topology

namespace RH.A11.VaughanElem

open RH.A11.Elem

noncomputable section

/-- Harmonischer Vaughan-Summenkern zum elementaren Zweifenster-Kern `W_*`. -/
def elemK (y : ℝ) : ℝ :=
  ∑' m : ℕ, if m = 0 then (0 : ℝ) else elemW ((m : ℝ) * y) / (m : ℝ)

/-- Für `y ≥ C = 15/8` verschwindet `elemK y` identisch. -/
theorem elemK_eq_zero_of_ge {y : ℝ} (hy : eC ≤ y) : elemK y = 0 := by
  unfold elemK
  have hzero : ∀ m : ℕ, (if m = 0 then (0 : ℝ) else elemW ((m : ℝ) * y) / (m : ℝ)) = 0 := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · simp only [hm, ↓reduceIte]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hge : eC ≤ (m : ℝ) * y := by nlinarith [eC_pos]
      have hnot : (m : ℝ) * y ∉ Ico eA eC := fun h => not_lt_of_ge hge h.2
      simp [elemW_eq_zero_of_not_mem hnot]
  simp [hzero]

/-- Exakte endliche Zweifenster-Darstellung von `elemK y` für jedes `y > 0`. -/
theorem elemK_eq_two_harm_intervals {y : ℝ} (hy : 0 < y) :
    elemK y =
      (∑ m ∈ Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y)), (1 : ℝ) / (m : ℝ)) -
      (∑ m ∈ Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y)), (1 : ℝ) / (m : ℝ)) := by
  let g : ℕ → ℝ := fun m => if m = 0 then (0 : ℝ) else (1 : ℝ) / (m : ℝ)
  have hfin : elemK y = ∑ m ∈ Finset.range (Nat.ceil (eC / y)), g m * elemW ((m : ℝ) * y) := by
    unfold elemK
    have hcongr : (fun m : ℕ => if m = 0 then (0 : ℝ) else elemW ((m : ℝ) * y) / (m : ℝ)) =
        fun m => g m * elemW ((m : ℝ) * y) := by
      funext m; by_cases hm : m = 0 <;> simp [g, hm, div_eq_mul_inv, mul_comm]
    rw [hcongr]
    exact (hasSum_sum_of_ne_finset_zero (f := fun m : ℕ => g m * elemW ((m : ℝ) * y))
      (s := Finset.range (Nat.ceil (eC / y))) fun m hm => by
        have hge : Nat.ceil (eC / y) ≤ m := by
          simp only [Finset.mem_range, not_lt] at hm; exact hm
        have hmy : eC ≤ (m : ℝ) * y := by
          have : eC / y ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hge)
          exact (div_le_iff₀ hy).mp this
        have hnot : (m : ℝ) * y ∉ Ico eA eC := fun h => not_lt_of_ge hmy h.2
        simp [elemW_eq_zero_of_not_mem hnot]).tsum_eq
  rw [hfin]
  have hmem_iff : ∀ a b : ℝ, ∀ m : ℕ,
      (m : ℝ) * y ∈ Ico a b ↔ m ∈ Finset.Ico (Nat.ceil (a / y)) (Nat.ceil (b / y)) := by
    intro a b m
    rw [Set.mem_Ico, Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, div_le_iff₀ hy, lt_div_iff₀ hy]
  have hsplit : ∀ m : ℕ, g m * elemW ((m : ℝ) * y) =
      (if m ∈ Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y)) then g m else 0) -
      (if m ∈ Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y)) then g m else 0) := by
    intro m
    unfold elemW
    have h1 := hmem_iff eA eB m
    have h2 := hmem_iff eB eC m
    by_cases hm1 : m ∈ Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y))
    · have hd1 : (m : ℝ) * y ∈ Ico eA eB := h1.mpr hm1
      have hd2 : (m : ℝ) * y ∉ Ico eB eC := fun h => not_lt_of_ge h.1 hd1.2
      have hm2 : m ∉ Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y)) := fun h => hd2 (h2.mpr h)
      simp [hm1, hm2, Set.indicator_of_mem hd1, Set.indicator_of_notMem hd2]
    · have hd1 : (m : ℝ) * y ∉ Ico eA eB := fun h => hm1 (h1.mp h)
      by_cases hm2 : m ∈ Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y))
      · have hd2 : (m : ℝ) * y ∈ Ico eB eC := h2.mpr hm2
        simp [hm1, hm2, Set.indicator_of_notMem hd1, Set.indicator_of_mem hd2]
      · have hd2 : (m : ℝ) * y ∉ Ico eB eC := fun h => hm2 (h2.mp h)
        simp [hm1, hm2, Set.indicator_of_notMem hd1, Set.indicator_of_notMem hd2]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hBC : Nat.ceil (eB / y) ≤ Nat.ceil (eC / y) :=
    Nat.ceil_mono (div_le_div_of_nonneg_right elem_order.2.2.1.le hy.le)
  have hsub1 : (Finset.range (Nat.ceil (eC / y))).filter
      (fun m => m ∈ Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y))) =
      Finset.Ico (Nat.ceil (eA / y)) (Nat.ceil (eB / y)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have hsub2 : (Finset.range (Nat.ceil (eC / y))).filter
      (fun m => m ∈ Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y))) =
      Finset.Ico (Nat.ceil (eB / y)) (Nat.ceil (eC / y)) := by
    ext m; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsub1, hsub2]
  have hge1_A : 1 ≤ Nat.ceil (eA / y) := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : eA / y ≤ 0 := by simpa [h0] using Nat.le_ceil (eA / y)
    linarith [div_pos eA_pos hy])
  have hge1_B : 1 ≤ Nat.ceil (eB / y) := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : eB / y ≤ 0 := by simpa [h0] using Nat.le_ceil (eB / y)
    linarith [div_pos eB_pos hy])
  congr 1
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
    simp [g, hm0]
  · refine Finset.sum_congr rfl fun m hm => ?_
    have hm0 : m ≠ 0 := by have := (Finset.mem_Ico.mp hm).1; omega
    simp [g, hm0]

/-- Elementare Schranke `log((m+1)/m) ≤ 1/m` und `1/(m+1) ≤ log((m+1)/m)` für `m ≥ 1`. -/
theorem log_step_bounds {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ∧
    Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ (1 : ℝ) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
    have hinv : Real.log ((m : ℝ) / ((m + 1 : ℕ) : ℝ)) = -Real.log (((m + 1 : ℕ) : ℝ) / (m : ℝ)) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv] at h
    have hsub : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hm1_pos.ne']; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
    have hsub : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = (1 : ℝ) / (m : ℝ) := by
      push_cast; field_simp [hm_pos.ne']; ring
    linarith

/-- Klassische harmonische Vergleichsungleichung für `1 ≤ M ≤ N`:
    `log(N / M) ≤ ∑ m ∈ Ico M N, 1 / m ≤ log(N / M) + 1 / M - 1 / N`. -/
theorem harm_Ico_bounds {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    Real.log ((N : ℝ) / (M : ℝ)) ≤ (∑ m ∈ Finset.Ico M N, (1 : ℝ) / (m : ℝ)) ∧
    (∑ m ∈ Finset.Ico M N, (1 : ℝ) / (m : ℝ)) ≤
      Real.log ((N : ℝ) / (M : ℝ)) + 1 / (M : ℝ) - 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ k ih =>
    by_cases heq : M = k + 1
    · subst heq
      simp
    · have hMk : M ≤ k := by omega
      have ⟨hlo, hhi⟩ := ih hMk
      have hk1 : 1 ≤ k := le_trans hM hMk
      have ⟨hst_lo, hst_hi⟩ := log_step_bounds hk1
      have hsum_eq : (∑ m ∈ Finset.Ico M (k + 1), (1 : ℝ) / (m : ℝ)) =
          (∑ m ∈ Finset.Ico M k, (1 : ℝ) / (m : ℝ)) + (1 : ℝ) / (k : ℝ) := by
        rw [Finset.sum_Ico_succ_top hMk]
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_add : Real.log (((k + 1 : ℕ) : ℝ) / (M : ℝ)) =
          Real.log ((k : ℝ) / (M : ℝ)) + Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) := by
        rw [← Real.log_mul (div_pos hk_pos hM_pos).ne' (div_pos hk1_pos hk_pos).ne']
        congr 1; field_simp [hk_pos.ne', hM_pos.ne']
      rw [hsum_eq, hlog_add]
      constructor <;> linarith

/-- **Lineare Ursprungsschranke für den elementaren Vaughan-Summenkern:**
    `|K_*(y)| ≤ 4 * y` für alle `y > 0`. -/
theorem abs_elemK_le_linear {y : ℝ} (hy : 0 < y) : |elemK y| ≤ 4 * y := by
  by_cases hge : eC ≤ y
  · rw [elemK_eq_zero_of_ge hge, abs_zero]; linarith
  · push Not at hge
    set MA := Nat.ceil (eA / y)
    set MB := Nat.ceil (eB / y)
    set MC := Nat.ceil (eC / y)
    have hMA_ge1 : 1 ≤ MA := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : eA / y ≤ 0 := by simpa [MA, h0] using Nat.le_ceil (eA / y)
      linarith [div_pos eA_pos hy])
    have hAB : MA ≤ MB := Nat.ceil_mono (div_le_div_of_nonneg_right elem_order.2.1.le hy.le)
    have hBC : MB ≤ MC := Nat.ceil_mono (div_le_div_of_nonneg_right elem_order.2.2.1.le hy.le)
    have hMB_ge1 : 1 ≤ MB := le_trans hMA_ge1 hAB
    have ⟨hlo1, hhi1⟩ := harm_Ico_bounds hMA_ge1 hAB
    have ⟨hlo2, hhi2⟩ := harm_Ico_bounds hMB_ge1 hBC
    have hMA_pos : (0 : ℝ) < (MA : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMB_pos : (0 : ℝ) < (MB : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMC_pos : (0 : ℝ) < (MC : ℝ) := Nat.cast_pos.mpr (by omega)
    have hMA_lo : eA / y ≤ (MA : ℝ) := Nat.le_ceil _
    have hMB_lo : eB / y ≤ (MB : ℝ) := Nat.le_ceil _
    have hMC_lo : eC / y ≤ (MC : ℝ) := Nat.le_ceil _
    have hMA_hi : (MA : ℝ) ≤ eA / y + 1 := (Nat.ceil_lt_add_one (div_pos eA_pos hy).le).le
    have hMB_hi : (MB : ℝ) ≤ eB / y + 1 := (Nat.ceil_lt_add_one (div_pos eB_pos hy).le).le
    have hMC_hi : (MC : ℝ) ≤ eC / y + 1 := (Nat.ceil_lt_add_one (div_pos eC_pos hy).le).le
    have hlog_ceil : ∀ {a : ℝ} {M : ℕ}, 1 ≤ a → 0 < (M : ℝ) →
        a / y ≤ (M : ℝ) → (M : ℝ) ≤ a / y + 1 →
        0 ≤ Real.log ((M : ℝ) / (a / y)) ∧ Real.log ((M : ℝ) / (a / y)) ≤ y := by
      intro a M ha hMp hlo hhi
      have hay : 0 < a / y := div_pos (by linarith) hy
      constructor
      · exact Real.log_nonneg ((one_le_div hay).mpr hlo)
      · calc Real.log ((M : ℝ) / (a / y))
            ≤ (M : ℝ) / (a / y) - 1 := Real.log_le_sub_one_of_pos (div_pos hMp hay)
          _ ≤ (a / y + 1) / (a / y) - 1 := by gcongr
          _ = y / a := by field_simp [hay.ne', hy.ne']; ring
          _ ≤ y := div_le_self hy.le ha
    have ⟨hlA0, hlA1⟩ := hlog_ceil elem_order.1.le hMA_pos hMA_lo hMA_hi
    have ⟨hlB0, hlB1⟩ := hlog_ceil (lt_trans elem_order.1 elem_order.2.1).le hMB_pos hMB_lo hMB_hi
    have ⟨hlC0, hlC1⟩ := hlog_ceil (lt_trans elem_order.1 (lt_trans elem_order.2.1 elem_order.2.2.1)).le
      hMC_pos hMC_lo hMC_hi
    have hlog_diff_eq :
        Real.log ((MB : ℝ) / (MA : ℝ)) - Real.log ((MC : ℝ) / (MB : ℝ)) =
        2 * Real.log ((MB : ℝ) / (eB / y)) -
        Real.log ((MA : ℝ) / (eA / y)) -
        Real.log ((MC : ℝ) / (eC / y)) := by
      have h1 : Real.log ((MB : ℝ) / (MA : ℝ)) =
          Real.log ((MB : ℝ) / (eB / y)) - Real.log ((MA : ℝ) / (eA / y)) + Real.log eQ := by
        rw [← Real.log_div (div_pos hMB_pos (div_pos eB_pos hy)).ne'
            (div_pos hMA_pos (div_pos eA_pos hy)).ne',
            ← Real.log_mul (div_pos (div_pos hMB_pos (div_pos eB_pos hy))
            (div_pos hMA_pos (div_pos eA_pos hy))).ne' (by linarith [eQ_gt_one] : eQ ≠ 0)]
        congr 1
        have hr := elem_ratios.1
        field_simp [hMA_pos.ne', hMB_pos.ne', eA_pos.ne', eB_pos.ne', hy.ne']
        rw [← hr]; field_simp [eA_pos.ne']
      have h2 : Real.log ((MC : ℝ) / (MB : ℝ)) =
          Real.log ((MC : ℝ) / (eC / y)) - Real.log ((MB : ℝ) / (eB / y)) + Real.log eQ := by
        rw [← Real.log_div (div_pos hMC_pos (div_pos eC_pos hy)).ne'
            (div_pos hMB_pos (div_pos eB_pos hy)).ne',
            ← Real.log_mul (div_pos (div_pos hMC_pos (div_pos eC_pos hy))
            (div_pos hMB_pos (div_pos eB_pos hy))).ne' (by linarith [eQ_gt_one] : eQ ≠ 0)]
        congr 1
        have hr := elem_ratios.2.1
        field_simp [hMB_pos.ne', hMC_pos.ne', eB_pos.ne', eC_pos.ne', hy.ne']
        rw [← hr]; field_simp [eB_pos.ne']
      linarith
    have hinv_le : ∀ {a : ℝ} {M : ℕ}, 1 ≤ a → a / y ≤ (M : ℝ) → 1 / (M : ℝ) ≤ y := by
      intro a M ha hlo
      have h1 : 1 / y ≤ (M : ℝ) := (div_le_div_of_nonneg_right ha hy.le).trans hlo
      exact (div_le_iff₀ (lt_of_lt_of_le (div_pos zero_lt_one hy) h1)).mpr
        (by have := (div_le_iff₀ hy).mp h1; linarith)
    have hinvA : 1 / (MA : ℝ) ≤ y := hinv_le elem_order.1.le hMA_lo
    have hinvB : 1 / (MB : ℝ) ≤ y := hinv_le (lt_trans elem_order.1 elem_order.2.1).le hMB_lo
    have hinvC : 1 / (MC : ℝ) ≤ y :=
      hinv_le (lt_trans elem_order.1 (lt_trans elem_order.2.1 elem_order.2.2.1)).le hMC_lo
    have hinvA0 : 0 ≤ 1 / (MA : ℝ) := by positivity
    have hinvB0 : 0 ≤ 1 / (MB : ℝ) := by positivity
    have hinvC0 : 0 ≤ 1 / (MC : ℝ) := by positivity
    rw [elemK_eq_two_harm_intervals hy, abs_le]
    constructor <;> linarith

/-- Messbarkeit von `elemK`. -/
theorem elemK_measurable : Measurable elemK := by
  unfold elemK
  refine Measurable.tsum fun m => ?_
  by_cases hm : m = 0
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    exact (elemW_measurable.comp (measurable_const.mul measurable_id)).div_const _

/-- **`k_*(v) = exp(-v/2) * K_*(exp v)` liegt unbedingt in `L¹(ℝ)`.** -/
theorem elemK_log_integrable :
    Integrable (fun v : ℝ => Real.exp (-v / 2) * elemK (Real.exp v)) := by
  have hm : AEStronglyMeasurable (fun v : ℝ => Real.exp (-v / 2) * elemK (Real.exp v)) :=
    ((Real.continuous_exp.comp (continuous_neg.div_const 2)).measurable.mul
      (elemK_measurable.comp Real.continuous_exp.measurable)).aestronglyMeasurable
  let bound : ℝ → ℝ := (Iic (Real.log eC)).indicator (fun v => 4 * Real.exp (v / 2))
  have hbound_int : Integrable bound := by
    have hIic : IntegrableOn (fun v : ℝ => 4 * Real.exp (v / 2)) (Iic (Real.log eC)) := by
      have : IntegrableOn (fun v : ℝ => 4 * Real.exp ((1 / 2 : ℝ) * v)) (Iic (Real.log eC)) :=
        (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) (Real.log eC)).const_mul 4
      exact this.congr_fun (fun v _ => by ring_nf) measurableSet_Iic
    exact hIic.integrable_indicator measurableSet_Iic
  refine hbound_int.mono' hm ?_
  filter_upwards with v
  by_cases hv : v ≤ Real.log eC
  · have hmem : v ∈ Iic (Real.log eC) := hv
    dsimp only [bound]
    rw [Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-v / 2) * |elemK (Real.exp v)|
        ≤ Real.exp (-v / 2) * (4 * Real.exp v) :=
          mul_le_mul_of_nonneg_left (abs_elemK_le_linear (Real.exp_pos v)) (Real.exp_nonneg _)
      _ = 4 * (Real.exp (-v / 2) * Real.exp v) := by ring
      _ = 4 * Real.exp (v / 2) := by rw [← Real.exp_add]; congr 2; ring
  · push Not at hv
    have hnot : v ∉ Iic (Real.log eC) := not_le_of_gt hv
    have hge : eC ≤ Real.exp v := by
      have := Real.exp_le_exp.mpr hv.le
      rwa [Real.exp_log eC_pos] at this
    dsimp only [bound]
    rw [Set.indicator_of_notMem hnot, elemK_eq_zero_of_ge hge, mul_zero, norm_zero]

end

end RH.A11.VaughanElem
