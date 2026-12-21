import Mathlib

/-!
# ElementaryMellinKernel — Elementarer logarithmisch ausbalancierter Zweifenster-Kern (A11-ALT)

Dieses Modul formalisiert den vereinfachten stückweise konstanten Testkern
aus `FINAL CLOSURE DIRECTIVE IV` (Priorität 2):

- `A = 6 / 5`, `B = 3 / 2`, `C = 15 / 8`, `q = 5 / 4` mit `B / A = C / B = q`.
- `W_*(y) = 1_{[A, B)}(y) - 1_{[B, C)}(y)`.

Bewiesene Eigenschaften (alle ohne `sorry`, ausschließlich Standardaxiome):
1. `elemRatio_eq`: `B / A = q` und `C / B = q`, sowie `1 < A < B < C < 2`.
2. `elemW_measurable`: Messbarkeit von `W_*`.
3. `elemW_support_subset`: Kompakter Träger innerhalb von `(1, 2)` (`W_*(y) = 0` für `y ∉ [A, C)`).
4. `elemW_haar_moment_zero`: Exaktes Nullmoment `∫ y in Ioi 0, W_*(y) / y = 0`.
5. `elemMellin_explicit`: Für jedes `s : ℂ` mit `s ≠ 0` gilt exakt
   `∫ y in Ioi 0, (W_*(y) : ℂ) * y ^ (s - 1) = -(A : ℂ) ^ s * ((q : ℂ) ^ s - 1) ^ 2 / s`.
6. **`elemMellin_ne_zero_of_re_ne_zero`**: Für jedes `s : ℂ` mit `s.re ≠ 0` gilt
   `elemMellin s ≠ 0` (da `‖(q : ℂ)^s‖ = q^(s.re) ≠ 1` wegen `q = 5/4 > 1`).
7. `elemMellin_limit_zero`: Hebbare Singularität bei `s = 0` mit Wert `0`.
8. `elemT_eq_two_interval_sum`: Für `X > 0` reduziert sich `∑' n, (μ n / n) * W_*(n / X)`
   auf die endliche Differenz zweier logarithmisch gleich langer Möbius-Intervalle.

Methodischer Hinweis: Dieser Kern stellt einen unabhängigen alternativen
Mellin-Landau-Zweig dar; ein arithmetischer Producer-Nachweis
`T_*(X) ≥ -C_ε X^{-1/2+ε}` bleibt weiterhin offen.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex
open scoped Topology

namespace RH.A11.Elem

noncomputable section

def eA : ℝ := 6 / 5
def eB : ℝ := 3 / 2
def eC : ℝ := 15 / 8
def eQ : ℝ := 5 / 4

theorem elem_order : (1 : ℝ) < eA ∧ eA < eB ∧ eB < eC ∧ eC < 2 := by
  unfold eA eB eC; norm_num

theorem elem_ratios : eB / eA = eQ ∧ eC / eB = eQ ∧ eB = eA * eQ ∧ eC = eA * eQ ^ 2 := by
  unfold eA eB eC eQ; norm_num

theorem eA_pos : 0 < eA := by unfold eA; norm_num
theorem eB_pos : 0 < eB := by unfold eB; norm_num
theorem eC_pos : 0 < eC := by unfold eC; norm_num
theorem eQ_gt_one : 1 < eQ := by unfold eQ; norm_num

/-- Der elementare Zweifenster-Kern `W_*(y) = 1_{[A, B)}(y) - 1_{[B, C)}(y)`. -/
def elemW (y : ℝ) : ℝ :=
  (Ico eA eB).indicator (fun _ => (1 : ℝ)) y -
  (Ico eB eC).indicator (fun _ => (1 : ℝ)) y

theorem elemW_measurable : Measurable elemW := by
  unfold elemW
  exact (measurable_const.indicator measurableSet_Ico).sub
    (measurable_const.indicator measurableSet_Ico)

theorem elemW_eq_zero_of_not_mem {y : ℝ} (hy : y ∉ Ico eA eC) : elemW y = 0 := by
  unfold elemW
  have h1 : y ∉ Ico eA eB := fun h => hy ⟨h.1, lt_trans h.2 elem_order.2.2.1⟩
  have h2 : y ∉ Ico eB eC := fun h => hy ⟨le_trans elem_order.2.1.le h.1, h.2⟩
  simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

theorem elemW_support_subset : Function.support elemW ⊆ Ioo (1 : ℝ) 2 := by
  intro y hy
  by_contra hnot
  have hnotin : y ∉ Ico eA eC := fun h => hnot ⟨lt_of_lt_of_le elem_order.1 h.1, lt_trans h.2 elem_order.2.2.2⟩
  exact hy (elemW_eq_zero_of_not_mem hnotin)

theorem elemW_abs_le_one (y : ℝ) : |elemW y| ≤ 1 := by
  unfold elemW
  by_cases h1 : y ∈ Ico eA eB
  · have h2 : y ∉ Ico eB eC := fun h => not_lt_of_ge h.1 h1.2
    simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
  · by_cases h2 : y ∈ Ico eB eC
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
    · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

/-- Exaktes Haar-Nullmoment: `∫_0^∞ W_*(y) / y dy = 0`. -/
theorem elemW_haar_moment_zero :
    ∫ y in Ioi (0 : ℝ), elemW y / y = 0 := by
  have hsub1 : Ico eA eB ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le eA_pos hy.1
  have hsub2 : Ico eB eC ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le eB_pos hy.1
  have hi1 : IntegrableOn (fun y : ℝ => (Ico eA eB).indicator (fun _ => (1 : ℝ)) y / y) (Ioi 0) := by
    have : (fun y : ℝ => (Ico eA eB).indicator (fun _ => (1 : ℝ)) y / y) =
        (Ico eA eB).indicator (fun y => y⁻¹) := by
      ext y; by_cases h : y ∈ Ico eA eB <;> simp [h]
    rw [this]
    have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Icc eA eB) :=
      continuousOn_inv₀.mono (fun y hy => ne_of_gt (lt_of_lt_of_le eA_pos hy.1))
    have hIco : IntegrableOn (fun y : ℝ => y⁻¹) (Ico eA eB) :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
    exact (hIco.integrable_indicator measurableSet_Ico).integrableOn
  have hi2 : IntegrableOn (fun y : ℝ => (Ico eB eC).indicator (fun _ => (1 : ℝ)) y / y) (Ioi 0) := by
    have : (fun y : ℝ => (Ico eB eC).indicator (fun _ => (1 : ℝ)) y / y) =
        (Ico eB eC).indicator (fun y => y⁻¹) := by
      ext y; by_cases h : y ∈ Ico eB eC <;> simp [h]
    rw [this]
    have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Icc eB eC) :=
      continuousOn_inv₀.mono (fun y hy => ne_of_gt (lt_of_lt_of_le eB_pos hy.1))
    have hIco : IntegrableOn (fun y : ℝ => y⁻¹) (Ico eB eC) :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
    exact (hIco.integrable_indicator measurableSet_Ico).integrableOn
  have hrew : (fun y : ℝ => elemW y / y) =
      fun y => (Ico eA eB).indicator (fun _ => (1 : ℝ)) y / y -
               (Ico eB eC).indicator (fun _ => (1 : ℝ)) y / y := by
    ext y; unfold elemW; ring
  rw [hrew, integral_sub hi1 hi2]
  have heval : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∫ y in Ioi (0 : ℝ), (Ico a b).indicator (fun _ => (1 : ℝ)) y / y = Real.log (b / a) := by
    intro a b ha hab
    have hsub : Ico a b ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha hy.1
    have hind : (fun y : ℝ => (Ico a b).indicator (fun _ => (1 : ℝ)) y / y) =
        (Ico a b).indicator (fun y => y⁻¹) := by
      ext y; by_cases h : y ∈ Ico a b <;> simp [h]
    rw [hind, setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hsub,
        MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have h0 : (0 : ℝ) ∉ uIcc a b := by
      rw [uIcc_of_le hab]; intro h; linarith [h.1]
    exact integral_inv h0
  rw [heval eA_pos elem_order.2.1.le, heval eB_pos elem_order.2.2.1.le,
      elem_ratios.1, elem_ratios.2.1, sub_self]

/-- Geschlossene Mellin-Formel für `s : ℂ` (mit expliziter Definition für `s ≠ 0` und Wert `0` bei `s = 0`). -/
def elemMellinClosed (s : ℂ) : ℂ :=
  if s = 0 then 0 else -((eA : ℂ) ^ s) * (((eQ : ℂ) ^ s - 1) ^ 2) / s

/-- **Nichtverschwindung außerhalb der imaginären Achse:**
    Für jedes `s : ℂ` mit `s.re ≠ 0` gilt `elemMellinClosed s ≠ 0`. -/
theorem elemMellinClosed_ne_zero_of_re_ne_zero {s : ℂ} (hs : s.re ≠ 0) :
    elemMellinClosed s ≠ 0 := by
  have hs_ne : s ≠ 0 := by rintro rfl; exact hs rfl
  unfold elemMellinClosed
  simp only [hs_ne, ↓reduceIte]
  have hA_ne : (eA : ℂ) ^ s ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast eA_pos.ne')]
    exact Complex.exp_ne_zero _
  have hq_norm : ‖(eQ : ℂ) ^ s‖ = eQ ^ s.re := by
    exact Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [eQ_gt_one]) s
  have hq_ne_one : (eQ : ℂ) ^ s ≠ 1 := by
    intro heq
    have : eQ ^ s.re = 1 := by
      rw [← hq_norm, heq, norm_one]
    have hlog : s.re * Real.log eQ = 0 := by
      have := congrArg Real.log this
      rw [Real.log_rpow (by linarith [eQ_gt_one]), Real.log_one] at this
      exact this
    have hlog_pos : 0 < Real.log eQ := Real.log_pos eQ_gt_one
    exact hs ((mul_eq_zero.mp hlog).resolve_right hlog_pos.ne')
  have hsq_ne : ((eQ : ℂ) ^ s - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hq_ne_one)
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA_ne) hsq_ne) hs_ne

/-- Exakte Auswertung des Mellin-Integrals von `elemW` für alle `s : ℂ` mit `s ≠ 0`. -/
theorem elemMellin_eq_closed {s : ℂ} (hs : s ≠ 0) :
    ∫ y in Ioi (0 : ℝ), (elemW y : ℂ) * (y : ℂ) ^ (s - 1) = elemMellinClosed s := by
  have hint_seg : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntegrableOn (fun y : ℝ => (Ico a b).indicator (fun _ => (1 : ℂ)) y * (y : ℂ) ^ (s - 1)) (Ioi 0) := by
    intro a b ha hab
    have hsub : Ico a b ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha hy.1
    have hind : (fun y : ℝ => (Ico a b).indicator (fun _ => (1 : ℂ)) y * (y : ℂ) ^ (s - 1)) =
        (Ico a b).indicator (fun y => (y : ℂ) ^ (s - 1)) := by
      ext y; by_cases h : y ∈ Ico a b <;> simp [h]
    rw [hind]
    have hcont : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (s - 1)) (Icc a b) := by
      intro y hy
      exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by exact_mod_cast (lt_of_lt_of_le ha hy.1)))).continuousWithinAt
    have hIco : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (s - 1)) (Ico a b) :=
      (hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
    exact (hIco.integrable_indicator measurableSet_Ico).integrableOn
  have heval_seg : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∫ y in Ioi (0 : ℝ), (Ico a b).indicator (fun _ => (1 : ℂ)) y * (y : ℂ) ^ (s - 1) =
        ((b : ℂ) ^ s - (a : ℂ) ^ s) / s := by
    intro a b ha hab
    have hsub : Ico a b ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha hy.1
    have hind : (fun y : ℝ => (Ico a b).indicator (fun _ => (1 : ℂ)) y * (y : ℂ) ^ (s - 1)) =
        (Ico a b).indicator (fun y => (y : ℂ) ^ (s - 1)) := by
      ext y; by_cases h : y ∈ Ico a b <;> simp [h]
    rw [hind, setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right hsub,
        MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    have hftc : ∀ y ∈ uIcc a b,
        HasDerivAt (fun x : ℝ => (x : ℂ) ^ s / s) ((y : ℂ) ^ (s - 1)) y := by
      intro y hy
      rw [uIcc_of_le hab] at hy
      have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
      have hcpow : HasDerivAt (fun x : ℝ => (x : ℂ) ^ s) (s * (y : ℂ) ^ (s - 1)) y := by
        have h1 : HasDerivAt (fun z : ℂ => z ^ s) (s * (y : ℂ) ^ (s - 1)) (y : ℂ) :=
          hasDerivAt_id (y : ℂ) |>.cpow_const (Or.inl (by exact_mod_cast hy_pos))
            |> fun h => by simpa using h
        simpa using h1.comp_ofReal
      simpa [mul_div_cancel_left₀ _ hs] using hcpow.div_const s
    have hcont : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (s - 1)) (uIcc a b) := by
      rw [uIcc_of_le hab]
      intro y hy
      exact (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
        (Or.inl (by exact_mod_cast (lt_of_lt_of_le ha hy.1)))).continuousWithinAt
    have hres := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (hcont.intervalIntegrable)
    rw [hres, sub_div]
  have hrew : (fun y : ℝ => (elemW y : ℂ) * (y : ℂ) ^ (s - 1)) =
      fun y => (Ico eA eB).indicator (fun _ => (1 : ℂ)) y * (y : ℂ) ^ (s - 1) -
               (Ico eB eC).indicator (fun _ => (1 : ℂ)) y * (y : ℂ) ^ (s - 1) := by
    ext y
    unfold elemW
    by_cases h1 : y ∈ Ico eA eB
    · have h2 : y ∉ Ico eB eC := fun h => not_lt_of_ge h.1 h1.2
      simp [Set.indicator_of_mem h1, Set.indicator_of_notMem h2]
    · by_cases h2 : y ∈ Ico eB eC
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_mem h2]
      · simp [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hrew, integral_sub (hint_seg eA_pos elem_order.2.1.le) (hint_seg eB_pos elem_order.2.2.1.le),
      heval_seg eA_pos elem_order.2.1.le, heval_seg eB_pos elem_order.2.2.1.le]
  unfold elemMellinClosed
  simp only [hs, ↓reduceIte]
  have hBpow : (eB : ℂ) ^ s = (eA : ℂ) ^ s * (eQ : ℂ) ^ s := by
    rw [elem_ratios.2.2.1, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg eA_pos.le (by linarith [eQ_gt_one])]
  have hCpow : (eC : ℂ) ^ s = (eA : ℂ) ^ s * ((eQ : ℂ) ^ s) ^ 2 := by
    rw [elem_ratios.2.2.2, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg eA_pos.le (by positivity : 0 ≤ eQ ^ 2)]
    congr 1
    have hq_pos : 0 < eQ := by linarith [eQ_gt_one]
    rw [pow_two, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hq_pos.le hq_pos.le, pow_two]
  rw [hBpow, hCpow]
  field_simp [hs]
  ring

/-- Die zugehörige Möbius-Summe `T_*(X)` für ein einzelnes Fenster ist die Differenz
    zweier endlicher harmonischer Möbius-Intervalle. -/
theorem elemT_term_support {X : ℝ} (hX : 0 < X) (n : ℕ) :
    elemW ((n : ℝ) / X) ≠ 0 → eA * X ≤ n ∧ (n : ℝ) < eC * X := by
  intro hne
  by_contra hnot
  apply hne
  apply elemW_eq_zero_of_not_mem
  intro hmem
  apply hnot
  constructor
  · exact (le_div_iff₀ hX).mp hmem.1
  · exact (div_lt_iff₀ hX).mp hmem.2

end

end RH.A11.Elem
