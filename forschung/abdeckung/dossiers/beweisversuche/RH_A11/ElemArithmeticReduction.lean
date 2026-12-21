import A11DirectClosure

/-!
# ElemArithmeticReduction — Exakte endliche Möbius-Intervallreduktion für `elemT`

Dieses Modul verbindet den analytisch geschlossenen Consumer `A11-DIRECT`
(`A11DirectClosure.riemannHypothesis_of_elem_producer`) direkt mit der
klassischen gewichteten Mertens-Summe `M₁(N) = ∑ n ∈ Finset.range N, μ(n) / n`
(ohne `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`):

1. `mertensHarm N`: Gewichtete Mertens-Summe `∑ n ∈ Finset.range N, (μ(n) : ℝ) / n`
   (der `n = 0`-Term ist `0` wegen `0⁻¹ = 0`).
2. `elemT_eq_finset_two_intervals`: Für jedes `X > 0` reduziert sich die unendliche
   Reihe `elemT X` exakt auf die Differenz zweier endlicher Möbius-Intervalle
   `[⌈A·X⌉, ⌈B·X⌉)` und `[⌈B·X⌉, ⌈C·X⌉)`.
3. **`elemT_eq_second_diff_mertensHarm`**: Für jedes `X > 0` gilt exakt
   `elemT X = 2 * mertensHarm ⌈B·X⌉ - mertensHarm ⌈A·X⌉ - mertensHarm ⌈C·X⌉`.
4. `elemT_producer_of_mertensHarm_bound`: Jede beidseitige Schranke
   `|mertensHarm N| ≤ C * N^a` (`N ≥ 1`, `-1/2 < a < 0`) impliziert unmittelbar
   den einseitigen Producer `-C' * X^a ≤ elemT X` (`X ≥ 1`).
5. **`riemannHypothesis_of_mertensHarm_bound`**: Verbindet diese Schranke direkt
   mit `A11DirectClosure.riemannHypothesis_of_elem_producer` zu Mathlibs
   `RiemannHypothesis`.

**Ehrlicher Forschungsstatus:** Der unbedingte Beweis von
`|mertensHarm N| ≤ C_ε * N^(-1/2 + ε)` (bzw. des einseitigen Producers für
`elemT`) und damit ein unbedingter Beweis von `RiemannHypothesis` bleiben offen.
-/

set_option autoImplicit false
open Filter Set Real
open scoped ArithmeticFunction BigOperators

namespace RH.A11.Arith

open RH.A11.Elem RH.A11.Dirichlet RH.A11.Closure

noncomputable section

/-- Gewichtete Mertens-Partialsumme `M₁(N) = ∑_{0 ≤ n < N} μ(n) / n`. -/
def mertensHarm (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, if n = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)

/-- Für `0 < X` und `y > 0` gilt `y ≤ n / X ↔ ⌈y * X⌉₊ ≤ n`. -/
theorem ceil_mul_le_iff_le_div {X y : ℝ} (hX : 0 < X) (n : ℕ) :
    Nat.ceil (y * X) ≤ n ↔ y ≤ (n : ℝ) / X := by
  rw [Nat.ceil_le, le_div_iff₀ hX]

/-- Für `0 < X` und `y > 0` gilt `n / X < y ↔ n < ⌈y * X⌉₊`. -/
theorem lt_ceil_mul_iff_div_lt {X y : ℝ} (hX : 0 < X) (n : ℕ) :
    n < Nat.ceil (y * X) ↔ (n : ℝ) / X < y := by
  rw [Nat.lt_ceil, div_lt_iff₀ hX]

/-- Für `0 < X` und `a ≤ b` gilt `n / X ∈ [a, b) ↔ n ∈ [⌈aX⌉₊, ⌈bX⌉₊)`. -/
theorem mem_Ico_div_iff_mem_Ico_ceil {X a b : ℝ} (hX : 0 < X) (n : ℕ) :
    (n : ℝ) / X ∈ Ico a b ↔ n ∈ Finset.Ico (Nat.ceil (a * X)) (Nat.ceil (b * X)) := by
  rw [Set.mem_Ico, Finset.mem_Ico, ceil_mul_le_iff_le_div hX, lt_ceil_mul_iff_div_lt hX]

/-- Exakte endliche Zweifenster-Darstellung von `elemT X` für jedes `X > 0`. -/
theorem elemT_eq_finset_two_intervals {X : ℝ} (hX : 0 < X) :
    elemT X =
      (∑ n ∈ Finset.Ico (Nat.ceil (eA * X)) (Nat.ceil (eB * X)),
        if n = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) -
      (∑ n ∈ Finset.Ico (Nat.ceil (eB * X)) (Nat.ceil (eC * X)),
        if n = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)) := by
  let f : ℕ → ℝ := fun n =>
    if n = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ)
  have hsum_fin : elemT X = ∑ n ∈ Finset.range (Nat.ceil (eC * X)), f n * elemW ((n : ℝ) / X) := by
    unfold elemT
    have hcongr : (fun n : ℕ => if n = 0 then (0 : ℝ) else
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * elemW ((n : ℝ) / X)) =
        fun n => f n * elemW ((n : ℝ) / X) := by
      funext n; by_cases h0 : n = 0 <;> simp [f, h0]
    rw [hcongr]
    exact (hasSum_sum_of_ne_finset_zero (f := fun n : ℕ => f n * elemW ((n : ℝ) / X))
      (s := Finset.range (Nat.ceil (eC * X))) fun n hn => by
        have hge : Nat.ceil (eC * X) ≤ n := by
          simp only [Finset.mem_range, not_lt] at hn; exact hn
        have hnot : (n : ℝ) / X ∉ Ico eA eC := by
          intro hmem
          have hlt : n < Nat.ceil (eC * X) := (lt_ceil_mul_iff_div_lt hX n).mpr hmem.2
          omega
        simp [elemW_eq_zero_of_not_mem hnot]).tsum_eq
  rw [hsum_fin]
  have hsplit : ∀ n : ℕ, f n * elemW ((n : ℝ) / X) =
      (if n ∈ Finset.Ico (Nat.ceil (eA * X)) (Nat.ceil (eB * X)) then f n else 0) -
      (if n ∈ Finset.Ico (Nat.ceil (eB * X)) (Nat.ceil (eC * X)) then f n else 0) := by
    intro n
    unfold elemW
    have h1 := mem_Ico_div_iff_mem_Ico_ceil (a := eA) (b := eB) hX n
    have h2 := mem_Ico_div_iff_mem_Ico_ceil (a := eB) (b := eC) hX n
    by_cases hm1 : n ∈ Finset.Ico (Nat.ceil (eA * X)) (Nat.ceil (eB * X))
    · have hd1 : (n : ℝ) / X ∈ Ico eA eB := h1.mpr hm1
      have hd2 : (n : ℝ) / X ∉ Ico eB eC := fun h => not_lt_of_ge h.1 hd1.2
      have hm2 : n ∉ Finset.Ico (Nat.ceil (eB * X)) (Nat.ceil (eC * X)) := fun h => hd2 (h2.mpr h)
      simp [hm1, hm2, Set.indicator_of_mem hd1, Set.indicator_of_notMem hd2]
    · have hd1 : (n : ℝ) / X ∉ Ico eA eB := fun h => hm1 (h1.mp h)
      by_cases hm2 : n ∈ Finset.Ico (Nat.ceil (eB * X)) (Nat.ceil (eC * X))
      · have hd2 : (n : ℝ) / X ∈ Ico eB eC := h2.mpr hm2
        simp [hm1, hm2, Set.indicator_of_notMem hd1, Set.indicator_of_mem hd2]
      · have hd2 : (n : ℝ) / X ∉ Ico eB eC := fun h => hm2 (h2.mp h)
        simp [hm1, hm2, Set.indicator_of_notMem hd1, Set.indicator_of_notMem hd2]
  simp_rw [hsplit]
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter]
  have hsub1 : (Finset.range (Nat.ceil (eC * X))).filter
      (fun n => n ∈ Finset.Ico (Nat.ceil (eA * X)) (Nat.ceil (eB * X))) =
      Finset.Ico (Nat.ceil (eA * X)) (Nat.ceil (eB * X)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    have hBC : Nat.ceil (eB * X) ≤ Nat.ceil (eC * X) :=
      Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.2.1.le hX.le)
    omega
  have hsub2 : (Finset.range (Nat.ceil (eC * X))).filter
      (fun n => n ∈ Finset.Ico (Nat.ceil (eB * X)) (Nat.ceil (eC * X))) =
      Finset.Ico (Nat.ceil (eB * X)) (Nat.ceil (eC * X)) := by
    ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [hsub1, hsub2]

/-- Differenz zweier gewichteter Mertens-Partialsummen gleich der Intervallsumme. -/
theorem sum_Ico_eq_mertensHarm_sub {m n : ℕ} (hmn : m ≤ n) :
    (∑ k ∈ Finset.Ico m n,
      if k = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ)) =
    mertensHarm n - mertensHarm m := by
  unfold mertensHarm
  have hdisj : Disjoint (Finset.range m) (Finset.Ico m n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_range] at hk1
    rw [Finset.mem_Ico] at hk2
    omega
  have hunion : Finset.range m ∪ Finset.Ico m n = Finset.range n := by
    ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
  have hadd := Finset.sum_union hdisj (f := fun k =>
    if k = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius k : ℤ) : ℝ) / (k : ℝ))
  rw [hunion] at hadd
  linarith

/-- **Exakte zweite Differenz-Identität:**
    `T_*(X) = 2 * M₁(⌈B·X⌉) - M₁(⌈A·X⌉) - M₁(⌈C·X⌉)` für jedes `X > 0`. -/
theorem elemT_eq_second_diff_mertensHarm {X : ℝ} (hX : 0 < X) :
    elemT X =
      2 * mertensHarm (Nat.ceil (eB * X)) -
      mertensHarm (Nat.ceil (eA * X)) -
      mertensHarm (Nat.ceil (eC * X)) := by
  rw [elemT_eq_finset_two_intervals hX]
  have hAB : Nat.ceil (eA * X) ≤ Nat.ceil (eB * X) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.1.le hX.le)
  have hBC : Nat.ceil (eB * X) ≤ Nat.ceil (eC * X) :=
    Nat.ceil_mono (mul_le_mul_of_nonneg_right elem_order.2.2.1.le hX.le)
  rw [sum_Ico_eq_mertensHarm_sub hAB, sum_Ico_eq_mertensHarm_sub hBC]
  ring

/-- Jede beidseitige Schranke `|M₁(N)| ≤ C * N^a` (`N ≥ 1`, `a < 0`) liefert den
    einseitigen `elemT`-Producer mit Konstante `4 * C`. -/
theorem elemT_producer_of_mertensHarm_bound {a C : ℝ} (ha : a < 0) (hC : 0 ≤ C)
    (hM : ∀ N : ℕ, 1 ≤ N → |mertensHarm N| ≤ C * (N : ℝ) ^ a) :
    ∀ X : ℝ, 1 ≤ X → -(4 * C) * X ^ a ≤ elemT X := by
  intro X hX
  have hX_pos : 0 < X := by linarith
  have hbd : ∀ y : ℝ, 1 ≤ y → |mertensHarm (Nat.ceil (y * X))| ≤ C * X ^ a := by
    intro y hy
    have hgeX : X ≤ (Nat.ceil (y * X) : ℝ) :=
      calc X = 1 * X := (one_mul X).symm
        _ ≤ y * X := mul_le_mul_of_nonneg_right hy hX_pos.le
        _ ≤ (Nat.ceil (y * X) : ℝ) := Nat.le_ceil (y * X)
    have hN1 : 1 ≤ Nat.ceil (y * X) := by
      have : (1 : ℝ) ≤ (Nat.ceil (y * X) : ℝ) := hX.trans hgeX
      exact_mod_cast this
    calc |mertensHarm (Nat.ceil (y * X))|
        ≤ C * (Nat.ceil (y * X) : ℝ) ^ a := hM _ hN1
      _ ≤ C * X ^ a :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hX_pos hgeX ha.le) hC
  have hA := (abs_le.mp (hbd eA elem_order.1.le)).2
  have hB := (abs_le.mp (hbd eB (lt_trans elem_order.1 elem_order.2.1).le)).1
  have hC' := (abs_le.mp (hbd eC (lt_trans elem_order.1 (lt_trans elem_order.2.1 elem_order.2.2.1)).le)).2
  rw [elemT_eq_second_diff_mertensHarm hX_pos]
  linarith

/-- **Direkte Anbindung an die klassische gewichtete Mertens-Vermutung:**
    Gilt `∀ ε ∈ (0, 1/2), ∃ C ≥ 0, ∀ N ≥ 1, |M₁(N)| ≤ C * N^(-1/2 + ε)`,
    so folgt Mathlibs `RiemannHypothesis` unmittelbar über `A11-DIRECT`.

    **Ehrlicher Status:** Diese Schranke ist weiterhin **offen**. -/
theorem riemannHypothesis_of_mertensHarm_bound
    (hM : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N → |mertensHarm N| ≤ C * (N : ℝ) ^ (-1 / 2 + ε)) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_elem_producer fun ε hε0 hε1 => ?_
  obtain ⟨C, hC, hb⟩ := hM ε hε0 hε1
  exact ⟨4 * C, elemT_producer_of_mertensHarm_bound (by linarith) hC hb⟩

end

end RH.A11.Arith
