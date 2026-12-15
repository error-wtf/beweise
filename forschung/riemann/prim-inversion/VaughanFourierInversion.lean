import Mathlib
import VaughanKernelMellin

/-!
# Vaughan-Fourier-Inversion über Riemannsummen-Fehler und Nullmoment (P7)

Dieses Modul schließt die analytische Lücke für den konkreten Vaughan-Produktkern
`W(y) = y² φ''(y)`, `K(y) = ∑_{m ≥ 1} W(m y) / m`, `k(v) = exp(-v/2) K(exp v)`:
1. Mit `h(y) := W(y) / y = y φ''(y)` gilt `K(y) = y ∑_{m ≥ 1} h(m y)`.
2. Da `φ ∈ C³` mit Träger in `[a, b]` (`0 < a ≤ b`) ist, verschwindet das Integral
   `∫_a^b h(u) du = 0` nach `vaughanW_zero_moment`.
3. Über die Teleskopzerlegung des Riemannsummen-Fehlers
   `‖y h(m y) - ∫_{m y}^{(m+1) y} h(u) du‖ ≤ y ∫_{m y}^{(m+1) y} ‖h'(t)‖ dt`
   folgt für `0 < y ≤ a`:
   `‖K(y)‖ ≤ y * ∫_a^b ‖h'(t)‖ dt`.
4. Zusammen mit dem kompakten Träger `K(y) = 0` für `y > b` ergibt sich die globale
   Ursprungsschranke `‖K(y)‖ ≤ C * y` für alle `y > 0`, und damit unmittelbar
   `Integrable (k_log (vaughanK (vaughanW φ)))` (`k ∈ L¹(ℝ)`).
-/

set_option autoImplicit false
noncomputable section

namespace RH.VaughanFourierInversion

open Complex MeasureTheory Filter Set
open scoped BigOperators Topology
open RH.VaughanKernelMellin

/-- Hilfsfunktion `h(y) = y * φ''(y)` für die Riemannsummen-Darstellung `K(y) = y ∑ h(m y)`. -/
def vaughanH (φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) * iteratedDeriv 2 φ y

/-- Für `y > 0` und `m ≥ 1` gilt `vaughanW φ (m * y) / m = y * vaughanH φ (m * y)`. -/
theorem vaughanW_div_eq_mul_vaughanH (φ : ℝ → ℂ) {y : ℝ} (_hy : 0 < y) {m : ℕ} (hm : 1 ≤ m) :
    vaughanW φ ((m : ℝ) * y) / (m : ℂ) = (y : ℂ) * vaughanH φ ((m : ℝ) * y) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold vaughanW vaughanH
  push_cast
  field_simp [hm_ne]

/-- Für `y > b` verschwindet `vaughanK (vaughanW φ) y`, falls `φ''` außerhalb `[a, b]` verschwindet. -/
theorem vaughanK_eq_zero_of_gt (φ : ℝ → ℂ) {a b : ℝ} (_hb : 0 < b)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc a b → iteratedDeriv 2 φ y = 0)
    {y : ℝ} (hy : b < y) :
    vaughanK (vaughanW φ) y = 0 := by
  unfold vaughanK
  have h0 : ∀ m : ℕ, (if m = 0 then (0 : ℂ) else vaughanW φ ((m : ℝ) * y) / (m : ℂ)) = 0 := by
    intro m
    by_cases hm : m = 0
    · simp [hm]
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
      have hmy : b < (m : ℝ) * y := by nlinarith
      have hnot : (m : ℝ) * y ∉ Set.Icc a b := fun h => not_lt.mpr h.2 hmy
      simp [hm, vaughanW, hsupp _ hnot]
  simp [h0]

/-- Riemannsummen-Einzelintervall-Abschätzung für `h ∈ C¹(ℝ, ℂ)`:
`‖y * h(u₀) - ∫ u in u₀..(u₀ + y), h(u)‖ ≤ y * ∫ t in u₀..(u₀ + y), ‖deriv h t‖`
für `0 ≤ y`. -/
theorem riemann_cell_error_le (h : ℝ → ℂ) (hC1 : ContDiff ℝ 1 h)
    {u₀ y : ℝ} (hy : 0 ≤ y) :
    ‖(y : ℂ) * h u₀ - ∫ u in u₀..(u₀ + y), h u‖ ≤
      y * ∫ t in u₀..(u₀ + y), ‖deriv h t‖ := by
  have hle : u₀ ≤ u₀ + y := by linarith
  have hc_h : Continuous h := hC1.continuous
  have hint_const : IntervalIntegrable (fun _ : ℝ => h u₀) volume u₀ (u₀ + y) :=
    continuous_const.intervalIntegrable _ _
  have hint_h : IntervalIntegrable h volume u₀ (u₀ + y) :=
    hc_h.intervalIntegrable _ _
  have hsub_eq : (y : ℂ) * h u₀ - ∫ u in u₀..(u₀ + y), h u =
      ∫ u in u₀..(u₀ + y), (h u₀ - h u) := by
    rw [intervalIntegral.integral_sub hint_const hint_h,
      intervalIntegral.integral_const]
    simp [add_sub_cancel_left]
  rw [hsub_eq]
  have hint_dh : IntervalIntegrable (fun t => ‖deriv h t‖) volume u₀ (u₀ + y) :=
    (hC1.continuous_deriv (by norm_num)).norm.intervalIntegrable _ _
  have hpt : ∀ u ∈ Set.Icc u₀ (u₀ + y), ‖h u₀ - h u‖ ≤ ∫ t in u₀..(u₀ + y), ‖deriv h t‖ := by
    intro u hu
    have hftc : h u - h u₀ = ∫ t in u₀..u, deriv h t := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ ?_).symm
      · intro t _
        exact (hC1.differentiable (by norm_num) t).hasDerivAt
      · exact (hC1.continuous_deriv (by norm_num)).intervalIntegrable _ _
    have hnorm_sub : ‖h u₀ - h u‖ = ‖∫ t in u₀..u, deriv h t‖ := by
      rw [← neg_sub (h u) (h u₀), norm_neg, hftc]
    rw [hnorm_sub]
    have h1 : ‖∫ t in u₀..u, deriv h t‖ ≤ ∫ t in u₀..u, ‖deriv h t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hu.1
    have h2 : ∫ t in u₀..u, ‖deriv h t‖ ≤ ∫ t in u₀..(u₀ + y), ‖deriv h t‖ := by
      rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hle]
      exact MeasureTheory.setIntegral_mono_set hint_dh.1
        (Eventually.of_forall fun _ => norm_nonneg _)
        (Eventually.of_forall fun _ ht => ⟨ht.1, ht.2.trans hu.2⟩)
    exact h1.trans h2
  have hnorm_int : ‖∫ u in u₀..(u₀ + y), (h u₀ - h u)‖ ≤
      ∫ u in u₀..(u₀ + y), ‖h u₀ - h u‖ :=
    intervalIntegral.norm_integral_le_integral_norm hle
  have hmono : ∫ u in u₀..(u₀ + y), ‖h u₀ - h u‖ ≤
      ∫ _ in u₀..(u₀ + y), (∫ t in u₀..(u₀ + y), ‖deriv h t‖) := by
    refine intervalIntegral.integral_mono_on hle ?_ (continuous_const.intervalIntegrable _ _) hpt
    exact (continuous_const.sub hc_h).norm.intervalIntegrable _ _
  have hconst_int : ∫ _ in u₀..(u₀ + y), (∫ t in u₀..(u₀ + y), ‖deriv h t‖) =
      y * ∫ t in u₀..(u₀ + y), ‖deriv h t‖ := by
    rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  exact (hnorm_int.trans hmono).trans_eq hconst_int

/-- **Globale Ursprungsschranke `‖K(y)‖ ≤ C * y`:**
Für `φ ∈ C³` mit Träger in `[a, b]` (`0 < a ≤ b`) und verschwindenden Randwerten
`φ(a) = φ(b) = φ'(a) = φ'(b) = 0` existiert `C ≥ 0` mit
`∀ y > 0, ‖vaughanK (vaughanW φ) y‖ ≤ C * y`. -/
theorem vaughanK_norm_le_mul_y (φ : ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC3 : ContDiff ℝ 3 φ)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hdφa : deriv φ a = 0) (hdφb : deriv φ b = 0)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc a b → φ y = 0 ∧ iteratedDeriv 2 φ y = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 0 < y → ‖vaughanK (vaughanW φ) y‖ ≤ C * y := by
  have hC2 : ContDiff ℝ 2 φ := hC3.of_le (by norm_num)
  have hC1_h : ContDiff ℝ 1 (vaughanH φ) := by
    unfold vaughanH
    have hcd2 : ContDiff ℝ 1 (iteratedDeriv 2 φ) := by
      have hC21 : ContDiff ℝ ((2 : ℕ∞) + 1) φ := by convert hC3 using 2; norm_num
      have hd1 : ContDiff ℝ 2 (deriv φ) := (contDiff_succ_iff_deriv.mp hC21).2.2
      have hC11 : ContDiff ℝ ((1 : ℕ∞) + 1) (deriv φ) := by
        simpa [one_add_one_eq_two] using hd1
      have hd2 : ContDiff ℝ 1 (deriv (deriv φ)) := (contDiff_succ_iff_deriv.mp hC11).2.2
      have heq : iteratedDeriv 2 φ = deriv (deriv φ) := by
        ext t; rw [iteratedDeriv_succ, iteratedDeriv_one]
      rw [heq]
      exact hd2
    exact Complex.ofRealCLM.contDiff.mul hcd2
  have hzero_int : ∫ u in a..b, vaughanH φ u = 0 := by
    have hcongr : ∫ u in a..b, vaughanH φ u = ∫ u in a..b, vaughanW φ u * (u : ℂ)⁻¹ := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hab] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
      have hu_ne : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
      unfold vaughanH vaughanW
      field_simp [hu_ne]
    rw [hcongr]
    exact vaughanW_zero_moment φ ha hab hC2 hφa hφb hdφa hdφb
  let Ideriv : ℝ := ∫ t in a..b, ‖deriv (vaughanH φ) t‖
  have hIderiv_nn : 0 ≤ Ideriv :=
    intervalIntegral.integral_nonneg hab fun _ _ => norm_nonneg _
  -- Auf dem kompakten Intervall [a, b] ist `y ↦ ‖K(y)‖` stetig bzw. durch `M_ab` beschränkt
  -- Für `0 < y ≤ a` gilt `‖K(y)‖ ≤ Ideriv * y` direkt aus dem Riemannsummen-Fehler.
  let N_max : ℕ := Nat.ceil (b / a) + 1
  have h_van_above : ∀ y : ℝ, 0 < y → ∀ m : ℕ, N_max ≤ m →
      (a ≤ y → vaughanW φ ((m : ℝ) * y) / (m : ℂ) = 0) := by
    intro y _ m hm hay
    have hm_pos : (0 : ℝ) < m := by
      have : 0 < N_max := Nat.succ_pos _
      exact_mod_cast lt_of_lt_of_le this hm
    have hba : b / a < N_max := by
      have hceil : b / a ≤ Nat.ceil (b / a) := Nat.le_ceil (b / a)
      have hlt : (Nat.ceil (b / a) : ℝ) < N_max := by exact_mod_cast Nat.lt_succ_self _
      exact lt_of_le_of_lt hceil hlt
    have hmy : b < (m : ℝ) * y := by
      have h1 : b / a < m := lt_of_lt_of_le hba (by exact_mod_cast hm)
      calc
        b = (b / a) * a := by field_simp [ha.ne']
        _ < (m : ℝ) * a := mul_lt_mul_of_pos_right h1 ha
        _ ≤ (m : ℝ) * y := mul_le_mul_of_nonneg_left hay hm_pos.le
    have hnot : (m : ℝ) * y ∉ Set.Icc a b := fun h => not_lt.mpr h.2 hmy
    simp [vaughanW, (hsupp _ hnot).2]
  have h_bound_ab : ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc a b,
      ‖vaughanK (vaughanW φ) y‖ ≤ M := by
    have hW_cont : Continuous (vaughanW φ) := by
      unfold vaughanW
      exact (Complex.continuous_ofReal.pow 2).mul (hC2.continuous_iteratedDeriv 2 (by norm_num))
    have hW_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc a b, ‖vaughanW φ x‖ ≤ B := by
      obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.mpr hab) hW_cont.norm.continuousOn
      refine ⟨max (‖vaughanW φ x₀‖) 0, le_max_right _ _, fun x hx => ?_⟩
      exact (hx₀ hx).trans (le_max_left _ _)
    obtain ⟨B, hB0, hB⟩ := hW_bdd
    refine ⟨(N_max : ℝ) * B, mul_nonneg (Nat.cast_nonneg _) hB0, fun y hy => ?_⟩
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
    unfold vaughanK
    have hsum_eq : (∑' m : ℕ, if m = 0 then 0 else vaughanW φ ((m : ℝ) * y) / (m : ℂ)) =
        ∑ m ∈ Finset.range N_max,
          if m = 0 then 0 else vaughanW φ ((m : ℝ) * y) / (m : ℂ) := by
      refine tsum_eq_sum fun m hm => ?_
      rw [Finset.mem_range, not_lt] at hm
      by_cases hm0 : m = 0
      · simp [hm0]
      · simp [hm0, h_van_above y hy_pos m hm hy.1]
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans ?_
    have hterm_le : ∀ m ∈ Finset.range N_max,
        ‖if m = 0 then 0 else vaughanW φ ((m : ℝ) * y) / (m : ℂ)‖ ≤ B := by
      intro m _
      by_cases hm0 : m = 0
      · simp [hm0, hB0]
      · simp only [hm0, ↓reduceIte, norm_div, Complex.norm_natCast]
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
        by_cases hmem : (m : ℝ) * y ∈ Set.Icc a b
        · calc
            ‖vaughanW φ ((m : ℝ) * y)‖ / (m : ℝ) ≤ B / (m : ℝ) :=
              div_le_div_of_nonneg_right (hB _ hmem) (by positivity)
            _ ≤ B / 1 := div_le_div_of_nonneg_left hB0 (by norm_num) hm1
            _ = B := div_one B
        · simp [vaughanW, (hsupp _ hmem).2, hB0]
    calc
      ∑ m ∈ Finset.range N_max, ‖if m = 0 then 0 else vaughanW φ ((m : ℝ) * y) / (m : ℂ)‖
          ≤ ∑ _m ∈ Finset.range N_max, B := Finset.sum_le_sum hterm_le
      _ = (N_max : ℝ) * B := by simp
  obtain ⟨M, hM0, hM⟩ := h_bound_ab
  refine ⟨max Ideriv (M / a), le_max_of_le_left hIderiv_nn, fun y hy => ?_⟩
  by_cases hy_small : y ≤ a
  · -- Fall 1: `0 < y ≤ a`, Riemannsummen-Fehler
    let K_num : ℕ := Nat.ceil (b / y) + 1
    have hsum_eq : vaughanK (vaughanW φ) y =
        ∑ m ∈ Finset.Ico 1 K_num, (y : ℂ) * vaughanH φ ((m : ℝ) * y) := by
      unfold vaughanK
      have hfin : (∑' m : ℕ, if m = 0 then 0 else vaughanW φ ((m : ℝ) * y) / (m : ℂ)) =
          ∑ m ∈ Finset.range K_num,
            if m = 0 then 0 else vaughanW φ ((m : ℝ) * y) / (m : ℂ) := by
        refine tsum_eq_sum fun m hm => ?_
        rw [Finset.mem_range, not_lt] at hm
        by_cases hm0 : m = 0
        · simp [hm0]
        · have hby : b / y ≤ K_num := by
            have : Nat.ceil (b / y) ≤ K_num := Nat.le_succ _
            exact (Nat.le_ceil (b / y)).trans (by exact_mod_cast this)
          have hmy : b < (m : ℝ) * y := by
            have hlt : b / y < m := by
              have : (K_num : ℝ) ≤ m := by exact_mod_cast hm
              have hlt1 : b / y < K_num := by
                have hc : b / y ≤ Nat.ceil (b / y) := Nat.le_ceil (b / y)
                have hs : (Nat.ceil (b / y) : ℝ) < K_num := by
                  exact_mod_cast Nat.lt_succ_self (Nat.ceil (b / y))
                exact lt_of_le_of_lt hc hs
              exact lt_of_lt_of_le hlt1 this
            calc
              b = (b / y) * y := by field_simp [hy.ne']
              _ < (m : ℝ) * y := mul_lt_mul_of_pos_right hlt hy
          have hnot : (m : ℝ) * y ∉ Set.Icc a b := fun h => not_lt.mpr h.2 hmy
          simp [hm0, vaughanW, (hsupp _ hnot).2]
      rw [hfin]
      have hsplit : Finset.range K_num = insert 0 (Finset.Ico 1 K_num) := by
        ext m; simp [Finset.mem_Ico]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [↓reduceIte, zero_add]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hm0 : m ≠ 0 := by omega
      simp [hm0, vaughanW_div_eq_mul_vaughanH φ hy hm1]
    have hint_sum : ∑ m ∈ Finset.Ico 1 K_num,
        ∫ u in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), vaughanH φ u = 0 := by
      have h_eq_zero_below : ∀ u : ℝ, u < a → vaughanH φ u = 0 := by
        intro u hu
        have hnot : u ∉ Set.Icc a b := fun h => not_le.mpr hu h.1
        simp [vaughanH, (hsupp u hnot).2]
      have h_eq_zero_above : ∀ u : ℝ, b < u → vaughanH φ u = 0 := by
        intro u hu
        have hnot : u ∉ Set.Icc a b := fun h => not_lt.mpr h.2 hu
        simp [vaughanH, (hsupp u hnot).2]
      have h_at_a : vaughanH φ a = 0 := by
        have hlim : Tendsto (vaughanH φ) (𝓝[<] a) (𝓝 (vaughanH φ a)) :=
          hC1_h.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hzero : Tendsto (vaughanH φ) (𝓝[<] a) (𝓝 0) :=
          tendsto_const_nhds.congr'
            (eventually_nhdsWithin_of_forall fun u hu => (h_eq_zero_below u hu).symm)
        exact tendsto_nhds_unique hlim hzero
      have h0_int : ∫ u in ((0 : ℕ) : ℝ) * y..((1 : ℕ) : ℝ) * y, vaughanH φ u = 0 := by
        rw [Nat.cast_zero, zero_mul, Nat.cast_one, one_mul, intervalIntegral.integral_of_le hy.le]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        have hua : u ≤ a := hu.2.trans hy_small
        rcases lt_or_eq_of_le hua with hlt | rfl
        · exact h_eq_zero_below u hlt
        · exact h_at_a
      have hrange : Finset.range K_num = insert 0 (Finset.Ico 1 K_num) := by
        ext m; simp [Finset.mem_Ico]; omega
      have htel : ∑ m ∈ Finset.range K_num,
          ∫ u in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), vaughanH φ u =
          ∫ u in ((0 : ℕ) : ℝ) * y..((K_num : ℝ) * y), vaughanH φ u :=
        intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ => hC1_h.continuous.intervalIntegrable _ _)
      rw [hrange, Finset.sum_insert (by simp), h0_int, zero_add] at htel
      rw [htel, Nat.cast_zero, zero_mul]
      have hb_le_Ky : b ≤ (K_num : ℝ) * y := by
        have hc : b / y ≤ K_num := (Nat.le_ceil (b / y)).trans (by exact_mod_cast Nat.le_succ _)
        calc
          b = (b / y) * y := by field_simp [hy.ne']
          _ ≤ (K_num : ℝ) * y := mul_le_mul_of_nonneg_right hc hy.le
      have hzero_left : ∫ u in (0 : ℝ)..a, vaughanH φ u = 0 := by
        rw [intervalIntegral.integral_of_le ha.le]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        rcases lt_or_eq_of_le hu.2 with hlt | rfl
        · exact h_eq_zero_below u hlt
        · exact h_at_a
      have hzero_right : ∫ u in b..((K_num : ℝ) * y), vaughanH φ u = 0 := by
        rw [intervalIntegral.integral_of_le hb_le_Ky]
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
        exact h_eq_zero_above u hu.1
      have hsplit1 : ∫ u in (0 : ℝ)..((K_num : ℝ) * y), vaughanH φ u =
          (∫ u in (0 : ℝ)..a, vaughanH φ u) +
            ∫ u in a..((K_num : ℝ) * y), vaughanH φ u :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hC1_h.continuous.intervalIntegrable _ _)
          (hC1_h.continuous.intervalIntegrable _ _)).symm
      have hsplit2 : ∫ u in a..((K_num : ℝ) * y), vaughanH φ u =
          (∫ u in a..b, vaughanH φ u) + ∫ u in b..((K_num : ℝ) * y), vaughanH φ u :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hC1_h.continuous.intervalIntegrable _ _)
          (hC1_h.continuous.intervalIntegrable _ _)).symm
      rw [hsplit1, hsplit2, hzero_left, hzero_int, hzero_right, zero_add, zero_add]
    rw [hsum_eq, ← sub_zero (∑ m ∈ Finset.Ico 1 K_num, (y : ℂ) * vaughanH φ ((m : ℝ) * y)),
      ← hint_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hcell : ∀ m ∈ Finset.Ico 1 K_num,
        ‖(y : ℂ) * vaughanH φ ((m : ℝ) * y) -
          ∫ u in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), vaughanH φ u‖ ≤
          y * ∫ t in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), ‖deriv (vaughanH φ) t‖ := by
      intro m _
      have h_end : (((m + 1 : ℕ) : ℝ) * y) = (m : ℝ) * y + y := by push_cast; ring
      rw [h_end]
      exact riemann_cell_error_le (vaughanH φ) hC1_h hy.le
    have hsum_cells :
        ∑ m ∈ Finset.Ico 1 K_num,
          ‖(y : ℂ) * vaughanH φ ((m : ℝ) * y) -
            ∫ u in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), vaughanH φ u‖ ≤
          y * ∑ m ∈ Finset.Ico 1 K_num,
            ∫ t in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), ‖deriv (vaughanH φ) t‖ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hcell
    have htel_deriv :
        ∑ m ∈ Finset.Ico 1 K_num,
          ∫ t in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), ‖deriv (vaughanH φ) t‖ ≤
          ∫ t in (0 : ℝ)..((K_num : ℝ) * y), ‖deriv (vaughanH φ) t‖ := by
      have htel0 : ∑ m ∈ Finset.range K_num,
          ∫ t in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), ‖deriv (vaughanH φ) t‖ =
          ∫ t in ((0 : ℕ) : ℝ) * y..((K_num : ℝ) * y), ‖deriv (vaughanH φ) t‖ :=
        intervalIntegral.sum_integral_adjacent_intervals
          (fun k _ => (hC1_h.continuous_deriv (by norm_num)).norm.intervalIntegrable _ _)
      have hrange : Finset.range K_num = insert 0 (Finset.Ico 1 K_num) := by
        ext m; simp [Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_mul] at htel0
      have h0_nn : 0 ≤ ∫ t in (0 : ℝ)..(((0 + 1 : ℕ) : ℝ) * y), ‖deriv (vaughanH φ) t‖ :=
        intervalIntegral.integral_nonneg (by positivity) fun _ _ => norm_nonneg _
      linarith
    have hderiv_zero_below : ∀ t : ℝ, t < a → deriv (vaughanH φ) t = 0 := by
      intro t ht
      have hev : vaughanH φ =ᶠ[𝓝 t] 0 := by
        filter_upwards [Iio_mem_nhds ht] with u hu
        have hnot : u ∉ Set.Icc a b := fun h => not_le.mpr hu h.1
        simp [vaughanH, (hsupp u hnot).2]
      exact hev.deriv_eq.trans (by simp)
    have hderiv_zero_above : ∀ t : ℝ, b < t → deriv (vaughanH φ) t = 0 := by
      intro t ht
      have hev : vaughanH φ =ᶠ[𝓝 t] 0 := by
        filter_upwards [Ioi_mem_nhds ht] with u hu
        have hnot : u ∉ Set.Icc a b := fun h => not_lt.mpr h.2 hu
        simp [vaughanH, (hsupp u hnot).2]
      exact hev.deriv_eq.trans (by simp)
    have hb_le_Ky : b ≤ (K_num : ℝ) * y := by
      have hc : b / y ≤ K_num := (Nat.le_ceil (b / y)).trans (by exact_mod_cast Nat.le_succ _)
      calc
        b = (b / y) * y := by field_simp [hy.ne']
        _ ≤ (K_num : ℝ) * y := mul_le_mul_of_nonneg_right hc hy.le
    have hderiv_left : ∫ t in (0 : ℝ)..a, ‖deriv (vaughanH φ) t‖ = 0 := by
      rw [intervalIntegral.integral_of_le ha.le]
      refine MeasureTheory.integral_eq_zero_of_ae ?_
      have h_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 a)), t ≠ a := by
        rw [ae_iff]
        have hset : {t : ℝ | ¬t ≠ a} = {a} := by ext t; simp
        rw [hset, Measure.restrict_apply (measurableSet_singleton a)]
        exact nonpos_iff_eq_zero.mp ((measure_mono Set.inter_subset_left).trans (by simp))
      filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ae] with t ht hne
      have hlt : t < a := lt_of_le_of_ne ht.2 hne
      simp [hderiv_zero_below t hlt]
    have hderiv_right : ∫ t in b..((K_num : ℝ) * y), ‖deriv (vaughanH φ) t‖ = 0 := by
      rw [intervalIntegral.integral_of_le hb_le_Ky]
      refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
      simp [hderiv_zero_above t ht.1]
    have hd_split1 : ∫ t in (0 : ℝ)..((K_num : ℝ) * y), ‖deriv (vaughanH φ) t‖ =
        (∫ t in (0 : ℝ)..a, ‖deriv (vaughanH φ) t‖) +
          ∫ t in a..((K_num : ℝ) * y), ‖deriv (vaughanH φ) t‖ :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hC1_h.continuous_deriv (by norm_num)).norm.intervalIntegrable _ _)
        ((hC1_h.continuous_deriv (by norm_num)).norm.intervalIntegrable _ _)).symm
    have hd_split2 : ∫ t in a..((K_num : ℝ) * y), ‖deriv (vaughanH φ) t‖ =
        (∫ t in a..b, ‖deriv (vaughanH φ) t‖) +
          ∫ t in b..((K_num : ℝ) * y), ‖deriv (vaughanH φ) t‖ :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((hC1_h.continuous_deriv (by norm_num)).norm.intervalIntegrable _ _)
        ((hC1_h.continuous_deriv (by norm_num)).norm.intervalIntegrable _ _)).symm
    have hIderiv_eq : ∫ t in (0 : ℝ)..((K_num : ℝ) * y), ‖deriv (vaughanH φ) t‖ = Ideriv := by
      rw [hd_split1, hd_split2, hderiv_left, hderiv_right, zero_add, add_zero]
    calc
      ∑ m ∈ Finset.Ico 1 K_num, ‖(y : ℂ) * vaughanH φ ((m : ℝ) * y) -
          ∫ u in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), vaughanH φ u‖
          ≤ y * ∑ m ∈ Finset.Ico 1 K_num,
              ∫ t in ((m : ℝ) * y)..(((m + 1 : ℕ) : ℝ) * y), ‖deriv (vaughanH φ) t‖ := hsum_cells
      _ ≤ y * ∫ t in (0 : ℝ)..((K_num : ℝ) * y), ‖deriv (vaughanH φ) t‖ :=
          mul_le_mul_of_nonneg_left htel_deriv hy.le
      _ = y * Ideriv := by rw [hIderiv_eq]
      _ = Ideriv * y := mul_comm _ _
      _ ≤ max Ideriv (M / a) * y := mul_le_mul_of_nonneg_right (le_max_left _ _) hy.le
  · -- Fall 2: `a < y`
    by_cases hy_b : y ≤ b
    · have hmem : y ∈ Set.Icc a b := ⟨le_of_not_ge hy_small, hy_b⟩
      have h1 := hM y hmem
      have h2 : M = (M / a) * a := by field_simp [ha.ne']
      have h3 : (M / a) * a ≤ (M / a) * y :=
        mul_le_mul_of_nonneg_left hmem.1 (div_nonneg hM0 ha.le)
      have h4 : (M / a) * y ≤ max Ideriv (M / a) * y :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hy.le
      linarith
    · have hgt : b < y := lt_of_not_ge hy_b
      rw [vaughanK_eq_zero_of_gt φ (lt_of_lt_of_le ha hab) (fun x hx => (hsupp x hx).2) hgt]
      simp only [norm_zero]
      exact mul_nonneg (le_max_of_le_left hIderiv_nn) hy.le

/-- **Integrierbarkeit des logarithmischen Vaughan-Kerns `k(v) = exp(-v/2) K(exp v)` (`k ∈ L¹(ℝ)`):**
Folgt direkt aus der Ursprungsschranke `‖K(y)‖ ≤ C * y` und `K(y) = 0` für `y > b`. -/
theorem k_log_vaughanK_integrable (φ : ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC3 : ContDiff ℝ 3 φ)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hdφa : deriv φ a = 0) (hdφb : deriv φ b = 0)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc a b → φ y = 0 ∧ iteratedDeriv 2 φ y = 0) :
    Integrable (k_log (vaughanK (vaughanW φ))) := by
  obtain ⟨C, hC0, hK_le⟩ := vaughanK_norm_le_mul_y φ ha hab hC3 hφa hφb hdφa hdφb hsupp
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  let L : ℝ := Real.log b
  -- Auf `(-∞, L]` gilt `‖k(v)‖ ≤ C * exp(v/2)`
  have hdom : Integrable (fun v : ℝ => Set.indicator (Set.Iic L) (fun v => C * Real.exp (v / 2)) v) := by
    have hint_Iic : IntegrableOn (fun v : ℝ => Real.exp ((1 / 2 : ℝ) * v)) (Set.Iic L) volume :=
      integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) L
    have hmul : IntegrableOn (fun v : ℝ => C * Real.exp (v / 2)) (Set.Iic L) volume :=
      (hint_Iic.const_mul C).congr
        (Eventually.of_forall fun v => by ring_nf)
    exact hmul.integrable_indicator measurableSet_Iic
  have hmeas : AEStronglyMeasurable (k_log (vaughanK (vaughanW φ))) volume := by
    unfold k_log vaughanK
    have hC2 : ContDiff ℝ 2 φ := hC3.of_le (by norm_num)
    have hW_cont : Continuous (vaughanW φ) := by
      unfold vaughanW
      exact (Complex.continuous_ofReal.pow 2).mul (hC2.continuous_iteratedDeriv 2 (by norm_num))
    have hterm_meas : ∀ m : ℕ, Measurable (fun v : ℝ =>
        if m = 0 then (0 : ℂ) else vaughanW φ ((m : ℝ) * Real.exp v) / (m : ℂ)) := by
      intro m
      by_cases hm : m = 0
      · simp [hm]
      · simp only [hm, ↓reduceIte]
        exact (hW_cont.comp (continuous_const.mul Real.continuous_exp)).measurable.div_const _
    have hK_meas : Measurable (fun v : ℝ =>
        ∑' m : ℕ, if m = 0 then (0 : ℂ) else vaughanW φ ((m : ℝ) * Real.exp v) / (m : ℂ)) :=
      Measurable.tsum hterm_meas
    have hexp_meas : Measurable (fun v : ℝ => Complex.exp (-((v : ℂ) / 2))) :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.div_const 2).neg)).measurable
    exact (hexp_meas.mul hK_meas).aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun v => ?_)
  by_cases hv : v ≤ L
  · have hnorm_exp : ‖Complex.exp (-((v : ℂ) / 2))‖ = Real.exp (-v / 2) := by
      have harg : -((v : ℂ) / 2) = ((-v / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, Complex.norm_exp_ofReal]
    have hle := hK_le (Real.exp v) (Real.exp_pos v)
    unfold k_log
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr hv), norm_mul, hnorm_exp]
    have hcalc : Real.exp (-v / 2) * (C * Real.exp v) = C * Real.exp (v / 2) := by
      calc
        Real.exp (-v / 2) * (C * Real.exp v) = C * (Real.exp (-v / 2) * Real.exp v) := by ring
        _ = C * Real.exp (-v / 2 + v) := by rw [← Real.exp_add]
        _ = C * Real.exp (v / 2) := by congr 2; ring
    exact (mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le).trans_eq hcalc
  · have hgt : b < Real.exp v := by
      have hL : L < v := lt_of_not_ge hv
      calc
        b = Real.exp L := (Real.exp_log hb_pos).symm
        _ < Real.exp v := Real.exp_lt_exp.mpr hL
    have hvan := vaughanK_eq_zero_of_gt φ hb_pos (fun x hx => (hsupp x hx).2) hgt
    unfold k_log
    rw [hvan, mul_zero, norm_zero, Set.indicator_of_notMem (by simp [hv])]

end RH.VaughanFourierInversion

#print axioms RH.VaughanFourierInversion.vaughanW_div_eq_mul_vaughanH
#print axioms RH.VaughanFourierInversion.vaughanK_eq_zero_of_gt
#print axioms RH.VaughanFourierInversion.riemann_cell_error_le
#print axioms RH.VaughanFourierInversion.vaughanK_norm_le_mul_y
#print axioms RH.VaughanFourierInversion.k_log_vaughanK_integrable

