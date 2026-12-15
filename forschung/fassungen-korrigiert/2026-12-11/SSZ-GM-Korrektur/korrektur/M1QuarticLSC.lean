import korrektur.M1L2Kompaktheit

/-!
# Quartische Unterhalbstetigkeit aus schwacher L²-Konvergenz (P1)

Dieses Modul beweist den direkten Beweisweg für die quartische Unterhalbstetigkeit
ohne allgemeine `L⁴`-Reflexivität und ohne Mazur-Lemma:
1. Elementare Vektorungleichung `vec_fourth_ge_tangent`:
   $$|v|^4 \ge 4|w|^2(w \cdot v) - 3|w|^4 \qquad (v, w \in \mathbb{R}^3).$$
2. Abgeschnittener Testvektor `truncVec g R x i := if ∑ j, g j x ^ 2 ≤ R ^ 2 then g i x else 0`:
   Für `g i ∈ L²(ℝ³)` gilt `|w_R|² w_R i ∈ L²(ℝ³)`.
3. Aus schwacher `L²`-Konvergenz `g_n i ⇀ g i` (`i : Fin 3`) und gleichmäßiger
   `L⁴`-Schranke `∫ (∑ i, g_n i ^ 2)^2 ≤ C` folgt:
   - `Integrable (fun x => (∑ i, g i x ^ 2) ^ 2)` und
   - `∫ x, (∑ i, g i x ^ 2) ^ 2 ≤ C`.
-/

set_option autoImplicit false
noncomputable section

namespace SSZ.M1

open Filter MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology InnerProductSpace

/-- **Elementare quartische Konvexitätsungleichung in `ℝ³`:**
Für alle Vektoren `v, w : Fin 3 → ℝ` gilt
`(|v|²)² ≥ 4 |w|² (w · v) - 3 (|w|²)²`. -/
theorem vec_fourth_ge_tangent (v w : Fin 3 → ℝ) :
    4 * (∑ i : Fin 3, w i ^ 2) * (∑ i : Fin 3, w i * v i) -
      3 * (∑ i : Fin 3, w i ^ 2) ^ 2 ≤ (∑ i : Fin 3, v i ^ 2) ^ 2 := by
  let a : ℝ := Real.sqrt (∑ i : Fin 3, v i ^ 2)
  let b : ℝ := Real.sqrt (∑ i : Fin 3, w i ^ 2)
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = ∑ i : Fin 3, v i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hb2 : b ^ 2 = ∑ i : Fin 3, w i ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hcs : (∑ i : Fin 3, w i * v i) ^ 2 ≤
      (∑ i : Fin 3, w i ^ 2) * (∑ i : Fin 3, v i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w v
  have hdot : ∑ i : Fin 3, w i * v i ≤ b * a := by
    have hsq : (∑ i : Fin 3, w i * v i) ^ 2 ≤ (b * a) ^ 2 := by
      calc
        (∑ i : Fin 3, w i * v i) ^ 2 ≤ (∑ i : Fin 3, w i ^ 2) * (∑ i : Fin 3, v i ^ 2) := hcs
        _ = b ^ 2 * a ^ 2 := by rw [hb2, ha2]
        _ = (b * a) ^ 2 := by ring
    nlinarith [mul_nonneg hb0 ha0]
  have hpoly : 0 ≤ (a - b) ^ 2 * (a ^ 2 + 2 * a * b + 3 * b ^ 2) := by
    positivity
  have hmain : 4 * b ^ 2 * (b * a) - 3 * b ^ 4 ≤ a ^ 4 := by linarith
  have hmul : 4 * b ^ 2 * (∑ i : Fin 3, w i * v i) ≤ 4 * b ^ 2 * (b * a) :=
    mul_le_mul_of_nonneg_left hdot (by positivity)
  rw [← ha2, ← hb2]
  linarith

/-- Abgeschnittener Vektor `w_R(x) = g(x) · 1_{|g(x)| ≤ R}`. -/
def truncVec (g : Fin 3 → Space → ℝ) (R : ℝ) (i : Fin 3) (x : Space) : ℝ :=
  if ∑ j : Fin 3, g j x ^ 2 ≤ R ^ 2 then g i x else 0

theorem truncVec_sq_sum_le (g : Fin 3 → Space → ℝ) {R : ℝ} (_hR : 0 ≤ R) (x : Space) :
    ∑ i : Fin 3, truncVec g R i x ^ 2 ≤ R ^ 2 := by
  by_cases h : ∑ j : Fin 3, g j x ^ 2 ≤ R ^ 2
  · simp [truncVec, h]
  · simp [truncVec, h]
    positivity

theorem truncVec_sq_sum_eq (g : Fin 3 → Space → ℝ) (R : ℝ) (x : Space) :
    ∑ i : Fin 3, truncVec g R i x ^ 2 =
      if ∑ j : Fin 3, g j x ^ 2 ≤ R ^ 2 then ∑ i : Fin 3, g i x ^ 2 else 0 := by
  by_cases h : ∑ j : Fin 3, g j x ^ 2 ≤ R ^ 2 <;> simp [truncVec, h]

private theorem truncVec_memLp (g : Fin 3 → Space → ℝ) (hg : ∀ i, MemLp (g i) 2 volume)
    (R : ℝ) (i : Fin 3) : MemLp (truncVec g R i) 2 volume := by
  have hmeas_sum : AEStronglyMeasurable (fun x => ∑ j : Fin 3, g j x ^ 2) volume :=
    Finset.aestronglyMeasurable_sum Finset.univ fun j _ => (hg j).aestronglyMeasurable.pow 2
  have hmeas : AEStronglyMeasurable (truncVec g R i) volume := by
    let sm := hmeas_sum.mk (fun x => ∑ j : Fin 3, g j x ^ 2)
    let gm := (hg i).aestronglyMeasurable.mk (g i)
    have hsm : StronglyMeasurable sm := hmeas_sum.stronglyMeasurable_mk
    have hgm : StronglyMeasurable gm := (hg i).aestronglyMeasurable.stronglyMeasurable_mk
    have h_ind : StronglyMeasurable (fun x => if sm x ≤ R ^ 2 then gm x else 0) :=
      hgm.piecewise (measurableSet_le hsm.measurable measurable_const) stronglyMeasurable_const
    refine h_ind.aestronglyMeasurable.congr ?_
    filter_upwards [hmeas_sum.ae_eq_mk, (hg i).aestronglyMeasurable.ae_eq_mk] with x hx1 hx2
    dsimp only [sm, gm, truncVec]
    by_cases h : ∑ j : Fin 3, g j x ^ 2 ≤ R ^ 2 <;> simp [← hx1, ← hx2, h]
  refine (hg i).mono hmeas (Eventually.of_forall fun x => ?_)
  by_cases h : ∑ j : Fin 3, g j x ^ 2 ≤ R ^ 2 <;> simp [truncVec, h]

private theorem truncVec_cubic_memLp (g : Fin 3 → Space → ℝ) (hg : ∀ i, MemLp (g i) 2 volume)
    {R : ℝ} (hR : 0 ≤ R) (i : Fin 3) :
    MemLp (fun x => (∑ j : Fin 3, truncVec g R j x ^ 2) * truncVec g R i x) 2 volume := by
  have htr := truncVec_memLp g hg R
  have hmeas_sum : AEStronglyMeasurable (fun x => ∑ j : Fin 3, truncVec g R j x ^ 2) volume :=
    Finset.aestronglyMeasurable_sum Finset.univ fun j _ => (htr j).aestronglyMeasurable.pow 2
  have hmeas : AEStronglyMeasurable
      (fun x => (∑ j : Fin 3, truncVec g R j x ^ 2) * truncVec g R i x) volume :=
    hmeas_sum.mul (htr i).aestronglyMeasurable
  refine ((htr i).const_mul (R ^ 2)).mono hmeas (Eventually.of_forall fun x => ?_)
  have hle := truncVec_sq_sum_le g hR x
  have hnn : 0 ≤ ∑ j : Fin 3, truncVec g R j x ^ 2 :=
    Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg hnn, abs_of_nonneg (sq_nonneg R)]
  exact mul_le_mul_of_nonneg_right hle (abs_nonneg _)

/-- **Quartische Unterhalbstetigkeit auf abgeschnittenem Gebiet:**
Aus schwacher `L²`-Konvergenz `g_n i ⇀ g i` (`i : Fin 3`) und `∫ (∑ i, g_n i ^ 2)^2 ≤ C`
folgt für jedes `R ≥ 0`: `∫ (∑ i, truncVec g R i ^ 2)^2 ≤ C`. -/
theorem quartic_trunc_le_of_weak_L2
    (gn : ℕ → Fin 3 → Space → ℝ) (g : Fin 3 → Space → ℝ)
    (hgn : ∀ n i, MemLp (gn n i) 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hgn4 : ∀ n, Integrable (fun x => (∑ i : Fin 3, gn n i x ^ 2) ^ 2))
    {C : ℝ} (hC : ∀ n, ∫ x, (∑ i : Fin 3, gn n i x ^ 2) ^ 2 ≤ C)
    (hweak : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪(hgn n i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪(hg i).toLp _, v⟫_ℝ))
    {R : ℝ} (hR : 0 ≤ R) :
    ∫ x, (∑ i : Fin 3, truncVec g R i x ^ 2) ^ 2 ≤ C := by
  let w : Fin 3 → Space → ℝ := truncVec g R
  let test : Fin 3 → Lp ℝ 2 (volume : Measure Space) := fun i =>
    (truncVec_cubic_memLp g hg hR i).toLp _
  have hw_int4 : Integrable (fun x => (∑ i : Fin 3, w i x ^ 2) ^ 2) := by
    have hw_int2 : Integrable (fun x => ∑ i : Fin 3, w i x ^ 2) :=
      integrable_finsetSum Finset.univ fun i _ => by
        simpa [Real.norm_eq_abs, sq_abs] using (truncVec_memLp g hg R i).integrable_sq
    refine (hw_int2.const_mul (R ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
        (truncVec_memLp g hg R i).aestronglyMeasurable.pow 2).pow 2
    · have hnn : 0 ≤ ∑ i : Fin 3, w i x ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (truncVec_sq_sum_le g hR x) hnn
  have hstep : ∀ n : ℕ,
      4 * (∑ i : Fin 3, ⟪test i, (hgn n i).toLp _⟫_ℝ) -
        3 * ∫ x, (∑ i : Fin 3, w i x ^ 2) ^ 2 ≤ C := by
    intro n
    have hinner_eq : ∀ i : Fin 3,
        ⟪test i, (hgn n i).toLp _⟫_ℝ =
          ∫ x, (∑ j : Fin 3, w j x ^ 2) * w i x * gn n i x := by
      intro i
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(truncVec_cubic_memLp g hg hR i).coeFn_toLp,
        (hgn n i).coeFn_toLp] with x hx1 hx2
      dsimp [test]
      rw [hx1, hx2]
      simp [w, mul_comm]
    have hint_prod : ∀ i : Fin 3,
        Integrable (fun x => (∑ j : Fin 3, w j x ^ 2) * w i x * gn n i x) := by
      intro i
      exact ((truncVec_cubic_memLp g hg hR i).integrable_mul (hgn n i)).congr
        (Eventually.of_forall fun x => by simp [w, mul_assoc])
    have hsum_int :
        ∑ i : Fin 3, ∫ x, (∑ j : Fin 3, w j x ^ 2) * w i x * gn n i x =
          ∫ x, (∑ j : Fin 3, w j x ^ 2) * ∑ i : Fin 3, w i x * gn n i x := by
      rw [← integral_finsetSum Finset.univ (fun i _ => hint_prod i)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hpwise : ∀ x,
        4 * ((∑ j : Fin 3, w j x ^ 2) * ∑ i : Fin 3, w i x * gn n i x) -
          3 * (∑ j : Fin 3, w j x ^ 2) ^ 2 ≤ (∑ i : Fin 3, gn n i x ^ 2) ^ 2 := by
      intro x
      have hvec := vec_fourth_ge_tangent (fun i => gn n i x) (fun i => w i x)
      linarith
    have hint_lhs : Integrable (fun x =>
        4 * ((∑ j : Fin 3, w j x ^ 2) * ∑ i : Fin 3, w i x * gn n i x) -
          3 * (∑ j : Fin 3, w j x ^ 2) ^ 2) := by
      refine (Integrable.const_mul ?_ 4).sub (hw_int4.const_mul 3)
      have hsum_eq : (fun x => (∑ j : Fin 3, w j x ^ 2) * ∑ i : Fin 3, w i x * gn n i x) =
          fun x => ∑ i : Fin 3, (∑ j : Fin 3, w j x ^ 2) * w i x * gn n i x := by
        ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq]
      exact integrable_finsetSum Finset.univ fun i _ => hint_prod i
    have hint_le := integral_mono hint_lhs (hgn4 n) hpwise
    rw [integral_sub
      (by
        refine Integrable.const_mul ?_ 4
        have hsum_eq : (fun x => (∑ j : Fin 3, w j x ^ 2) * ∑ i : Fin 3, w i x * gn n i x) =
            fun x => ∑ i : Fin 3, (∑ j : Fin 3, w j x ^ 2) * w i x * gn n i x := by
          ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_eq]
        exact integrable_finsetSum Finset.univ fun i _ => hint_prod i)
      (hw_int4.const_mul 3), integral_const_mul, integral_const_mul] at hint_le
    simp_rw [hinner_eq]
    rw [hsum_int]
    exact (hint_le.trans (hC n))
  have htend : Tendsto
      (fun n => 4 * (∑ i : Fin 3, ⟪test i, (hgn n i).toLp _⟫_ℝ) -
        3 * ∫ x, (∑ i : Fin 3, w i x ^ 2) ^ 2)
      atTop
      (𝓝 (4 * (∑ i : Fin 3, ⟪test i, (hg i).toLp _⟫_ℝ) -
        3 * ∫ x, (∑ i : Fin 3, w i x ^ 2) ^ 2)) := by
    refine ((tendsto_finsetSum Finset.univ fun i _ => ?_).const_mul 4).sub tendsto_const_nhds
    have hsym := hweak i (test i)
    simpa [real_inner_comm] using hsym
  have hlim_le : 4 * (∑ i : Fin 3, ⟪test i, (hg i).toLp _⟫_ℝ) -
      3 * ∫ x, (∑ i : Fin 3, w i x ^ 2) ^ 2 ≤ C :=
    le_of_tendsto htend (Eventually.of_forall hstep)
  have hlim_id : ∑ i : Fin 3, ⟪test i, (hg i).toLp _⟫_ℝ =
      ∫ x, (∑ i : Fin 3, w i x ^ 2) ^ 2 := by
    have hinner_g : ∀ i : Fin 3,
        ⟪test i, (hg i).toLp _⟫_ℝ = ∫ x, (∑ j : Fin 3, w j x ^ 2) * w i x * g i x := by
      intro i
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(truncVec_cubic_memLp g hg hR i).coeFn_toLp,
        (hg i).coeFn_toLp] with x hx1 hx2
      dsimp [test]
      rw [hx1, hx2]
      simp [w, mul_comm]
    have hint_g : ∀ i : Fin 3,
        Integrable (fun x => (∑ j : Fin 3, w j x ^ 2) * w i x * g i x) := by
      intro i
      exact ((truncVec_cubic_memLp g hg hR i).integrable_mul (hg i)).congr
        (Eventually.of_forall fun x => by simp [w, mul_assoc])
    simp_rw [hinner_g]
    rw [← integral_finsetSum Finset.univ (fun i _ => hint_g i)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    by_cases h : ∑ j : Fin 3, g j x ^ 2 ≤ R ^ 2
    · have hwi : ∀ i, w i x = g i x := fun i => by simp [w, truncVec, h]
      simp_rw [hwi]
      have hassoc : (∑ i : Fin 3, (∑ j : Fin 3, g j x ^ 2) * g i x * g i x) =
          (∑ j : Fin 3, g j x ^ 2) * ∑ i : Fin 3, g i x ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hassoc, ← sq]
    · have hwi : ∀ i, w i x = 0 := fun i => by simp [w, truncVec, h]
      simp [hwi]
  rw [hlim_id] at hlim_le
  linarith

/-- **Vollständige quartische Unterhalbstetigkeit aus schwacher `L²`-Konvergenz (P1):**
Aus schwacher `L²`-Konvergenz `g_n i ⇀ g i` (`i : Fin 3`) und gleichmäßiger
`L⁴`-Schranke `∫ (∑ i, g_n i ^ 2)^2 ≤ C` folgt sowohl `Integrable (fun x => (∑ i, g i x ^ 2)^2)`
als auch `∫ x, (∑ i, g i x ^ 2)^2 ≤ C`. -/
theorem quartic_lsc_of_weak_L2
    (gn : ℕ → Fin 3 → Space → ℝ) (g : Fin 3 → Space → ℝ)
    (hgn : ∀ n i, MemLp (gn n i) 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hgn4 : ∀ n, Integrable (fun x => (∑ i : Fin 3, gn n i x ^ 2) ^ 2))
    {C : ℝ} (hC : ∀ n, ∫ x, (∑ i : Fin 3, gn n i x ^ 2) ^ 2 ≤ C)
    (hweak : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪(hgn n i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪(hg i).toLp _, v⟫_ℝ)) :
    Integrable (fun x => (∑ i : Fin 3, g i x ^ 2) ^ 2) ∧
      ∫ x, (∑ i : Fin 3, g i x ^ 2) ^ 2 ≤ C := by
  have hC0 : 0 ≤ C := (integral_nonneg fun x => sq_nonneg _).trans (hC 0)
  let G : Space → ℝ := fun x => (∑ i : Fin 3, g i x ^ 2) ^ 2
  let Fn : ℕ → Space → ℝ := fun n x => (∑ i : Fin 3, truncVec g (n : ℝ) i x ^ 2) ^ 2
  have hG_aem : AEStronglyMeasurable G volume :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      (hg i).aestronglyMeasurable.pow 2).pow 2
  have hFn_aem : ∀ n : ℕ, AEStronglyMeasurable (Fn n) volume := fun n =>
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      (truncVec_memLp g hg (n : ℝ) i).aestronglyMeasurable.pow 2).pow 2
  have hFn_mono : ∀ ⦃n m : ℕ⦄, n ≤ m → ∀ x : Space, Fn n x ≤ Fn m x := by
    intro n m hnm x
    dsimp [Fn]
    rw [truncVec_sq_sum_eq, truncVec_sq_sum_eq]
    by_cases hn : ∑ j : Fin 3, g j x ^ 2 ≤ (n : ℝ) ^ 2
    · have hm : ∑ j : Fin 3, g j x ^ 2 ≤ (m : ℝ) ^ 2 := by
        have hnmr : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hnm
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      simp [hn, hm]
    · simp only [hn, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  have hFn_tendsto : ∀ x : Space,
      Tendsto (fun n : ℕ => ENNReal.ofReal (Fn n x)) atTop (𝓝 (ENNReal.ofReal (G x))) := by
    intro x
    obtain ⟨N, hN⟩ := exists_nat_gt (∑ j : Fin 3, g j x ^ 2)
    let M : ℕ := max N 1
    have hM : ∑ j : Fin 3, g j x ^ 2 ≤ (M : ℝ) ^ 2 := by
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast le_max_right N 1
      have hMN : (N : ℝ) ≤ M := by exact_mod_cast le_max_left N 1
      have hlt : ∑ j : Fin 3, g j x ^ 2 < (M : ℝ) := hN.trans_le hMN
      nlinarith
    refine tendsto_atTop_of_eventually_const (i₀ := M) fun n hn => ?_
    have hnr : ∑ j : Fin 3, g j x ^ 2 ≤ (n : ℝ) ^ 2 := by
      have hMn : (M : ℝ) ≤ n := Nat.cast_le.mpr hn
      have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    dsimp [Fn, G]
    rw [truncVec_sq_sum_eq]
    simp [hnr]
  have hlint_tend : Tendsto (fun n : ℕ => ∫⁻ x, ENNReal.ofReal (Fn n x)) atTop
      (𝓝 (∫⁻ x, ENNReal.ofReal (G x))) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun n => (hFn_aem n).aemeasurable.ennreal_ofReal)
      (Eventually.of_forall fun x n m hnm => ENNReal.ofReal_le_ofReal (hFn_mono hnm x))
      (Eventually.of_forall hFn_tendsto)
  have hlint_step : ∀ n : ℕ, ∫⁻ x, ENNReal.ofReal (Fn n x) ≤ ENNReal.ofReal C := by
    intro n
    have hFn_int : Integrable (Fn n) := by
      have hw_int2 : Integrable (fun x => ∑ i : Fin 3, truncVec g (n : ℝ) i x ^ 2) :=
        integrable_finsetSum Finset.univ fun i _ => by
          simpa [Real.norm_eq_abs, sq_abs] using (truncVec_memLp g hg (n : ℝ) i).integrable_sq
      refine (hw_int2.const_mul ((n : ℝ) ^ 2)).mono' (hFn_aem n) (Eventually.of_forall fun x => ?_)
      have hnn : 0 ≤ ∑ i : Fin 3, truncVec g (n : ℝ) i x ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      dsimp [Fn]
      rw [abs_of_nonneg (sq_nonneg _), sq]
      exact mul_le_mul_of_nonneg_right (truncVec_sq_sum_le g (Nat.cast_nonneg n) x) hnn
    rw [← ofReal_integral_eq_lintegral_ofReal hFn_int (Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (quartic_trunc_le_of_weak_L2 gn g hgn hg hgn4 hC hweak (Nat.cast_nonneg n))
  have hlint_le : ∫⁻ x, ENNReal.ofReal (G x) ≤ ENNReal.ofReal C :=
    le_of_tendsto hlint_tend (Eventually.of_forall hlint_step)
  have hG_int : Integrable G := by
    refine ⟨hG_aem, ?_⟩
    have hnnnorm : (fun x => ‖G x‖ₑ) = fun x => ENNReal.ofReal (G x) := by
      ext x
      have hnn : 0 ≤ G x := sq_nonneg _
      rw [← ofReal_norm, Real.norm_of_nonneg hnn]
    rw [HasFiniteIntegral, hnnnorm]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hG_int, ?_⟩
  have hG_nn : 0 ≤ᵐ[volume] G := Eventually.of_forall fun _ => sq_nonneg _
  rw [← ENNReal.ofReal_le_ofReal_iff hC0,
    ofReal_integral_eq_lintegral_ofReal hG_int hG_nn]
  exact hlint_le

end SSZ.M1

#print axioms SSZ.M1.vec_fourth_ge_tangent
#print axioms SSZ.M1.quartic_trunc_le_of_weak_L2
#print axioms SSZ.M1.quartic_lsc_of_weak_L2
