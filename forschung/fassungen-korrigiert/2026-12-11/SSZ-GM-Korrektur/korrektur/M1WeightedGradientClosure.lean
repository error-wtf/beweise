/-
  M1WeightedGradientClosure.lean — P2/P3 Gewichteter Gradientenschluss für T08

  Beweist ohne vorausgesetzte Normkonvergenz:
  1. `safeField_limit_of_ae`: `SafeField`-Schranken `1/4 ≤ exp(y) ≤ 4` übertragen sich
     auf f.ü.-Grenzwerte.
  2. `weightedGrad_weak_limit_id`: Aus `yₙ → y` f.ü., `SafeField yₙ`,
     `yₙ.grad i ⇀ gy i` in `L²` und `weightedGrad yₙ i ⇀ zLim i` in `L²` folgt
     `zLim i = exp(y/2) * gy i` f.ü. mittels dominierter Konvergenz auf Testfunktionen.
  3. `weightedGrad_lsc_and_midpoint`: Quartische Unterhalbstetigkeit (`M1QuarticLSC`)
     für `Zₙ = exp(yₙ/2) ∇yₙ` sowie für die Mittelpunkte `(Zₙ + Z)/2`.
  4. `weightedGrad_strong_L4_of_norm_tendsto`: Wendet `strong_L4_of_weak_lsc_and_norm`
     (`M1ClarksonL4`) auf `Zₙ` und `Z` an und folgert `∫ (∑ i, (Zₙ i - Z i)²)² → 0`.
-/

import korrektur.M1CubicFieldCompactness
import korrektur.M1QuarticLSC
import korrektur.M1ClarksonL4

namespace SSZ.M1

open SSZPaper.Korrektur.Analytic
open MeasureTheory Filter Topology
open scoped InnerProductSpace

noncomputable section

/-! ### 1. Erhaltung von `SafeField` im f.ü.-Grenzwert -/

theorem safeField_limit_of_ae
    (yn : ℕ → SegmentProfile) (y : Space → ℝ)
    (hSafe : ∀ n, SafeField (yn n))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n => (yn n).y x) atTop (𝓝 (y x))) :
    ∀ᵐ x ∂volume, (1 / 4 : ℝ) ≤ Real.exp (y x) ∧ Real.exp (y x) ≤ 4 := by
  have hall : ∀ᵐ x ∂volume, ∀ n, (1 / 4 : ℝ) ≤ Real.exp ((yn n).y x) ∧ Real.exp ((yn n).y x) ≤ 4 :=
    ae_all_iff.mpr fun n => hSafe n
  filter_upwards [hae, hall] with x hx hxn
  have hexp : Tendsto (fun n => Real.exp ((yn n).y x)) atTop (𝓝 (Real.exp (y x))) :=
    (Real.continuous_exp.tendsto (y x)).comp hx
  exact ⟨ge_of_tendsto hexp (Eventually.of_forall fun n => (hxn n).1),
    le_of_tendsto hexp (Eventually.of_forall fun n => (hxn n).2)⟩

/-! ### 2. Grenzwertidentifikation für `Zₙ = exp(yₙ/2) ∇yₙ` -/

private theorem exp_half_aem (y : SegmentProfile) :
    AEStronglyMeasurable (fun x => Real.exp (y.y x / 2)) volume :=
  ((Real.continuous_exp.measurable.comp (measurable_id.div_const 2)).comp_aemeasurable
    y.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable

private theorem exp_half_le_two {y : SegmentProfile} (hSafe : SafeField y) :
    ∀ᵐ x ∂volume, Real.exp (y.y x / 2) ≤ 2 := by
  filter_upwards [hSafe] with x hx
  have hsq : (Real.exp (y.y x / 2)) ^ 2 = Real.exp (y.y x) := by
    rw [← Real.exp_nat_mul]; ring_nf
  nlinarith [hx.2, Real.exp_pos (y.y x / 2)]

private theorem exp_half_mul_memLp2 {y : SegmentProfile} (hSafe : SafeField y)
    {w : Space → ℝ} (hw : MemLp w 2 volume) :
    MemLp (fun x => Real.exp (y.y x / 2) * w x) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x => Real.exp (y.y x / 2) * w x) volume :=
    (exp_half_aem y).mul hw.aestronglyMeasurable
  refine (hw.norm.const_mul 2).mono' hmeas ?_
  filter_upwards [exp_half_le_two hSafe] with x hexp
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)

private theorem weightedGrad_memLp2 {y : SegmentProfile} (hSafe : SafeField y) (i : Fin 3) :
    MemLp (weightedGrad y i) 2 volume := by
  unfold weightedGrad
  exact exp_half_mul_memLp2 hSafe (y.gradL2 i)

/-- **P3 (Gewichteter Gradient):** Schwache `L²`-Grenzwertidentifikation für
`Zₙ = exp(yₙ/2) ∇yₙ`. -/
theorem weightedGrad_weak_limit_id
    (yn : ℕ → SegmentProfile) (y : SegmentProfile)
    (hSafe : ∀ n, SafeField (yn n)) (hSafe_lim : SafeField y)
    (hy_ae : ∀ᵐ x ∂volume, Tendsto (fun n => (yn n).y x) atTop (𝓝 (y.y x)))
    (gyLim zLim : Fin 3 → Lp ℝ 2 (volume : Measure Space))
    (hgrad_bd : ∀ i : Fin 3, ∃ M : ℝ, ∀ n, ‖((yn n).gradL2 i).toLp _‖ ≤ M)
    (hy_grad_weak : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪((yn n).gradL2 i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪gyLim i, v⟫_ℝ))
    (hz_weak : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ∫ x, weightedGrad (yn n) i x * v x) atTop (𝓝 ⟪zLim i, v⟫_ℝ)) :
    ∀ i : Fin 3, ∀ᵐ x ∂volume, zLim i x = Real.exp (y.y x / 2) * gyLim i x := by
  intro i
  have hmem_z : MemLp (fun x => Real.exp (y.y x / 2) * gyLim i x) 2 volume :=
    exp_half_mul_memLp2 hSafe_lim (Lp.memLp (gyLim i))
  have hinner_eq : ∀ v : Lp ℝ 2 (volume : Measure Space),
      ⟪zLim i, v⟫_ℝ = ⟪hmem_z.toLp _, v⟫_ℝ := by
    intro v
    have h1 := hz_weak i v
    have hmem_wn : ∀ n, MemLp (fun x => Real.exp ((yn n).y x / 2) * v x) 2 volume :=
      fun n => exp_half_mul_memLp2 (hSafe n) (Lp.memLp v)
    have hmem_w : MemLp (fun x => Real.exp (y.y x / 2) * v x) 2 volume :=
      exp_half_mul_memLp2 hSafe_lim (Lp.memLp v)
    have hw_strong : Tendsto (fun n => (hmem_wn n).toLp _) atTop (𝓝 (hmem_w.toLp _)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsq_tend : Tendsto (fun n => ∫ x, ((Real.exp ((yn n).y x / 2) - Real.exp (y.y x / 2)) * v x) ^ 2)
          atTop (𝓝 0) := by
        have hdc : Tendsto (fun n => ∫ x, ((Real.exp ((yn n).y x / 2) - Real.exp (y.y x / 2)) * v x) ^ 2)
            atTop (𝓝 (∫ _ : Space, (0 : ℝ))) :=
          tendsto_integral_of_dominated_convergence (fun x => 16 * (v x) ^ 2) ?_ ?_ ?_ ?_
        · simpa using hdc
        · intro n
          exact (((exp_half_aem (yn n)).sub (exp_half_aem y)).mul (Lp.aestronglyMeasurable v)).pow 2
        · simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp v).integrable_sq.const_mul 16
        · intro n
          filter_upwards [exp_half_le_two (hSafe n), exp_half_le_two hSafe_lim] with x e1 e2
          have hdiff : |Real.exp ((yn n).y x / 2) - Real.exp (y.y x / 2)| ≤ 4 := by
            have p1 : 0 ≤ Real.exp ((yn n).y x / 2) := (Real.exp_pos _).le
            have p2 : 0 ≤ Real.exp (y.y x / 2) := (Real.exp_pos _).le
            rw [abs_le]; constructor <;> linarith
          rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, ← sq_abs (Real.exp _ - Real.exp _)]
          exact mul_le_mul_of_nonneg_right
            (by nlinarith [abs_nonneg (Real.exp ((yn n).y x / 2) - Real.exp (y.y x / 2))]) (sq_nonneg _)
        · filter_upwards [hy_ae] with x hx
          have hexp : Tendsto (fun n => Real.exp ((yn n).y x / 2)) atTop (𝓝 (Real.exp (y.y x / 2))) :=
            (Real.continuous_exp.tendsto _).comp (hx.div_const 2)
          have hsub : Tendsto (fun n => ((Real.exp ((yn n).y x / 2) - Real.exp (y.y x / 2)) * v x) ^ 2)
              atTop (𝓝 (((Real.exp (y.y x / 2) - Real.exp (y.y x / 2)) * v x) ^ 2)) :=
            ((hexp.sub tendsto_const_nhds).mul tendsto_const_nhds).pow 2
          simpa using hsub
      have hnorm_eq : ∀ n, ‖(hmem_wn n).toLp _ - hmem_w.toLp _‖ ^ 2 =
          ∫ x, ((Real.exp ((yn n).y x / 2) - Real.exp (y.y x / 2)) * v x) ^ 2 := by
        intro n
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hmem_wn n).toLp _) (hmem_w.toLp _),
          (hmem_wn n).coeFn_toLp, hmem_w.coeFn_toLp] with x hsubx hx1 hx2
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hsubx, Pi.sub_apply, hx1, hx2]
        ring
      have hsq0 : Tendsto (fun n => ‖(hmem_wn n).toLp _ - hmem_w.toLp _‖ ^ 2) atTop (𝓝 0) := by
        simpa [hnorm_eq] using hsq_tend
      have hsqrt : Tendsto (fun n => √(‖(hmem_wn n).toLp _ - hmem_w.toLp _‖ ^ 2)) atTop (𝓝 √0) :=
        (Real.continuous_sqrt.tendsto 0).comp hsq0
      rw [Real.sqrt_zero] at hsqrt
      exact hsqrt.congr (fun n => Real.sqrt_sq (norm_nonneg _))
    obtain ⟨M, hM⟩ := hgrad_bd i
    have h2 : Tendsto (fun n => ∫ x, weightedGrad (yn n) i x * v x) atTop
        (𝓝 ⟪gyLim i, hmem_w.toLp _⟫_ℝ) := by
      have hid : ∀ n, ∫ x, weightedGrad (yn n) i x * v x =
          ⟪((yn n).gradL2 i).toLp _, (hmem_wn n).toLp _⟫_ℝ := by
        intro n
        rw [L2.inner_def]
        refine (integral_congr_ae ?_).symm
        filter_upwards [((yn n).gradL2 i).coeFn_toLp, (hmem_wn n).coeFn_toLp] with x hx1 hx2
        simp only [RCLike.inner_apply, conj_trivial]
        rw [hx1, hx2]
        unfold weightedGrad
        ring
      simp_rw [hid]
      have hsplit : ∀ n, ⟪((yn n).gradL2 i).toLp _, (hmem_wn n).toLp _⟫_ℝ - ⟪gyLim i, hmem_w.toLp _⟫_ℝ =
          ⟪((yn n).gradL2 i).toLp _, (hmem_wn n).toLp _ - hmem_w.toLp _⟫_ℝ +
          (⟪((yn n).gradL2 i).toLp _, hmem_w.toLp _⟫_ℝ - ⟪gyLim i, hmem_w.toLp _⟫_ℝ) := by
        intro n; rw [inner_sub_right]; ring
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hw_m := Metric.tendsto_atTop.mp (tendsto_iff_norm_sub_tendsto_zero.mp hw_strong)
        (ε / (2 * (max M 1))) (div_pos hε (by positivity))
      have hg_m := Metric.tendsto_atTop.mp (hy_grad_weak i (hmem_w.toLp _)) (ε / 2) (half_pos hε)
      obtain ⟨N1, hN1⟩ := hw_m
      obtain ⟨N2, hN2⟩ := hg_m
      refine ⟨max N1 N2, fun n hn => ?_⟩
      rw [Real.dist_eq, hsplit n]
      have t1 : |⟪((yn n).gradL2 i).toLp _, (hmem_wn n).toLp _ - hmem_w.toLp _⟫_ℝ| < ε / 2 := by
        calc |⟪((yn n).gradL2 i).toLp _, (hmem_wn n).toLp _ - hmem_w.toLp _⟫_ℝ|
            ≤ ‖((yn n).gradL2 i).toLp _‖ * ‖(hmem_wn n).toLp _ - hmem_w.toLp _‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ max M 1 * ‖(hmem_wn n).toLp _ - hmem_w.toLp _‖ :=
              mul_le_mul_of_nonneg_right ((hM n).trans (le_max_left _ _)) (norm_nonneg _)
          _ < max M 1 * (ε / (2 * (max M 1))) := by
              have := hN1 n (le_trans (le_max_left _ _) hn)
              simp only [Real.dist_eq, sub_zero, abs_norm] at this
              exact mul_lt_mul_of_pos_left this (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
          _ = ε / 2 := by
              have hne : max M 1 ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
              field_simp
      have t2 : |⟪((yn n).gradL2 i).toLp _, hmem_w.toLp _⟫_ℝ - ⟪gyLim i, hmem_w.toLp _⟫_ℝ| < ε / 2 := by
        simpa [Real.dist_eq] using hN2 n (le_trans (le_max_right _ _) hn)
      calc |⟪((yn n).gradL2 i).toLp _, (hmem_wn n).toLp _ - hmem_w.toLp _⟫_ℝ +
              (⟪((yn n).gradL2 i).toLp _, hmem_w.toLp _⟫_ℝ - ⟪gyLim i, hmem_w.toLp _⟫_ℝ)|
          ≤ |⟪((yn n).gradL2 i).toLp _, (hmem_wn n).toLp _ - hmem_w.toLp _⟫_ℝ| +
            |⟪((yn n).gradL2 i).toLp _, hmem_w.toLp _⟫_ℝ - ⟪gyLim i, hmem_w.toLp _⟫_ℝ| :=
            abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add t1 t2
        _ = ε := add_halves ε
    have huniq := tendsto_nhds_unique h1 h2
    rw [huniq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hmem_w.coeFn_toLp, hmem_z.coeFn_toLp] with x hx2 hx3
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx2, hx3]
    ring
  have heq_Lp : zLim i = hmem_z.toLp _ := by
    apply ext_inner_right ℝ
    intro v
    exact hinner_eq v
  have hcoe := hmem_z.coeFn_toLp
  rw [← heq_Lp] at hcoe
  exact hcoe

/-! ### 3. Quartische Unterhalbstetigkeit & Clarkson-Schluss für `Zₙ` -/

theorem weightedGrad_lsc_and_midpoint
    (yn : ℕ → SegmentProfile) (y : SegmentProfile)
    (hSafe : ∀ n, SafeField (yn n)) (hSafe_lim : SafeField y)
    (hgn4 : ∀ n, Integrable (fun x => (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2))
    {C : ℝ} (hC : ∀ n, ∫ x, (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2 ≤ C)
    (hweak : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪(weightedGrad_memLp2 (hSafe n) i).toLp _, v⟫_ℝ) atTop
        (𝓝 ⟪(weightedGrad_memLp2 hSafe_lim i).toLp _, v⟫_ℝ)) :
    Integrable (fun x => (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) ∧
      ∫ x, (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2 ≤ C ∧
      (∀ (L : ℝ), (∀ n, ∫ x, (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2 ≤ L) →
        ∫ x, (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2 ≤ L) := by
  have hlsc := quartic_lsc_of_weak_L2 (fun n i => weightedGrad (yn n) i) (fun i => weightedGrad y i)
    (fun n i => weightedGrad_memLp2 (hSafe n) i) (fun i => weightedGrad_memLp2 hSafe_lim i)
    hgn4 hC hweak
  refine ⟨hlsc.1, hlsc.2, fun L hL => ?_⟩
  exact (quartic_lsc_of_weak_L2 (fun n i => weightedGrad (yn n) i) (fun i => weightedGrad y i)
    (fun n i => weightedGrad_memLp2 (hSafe n) i) (fun i => weightedGrad_memLp2 hSafe_lim i)
    hgn4 hL hweak).2

theorem weightedGrad_strong_L4_of_norm_tendsto
    (yn : ℕ → SegmentProfile) (y : SegmentProfile)
    (hSafe : ∀ n, SafeField (yn n)) (hSafe_lim : SafeField y)
    (hgn4 : ∀ n, Integrable (fun x => (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2))
    (hweak : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪(weightedGrad_memLp2 (hSafe n) i).toLp _, v⟫_ℝ) atTop
        (𝓝 ⟪(weightedGrad_memLp2 hSafe_lim i).toLp _, v⟫_ℝ))
    (htend : Tendsto (fun n => ∫ x, (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2) atTop
      (𝓝 (∫ x, (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2))) :
    Tendsto (fun n => ∫ x, (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2)
      atTop (𝓝 0) := by
  have hg4 : Integrable (fun x => (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
    have hbd : ∀ n, ∫ x, (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2 ≤
        (∫ x, (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) + 1 +
        (∑ k ∈ Finset.range N, ∫ x, (∑ i : Fin 3, weightedGrad (yn k) i x ^ 2) ^ 2) := by
      intro n
      by_cases hn : n < N
      · have hle : ∫ x, (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2 ≤
            ∑ k ∈ Finset.range N, ∫ x, (∑ i : Fin 3, weightedGrad (yn k) i x ^ 2) ^ 2 :=
          Finset.single_le_sum
            (f := fun k => ∫ x, (∑ i : Fin 3, weightedGrad (yn k) i x ^ 2) ^ 2)
            (fun k _ => integral_nonneg fun _ => sq_nonneg _)
            (Finset.mem_range.mpr hn)
        have hnn : 0 ≤ ∫ x, (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2 :=
          integral_nonneg fun _ => sq_nonneg _
        linarith
      · have hlt := hN n (not_lt.mp hn)
        rw [Real.dist_eq, abs_lt] at hlt
        have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, ∫ x, (∑ i : Fin 3, weightedGrad (yn k) i x ^ 2) ^ 2 :=
          Finset.sum_nonneg fun k _ => integral_nonneg fun _ => sq_nonneg _
        linarith
    exact (quartic_lsc_of_weak_L2 (fun n i => weightedGrad (yn n) i) (fun i => weightedGrad y i)
      (fun n i => weightedGrad_memLp2 (hSafe n) i) (fun i => weightedGrad_memLp2 hSafe_lim i)
      hgn4 hbd hweak).1
  have hmid_mem : ∀ n i, MemLp (fun x => (weightedGrad (yn n) i x + weightedGrad y i x) / 2) 2 volume := by
    intro n i
    have h := ((weightedGrad_memLp2 (hSafe n) i).add (weightedGrad_memLp2 hSafe_lim i)).const_mul (1 / 2)
    simpa [div_eq_mul_inv, mul_comm] using h
  have hdiff_mem : ∀ n i, MemLp (fun x => (weightedGrad (yn n) i x - weightedGrad y i x) / 2) 2 volume := by
    intro n i
    have h := ((weightedGrad_memLp2 (hSafe n) i).sub (weightedGrad_memLp2 hSafe_lim i)).const_mul (1 / 2)
    simpa [div_eq_mul_inv, mul_comm] using h
  have hmid4_all : ∀ n, Integrable (fun x => (∑ i : Fin 3, ((weightedGrad (yn n) i x + weightedGrad y i x) / 2) ^ 2) ^ 2) := by
    intro n
    have hdom : Integrable (fun x =>
        (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2 +
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) :=
      (hgn4 n).add hg4
    have hmeas : AEStronglyMeasurable (fun x =>
        (∑ i : Fin 3, ((weightedGrad (yn n) i x + weightedGrad y i x) / 2) ^ 2) ^ 2) volume :=
      (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
        (hmid_mem n i).aestronglyMeasurable.pow 2).pow 2
    refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum1 : ∑ i : Fin 3, ((weightedGrad (yn n) i x + weightedGrad y i x) / 2) ^ 2 ≤
        (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) / 2 + (∑ i : Fin 3, weightedGrad y i x ^ 2) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (weightedGrad (yn n) i x - weightedGrad y i x)]
    have hnn1 : 0 ≤ ∑ i : Fin 3, ((weightedGrad (yn n) i x + weightedGrad y i x) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ hnn1 hsum1 2
    nlinarith [sq_nonneg ((∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) - (∑ i : Fin 3, weightedGrad y i x ^ 2))]
  have hdiff4_all : ∀ n, Integrable (fun x => (∑ i : Fin 3, ((weightedGrad (yn n) i x - weightedGrad y i x) / 2) ^ 2) ^ 2) := by
    intro n
    have hdom : Integrable (fun x =>
        (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2 +
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) :=
      (hgn4 n).add hg4
    have hmeas : AEStronglyMeasurable (fun x =>
        (∑ i : Fin 3, ((weightedGrad (yn n) i x - weightedGrad y i x) / 2) ^ 2) ^ 2) volume :=
      (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
        (hdiff_mem n i).aestronglyMeasurable.pow 2).pow 2
    refine hdom.mono' hmeas (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum1 : ∑ i : Fin 3, ((weightedGrad (yn n) i x - weightedGrad y i x) / 2) ^ 2 ≤
        (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) / 2 + (∑ i : Fin 3, weightedGrad y i x ^ 2) / 2 := by
      rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (weightedGrad (yn n) i x + weightedGrad y i x)]
    have hnn1 : 0 ≤ ∑ i : Fin 3, ((weightedGrad (yn n) i x - weightedGrad y i x) / 2) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ hnn1 hsum1 2
    nlinarith [sq_nonneg ((∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) - (∑ i : Fin 3, weightedGrad y i x ^ 2))]
  refine strong_L4_of_weak_lsc_and_norm
    (fun n i => weightedGrad (yn n) i) (fun i => weightedGrad y i)
    hgn4 hg4 hmid4_all hdiff4_all htend ?_
  intro ε hε
  by_contra hnot
  have hfreq : ∀ N : ℕ, ∃ n ≥ N,
      ∫ x, (∑ i : Fin 3, ((weightedGrad (yn n) i x + weightedGrad y i x) / 2) ^ 2) ^ 2 <
        (∫ x, (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) - ε := by
    intro N
    by_contra hN
    push Not at hN
    exact hnot (eventually_atTop.mpr ⟨N, hN⟩)
  choose next hnext_ge hnext_lt using hfreq
  let sub : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hsub_mono : StrictMono sub := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (sub k)) (hnext_ge (sub k + 1))
  have hsub_le : ∀ k, ∫ x, (∑ i : Fin 3, ((weightedGrad (yn (sub k)) i x + weightedGrad y i x) / 2) ^ 2) ^ 2 ≤
      (∫ x, (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) - ε := by
    intro k
    cases k with
    | zero => exact (hnext_lt 0).le
    | succ k => exact (hnext_lt (sub k + 1)).le
  have hweak_mid : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun k => ⟪(hmid_mem (sub k) i).toLp _, v⟫_ℝ) atTop
        (𝓝 ⟪(weightedGrad_memLp2 hSafe_lim i).toLp _, v⟫_ℝ) := by
    intro i v
    have heq_n : ∀ k, ⟪(hmid_mem (sub k) i).toLp _, v⟫_ℝ =
        (⟪(weightedGrad_memLp2 (hSafe (sub k)) i).toLp _, v⟫_ℝ +
         ⟪(weightedGrad_memLp2 hSafe_lim i).toLp _, v⟫_ℝ) / 2 := by
      intro k
      rw [L2.inner_def, L2.inner_def, L2.inner_def]
      have h12 : (∫ x, ⟪((weightedGrad_memLp2 (hSafe (sub k)) i).toLp _ : Space → ℝ) x, v x⟫_ℝ) +
          (∫ x, ⟪((weightedGrad_memLp2 hSafe_lim i).toLp _ : Space → ℝ) x, v x⟫_ℝ) =
          ∫ x, (⟪((weightedGrad_memLp2 (hSafe (sub k)) i).toLp _ : Space → ℝ) x, v x⟫_ℝ +
            ⟪((weightedGrad_memLp2 hSafe_lim i).toLp _ : Space → ℝ) x, v x⟫_ℝ) :=
        (integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)).symm
      rw [h12, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [(hmid_mem (sub k) i).coeFn_toLp,
        (weightedGrad_memLp2 (hSafe (sub k)) i).coeFn_toLp,
        (weightedGrad_memLp2 hSafe_lim i).coeFn_toLp] with x hx1 hx2 hx3
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hx1, hx2, hx3]
      ring
    simp_rw [heq_n]
    have hw := (hweak i v).comp hsub_mono.tendsto_atTop
    have hc : Tendsto (fun _ : ℕ => ⟪(weightedGrad_memLp2 hSafe_lim i).toLp _, v⟫_ℝ) atTop
        (𝓝 ⟪(weightedGrad_memLp2 hSafe_lim i).toLp _, v⟫_ℝ) := tendsto_const_nhds
    simpa using (hw.add hc).div_const 2
  have hlsc_contr := (quartic_lsc_of_weak_L2
    (fun k i x => (weightedGrad (yn (sub k)) i x + weightedGrad y i x) / 2)
    (fun i => weightedGrad y i)
    (fun k => hmid_mem (sub k)) (fun i => weightedGrad_memLp2 hSafe_lim i)
    (fun k => hmid4_all (sub k)) hsub_le hweak_mid).2
  linarith

end

end SSZ.M1

#print axioms SSZ.M1.safeField_limit_of_ae
#print axioms SSZ.M1.weightedGrad_weak_limit_id
#print axioms SSZ.M1.weightedGrad_lsc_and_midpoint
#print axioms SSZ.M1.weightedGrad_strong_L4_of_norm_tendsto
