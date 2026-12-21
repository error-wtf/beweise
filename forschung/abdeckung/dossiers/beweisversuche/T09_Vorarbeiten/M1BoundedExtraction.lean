import korrektur.M1BoundedMinimizer
import korrektur.M1CapTightness

/-!
# M1BoundedExtraction — Extraktion der Grenzprofile und globaler Minimierer unter `BoundedField d M` (T09)

Dieses Modul verknüpft `M1SchwacheKompaktheit.hilbert_tuple_bounded_seq_weak_subseq`,
`M1H1Compactness.h1_tight_weak_implies_strong_L2`, die lokale f.ü.-Diagonalfolge für
`L^∞`-beschränkte `SegmentProfile`-Folgen und `M1BoundedMinimizer.bounded_quartic_global_min_of_limits`
zu dem vollständigen Satz `bounded_tight_quartic_global_min`:

Jede straffe (`tight`) Minimierungsfolge in `QuarticDomain p` mit gleichmäßiger Feldschranke
`BoundedField d M` und positiver Mindestmasse `m₀ > 0` liefert einen globalen Minimierer.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace SSZ.M1

noncomputable section

private theorem measurableSet_euBall_b (a : Space) (R : ℝ) : MeasurableSet (EuBall a R) := by
  have hcont : Continuous (fun x : Space => Esq (x - a)) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).sub continuous_const).pow 2
  exact isOpen_lt hcont continuous_const |>.measurableSet

private theorem toLp_coeFn_eq_b (f : Lp ℝ 2 (volume : Measure Space)) :
    (Lp.memLp f).toLp f = f := by
  ext1; exact (Lp.memLp f).coeFn_toLp

private theorem exists_subseq_ae_of_L2_tendsto_b {g : ℕ → Space → ℝ} {h : Space → ℝ}
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) volume)
    (hh_meas : AEStronglyMeasurable h volume)
    (hsq_int : ∀ n, Integrable (fun x => (g n x - h x) ^ 2) volume)
    (htend : Tendsto (fun n => ∫ x, (g n x - h x) ^ 2) atTop (𝓝 0)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ᵐ x ∂volume, Tendsto (fun k => g (χ k) x) atTop (𝓝 (h x)) := by
  have hfreq : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∫ x, (g n x - h x) ^ 2 < (1 / 2 : ℝ) ^ k := fun k => by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at h1
    exact h1
  choose N_of hN_of using hfreq
  let χ : ℕ → ℕ := Nat.rec (N_of 0) (fun k prev => max (prev + 1) (N_of (k + 1)))
  have hχ_mono : StrictMono χ := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (χ k)) (le_max_left _ _)
  have hχ_bd : ∀ k, ∫ x, (g (χ k) x - h x) ^ 2 < (1 / 2 : ℝ) ^ k := fun k => by
    cases k with
    | zero => exact hN_of 0 (N_of 0) le_rfl
    | succ k => exact hN_of (k + 1) _ (le_max_right _ _)
  have htsum_lt : (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal ((g (χ k) x - h x) ^ 2)) < ⊤ := by
    have hle : ∀ k, ∫⁻ x, ENNReal.ofReal ((g (χ k) x - h x) ^ 2) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hsq_int (χ k))
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hχ_bd k).le
    have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) hgeom
  have hf_aem : ∀ k, AEMeasurable (fun x => ENNReal.ofReal ((g (χ k) x - h x) ^ 2)) volume :=
    fun k => ENNReal.measurable_ofReal.comp_aemeasurable
      (((hg_meas (χ k)).sub hh_meas).aemeasurable.pow_const 2)
  have hlint_sum : ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal ((g (χ k) x - h x) ^ 2) < ⊤ := by
    rw [lintegral_tsum hf_aem]; exact htsum_lt
  have hae_fin : ∀ᵐ x ∂volume, (∑' k : ℕ, ENNReal.ofReal ((g (χ k) x - h x) ^ 2)) ≠ ⊤ :=
    (ae_lt_top' (AEMeasurable.tsum hf_aem) hlint_sum.ne).mono fun _ h => h.ne
  refine ⟨χ, hχ_mono, ?_⟩
  filter_upwards [hae_fin] with x hx
  have hsumm : Summable (fun k : ℕ => (g (χ k) x - h x) ^ 2) := by
    have h0 := ENNReal.summable_toReal hx
    simp only [ENNReal.toReal_ofReal (sq_nonneg _)] at h0
    exact h0
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsumm.tendsto_atTop_zero
  simp only [Real.sqrt_zero] at hsqrt
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (hsqrt.congr fun k => by simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs])

set_option maxHeartbeats 1600000 in
/-- Lokale f.ü.-Diagonalfolge für `L^∞`-beschränkte `SegmentProfile`-Folgen (`|y_n| ≤ L` f.ü.). -/
theorem exists_local_ae_subseq_of_Linf_bound {L G_max : ℝ}
    (hL : 0 < L) (hG_pos : 0 < G_max)
    (y : ℕ → SegmentProfile)
    (hbd : ∀ n, ∀ᵐ x ∂(volume : Measure Space), |(y n).y x| ≤ L)
    (hG : ∀ n (i : Fin 3), ∫ x, (y n).grad i x ^ 2 ≤ G_max)
    (gLim : Fin 3 → Lp ℝ 2 (volume : Measure Space))
    (hw_g : ∀ i v, Tendsto (fun n => inner ℝ (((y n).gradL2 i).toLp _) v) atTop (𝓝 (inner ℝ (gLim i) v))) :
    ∃ (ψ : ℕ → ℕ) (yLim : SegmentProfile),
      StrictMono ψ ∧
      (∀ᵐ x ∂(volume : Measure Space), Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 (yLim.y x))) ∧
      (∀ i v, Tendsto (fun k => inner ℝ (((y (ψ k)).gradL2 i).toLp _) v) atTop (𝓝 (inner ℝ (gLim i) v))) ∧
      (∀ i, yLim.grad i =ᵐ[volume] gLim i) := by
  classical
  obtain ⟨C_W, hCW, hW⟩ := radialWindow_bound
  have hstep : ∀ (R : ℕ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ σ : ℕ → ℕ, StrictMono σ ∧
        ∃ f : Space → ℝ, AEStronglyMeasurable f volume ∧
          ∀ᵐ x ∂(volume : Measure Space), x ∈ EuBall 0 ((R : ℝ) + 1) →
            Tendsto (fun k => (y (τ (σ k))).y x) atTop (𝓝 (f x)) := by
    intro R τ _
    let rad : ℝ := (R : ℝ) + 1
    have hrad : 0 < rad := by positivity
    let m := radialMask 0 rad hrad
    let u (k : ℕ) := maskedField m (y (τ k))
    have hfin_ball : volume (EuBall (0 : Space) (2 * rad)) < ⊤ := by
      have hsub : EuBall (0 : Space) (2 * rad) ⊆
          Set.univ.pi fun _ : Fin 3 => Set.Icc (-(2 * rad)) (2 * rad) := by
        intro x hx i _
        have hi : x i ^ 2 ≤ Esq (x - 0) := by
          unfold Esq
          simpa using Finset.single_le_sum (f := fun j => (x j - 0) ^ 2)
            (fun j _ => sq_nonneg _) (Finset.mem_univ i)
        have hlt : x i ^ 2 < (2 * rad) ^ 2 := lt_of_le_of_lt hi hx
        exact abs_le.mp (abs_le_of_sq_le_sq hlt.le (by positivity))
      refine lt_of_le_of_lt (measure_mono hsub) ?_
      rw [show (volume : Measure Space) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl,
        Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => by simp [Real.volume_Icc]
    have hsupp_u : ∀ k x, x ∉ EuBall (0 : Space) (2 * rad) → (u k).y x = 0 := fun k x hx => by
      change m.a x * (y (τ k)).y x = 0
      rw [(radialMask_outside (a := 0) hrad hx).1, zero_mul]
    have hu_abs : ∀ k, ∀ᵐ x ∂(volume : Measure Space), |(u k).y x| ≤ L := fun k => by
      filter_upwards [hbd (τ k)] with x hx
      change |m.a x * (y (τ k)).y x| ≤ L
      have hmb := m.bounds x
      rw [abs_mul, abs_of_nonneg hmb.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hmb.2).trans hx
    have hdom_L : Integrable (fun x => (EuBall (0 : Space) (2 * rad)).indicator (fun _ => L ^ 2) x) volume :=
      (integrable_indicator_iff (measurableSet_euBall_b 0 (2 * rad))).mpr
        (integrableOn_const (hs := hfin_ball.ne))
    have huL2 : ∀ k, MemLp (u k).y 2 volume := fun k => by
      refine memLp_two_iff_integrable_sq ((m.smooth.continuous.aestronglyMeasurable).mul
        (y (τ k)).yL6.aestronglyMeasurable) |>.mpr ?_
      refine hdom_L.mono' (((m.smooth.continuous.aestronglyMeasurable).mul
        (y (τ k)).yL6.aestronglyMeasurable).pow 2) ?_
      filter_upwards [hu_abs k] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hmem : x ∈ EuBall (0 : Space) (2 * rad)
      · rw [Set.indicator_of_mem hmem]
        change (u k).y x ^ 2 ≤ L ^ 2
        rw [← sq_abs ((u k).y x)]
        exact sq_le_sq' (by linarith [abs_nonneg ((u k).y x)]) hx
      · rw [Set.indicator_of_notMem hmem]
        change (u k).y x ^ 2 ≤ 0
        rw [hsupp_u k x hmem]; simp
    have hu_norm : ∀ k, ‖(huL2 k).toLp _‖ ≤ L * Real.sqrt (volume (EuBall (0 : Space) (2 * rad))).toReal := by
      intro k
      have hsq : ‖(huL2 k).toLp _‖ ^ 2 ≤ L ^ 2 * (volume (EuBall (0 : Space) (2 * rad))).toReal := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ x, inner ℝ ((huL2 k).toLp _ x) ((huL2 k).toLp _ x) = ∫ x, (u k).y x ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(huL2 k).coeFn_toLp] with x hx; simp [hx, sq]
        rw [heq]
        have hle : ∫ x, (u k).y x ^ 2 ≤
            ∫ x, (EuBall (0 : Space) (2 * rad)).indicator (fun _ => L ^ 2) x := by
          refine integral_mono_ae (huL2 k).integrable_sq hdom_L ?_
          filter_upwards [hu_abs k] with x hx
          by_cases hmem : x ∈ EuBall (0 : Space) (2 * rad)
          · rw [Set.indicator_of_mem hmem, ← sq_abs ((u k).y x)]
            exact sq_le_sq' (by linarith [abs_nonneg ((u k).y x)]) hx
          · rw [Set.indicator_of_notMem hmem, hsupp_u k x hmem]; simp
        have hdom_eq : ∫ x, (EuBall (0 : Space) (2 * rad)).indicator (fun _ => L ^ 2) x =
            L ^ 2 * (volume (EuBall (0 : Space) (2 * rad))).toReal := by
          rw [integral_indicator (measurableSet_euBall_b 0 (2 * rad)),
            setIntegral_const, smul_eq_mul, mul_comm]; rfl
        linarith
      have hrhs : (L * Real.sqrt (volume (EuBall (0 : Space) (2 * rad))).toReal) ^ 2 =
          L ^ 2 * (volume (EuBall (0 : Space) (2 * rad))).toReal := by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      rw [← hrhs] at hsq
      exact le_of_sq_le_sq hsq (by positivity)
    let K_u := L * Real.sqrt (volume (EuBall (0 : Space) (2 * rad))).toReal
    let K_g := 2 * G_max + 2 * L ^ 2 * (C_W / rad) ^ 2 * (volume (EuBall (0 : Space) (2 * rad))).toReal
    have hgu_bd : ∀ k (i : Fin 3), ∫ x, (u k).grad i x ^ 2 ≤ K_g := fun k i => by
      have hdom1 : Integrable (fun x => 2 * (y (τ k)).grad i x ^ 2) volume :=
        ((y (τ k)).gradL2 i).integrable_sq.const_mul 2
      have hdom2 : Integrable (fun x => (EuBall (0 : Space) (2 * rad)).indicator
          (fun _ => 2 * L ^ 2 * (C_W / rad) ^ 2) x) volume :=
        (integrable_indicator_iff (measurableSet_euBall_b 0 (2 * rad))).mpr
          (integrableOn_const (hs := hfin_ball.ne))
      have hle : ∫ x, (u k).grad i x ^ 2 ≤
          ∫ x, (2 * (y (τ k)).grad i x ^ 2 + (EuBall (0 : Space) (2 * rad)).indicator
            (fun _ => 2 * L ^ 2 * (C_W / rad) ^ 2) x) := by
        refine integral_mono_ae ((u k).gradL2 i).integrable_sq (hdom1.add hdom2) ?_
        filter_upwards [hbd (τ k)] with x hx
        have hmb := m.bounds x
        have hm2 : m.a x ^ 2 ≤ 1 := by rw [sq]; exact (mul_le_of_le_one_left hmb.1 hmb.2).trans hmb.2
        have hdm_sq : partialD m.a i x ^ 2 ≤ (C_W / rad) ^ 2 := by
          rw [← sq_abs (partialD m.a i x)]
          exact sq_le_sq' (by linarith [abs_nonneg (partialD m.a i x), div_nonneg hCW.le hrad.le])
            (radialMask_deriv hW 0 hrad i x)
        have hsq_add : (u k).grad i x ^ 2 ≤
            2 * (m.a x ^ 2 * (y (τ k)).grad i x ^ 2) +
            2 * (partialD m.a i x ^ 2 * (y (τ k)).y x ^ 2) := by
          change (m.a x * (y (τ k)).grad i x + partialD m.a i x * (y (τ k)).y x) ^ 2 ≤ _
          nlinarith [sq_nonneg (m.a x * (y (τ k)).grad i x - partialD m.a i x * (y (τ k)).y x)]
        have ht1 : m.a x ^ 2 * (y (τ k)).grad i x ^ 2 ≤ (y (τ k)).grad i x ^ 2 :=
          mul_le_of_le_one_left (sq_nonneg _) hm2
        by_cases hmem : x ∈ EuBall (0 : Space) (2 * rad)
        · rw [Set.indicator_of_mem hmem]
          have hy2 : (y (τ k)).y x ^ 2 ≤ L ^ 2 := by
            rw [← sq_abs ((y (τ k)).y x)]
            exact sq_le_sq' (by linarith [abs_nonneg ((y (τ k)).y x)]) hx
          nlinarith [mul_le_mul hdm_sq hy2 (sq_nonneg _) (by positivity)]
        · rw [Set.indicator_of_notMem hmem]
          have hzero_d : partialD m.a i x = 0 := (radialMask_outside (a := 0) hrad hmem).2 i
          rw [hzero_d] at hsq_add
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, mul_zero,
            add_zero] at hsq_add ⊢
          linarith
      rw [integral_add hdom1 hdom2, integral_const_mul,
        integral_indicator (measurableSet_euBall_b 0 (2 * rad)),
        setIntegral_const, smul_eq_mul, Measure.real_def] at hle
      have h1 := hG (τ k) i
      linarith
    obtain ⟨σ1, u0, hσ1, _, hu_weak⟩ :=
      hilbert_bounded_seq_weak_subseq (fun k => (huL2 k).toLp _) (by positivity : 0 ≤ K_u) hu_norm
    have hu_strong : Tendsto (fun k => ∫ x, ((u (σ1 k)).y x - (u0 : Space → ℝ) x) ^ 2) atTop (𝓝 0) :=
      h1_tight_weak_implies_strong_L2
        (fun k => (u (σ1 k)).y) (fun k => (u (σ1 k)).grad) (u0 : Space → ℝ)
        (fun k => huL2 (σ1 k)) (fun k i => (u (σ1 k)).gradL2 i)
        (Lp.memLp u0) (fun k => (u (σ1 k)).weak)
        ⟨K_u ^ 2, fun k => by
          have hn := hu_norm (σ1 k)
          have hsq : ‖(huL2 (σ1 k)).toLp _‖ ^ 2 ≤ K_u ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg ((huL2 (σ1 k)).toLp _)]) hn
          rw [← real_inner_self_eq_norm_sq, L2.inner_def] at hsq
          have heq : ∫ x, inner ℝ ((huL2 (σ1 k)).toLp _ x) ((huL2 (σ1 k)).toLp _ x) =
              ∫ x, (u (σ1 k)).y x ^ 2 := by
            refine integral_congr_ae ?_
            filter_upwards [(huL2 (σ1 k)).coeFn_toLp] with x hx; simp [hx, sq]
          linarith⟩
        ⟨K_g, fun k i => hgu_bd (σ1 k) i⟩
        (fun ε hε => ⟨2 * rad, by positivity, fun k => by
          have heq : ∫ x in (EuBall (0 : Space) (2 * rad))ᶜ, (u (σ1 k)).y x ^ 2 = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
            simp [hsupp_u (σ1 k) x hx]
          rw [heq]; exact hε⟩)
        (fun v => by simpa [toLp_coeFn_eq_b u0] using hu_weak v)
    obtain ⟨σ2, hσ2, hae⟩ := exists_subseq_ae_of_L2_tendsto_b
      (fun k => (huL2 (σ1 k)).aestronglyMeasurable) (Lp.memLp u0).aestronglyMeasurable
      (fun k => ((huL2 (σ1 k)).sub (Lp.memLp u0)).integrable_sq) hu_strong
    refine ⟨σ1 ∘ σ2, hσ1.comp hσ2, (u0 : Space → ℝ), (Lp.memLp u0).aestronglyMeasurable, ?_⟩
    filter_upwards [hae] with x hx hmem
    have heq : (fun k => (u (σ1 (σ2 k))).y x) = fun k => (y (τ (σ1 (σ2 k)))).y x := by
      ext k; change m.a x * (y (τ (σ1 (σ2 k)))).y x = _
      rw [(radialMask_inside (a := 0) hrad hmem).1, one_mul]
    simpa [heq] using hx
  -- Cantor-Diagonalisierung über `R = 0, 1, 2, ...`
  let chain : ℕ → { τ : ℕ → ℕ // StrictMono τ } :=
    Nat.rec ⟨id, strictMono_id⟩ fun R prev =>
      let σ := Classical.choose (hstep R prev.1 prev.2)
      let hσ := (Classical.choose_spec (hstep R prev.1 prev.2)).1
      ⟨prev.1 ∘ σ, prev.2.comp hσ⟩
  have hchain_sub : ∀ R, ∃ σ : ℕ → ℕ, StrictMono σ ∧ (chain (R + 1)).1 = (chain R).1 ∘ σ :=
    fun R => ⟨Classical.choose (hstep R (chain R).1 (chain R).2),
      (Classical.choose_spec (hstep R (chain R).1 (chain R).2)).1, rfl⟩
  have hchain_ae : ∀ R : ℕ, ∃ f : Space → ℝ,
      ∀ᵐ x ∂(volume : Measure Space), x ∈ EuBall 0 ((R : ℝ) + 1) →
        Tendsto (fun k => (y ((chain (R + 1)).1 k)).y x) atTop (𝓝 (f x)) := fun R => by
    obtain ⟨_, f, _, hf⟩ := Classical.choose_spec (hstep R (chain R).1 (chain R).2)
    exact ⟨f, hf⟩
  have hchain_nested : ∀ R S : ℕ, R ≤ S → ∃ σ : ℕ → ℕ, StrictMono σ ∧
      (chain S).1 = (chain R).1 ∘ σ := by
    intro R S hRS
    induction hRS with
    | refl => exact ⟨id, strictMono_id, rfl⟩
    | step h ih =>
      obtain ⟨σ1, hσ1, heq1⟩ := ih
      obtain ⟨σ2, hσ2, heq2⟩ := hchain_sub _
      exact ⟨σ1 ∘ σ2, hσ1.comp hσ2, by rw [heq2, heq1]; rfl⟩
  let ψ : ℕ → ℕ := fun k => (chain k).1 k
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k => by
    obtain ⟨σ, hσ, heq⟩ := hchain_sub k
    change (chain k).1 k < (chain (k + 1)).1 (k + 1)
    rw [heq]
    exact (chain k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hσ.id_le (k + 1)))
  have hconv_ball : ∀ R : ℕ, ∀ᵐ x ∂(volume : Measure Space),
      x ∈ EuBall 0 ((R : ℝ) + 1) → ∃ v : ℝ, Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 v) := by
    intro R
    obtain ⟨f, hf⟩ := hchain_ae R
    filter_upwards [hf] with x hx hmem
    refine ⟨f x, ?_⟩
    have htail : Tendsto (fun k => (y (ψ (k + (R + 1)))).y x) atTop (𝓝 (f x)) := by
      have hidx : ∀ k : ℕ, ∃ m : ℕ, ψ (k + (R + 1)) = (chain (R + 1)).1 m := fun k => by
        obtain ⟨σ, _, heq⟩ := hchain_nested (R + 1) (k + (R + 1)) (Nat.le_add_left _ _)
        exact ⟨σ (k + (R + 1)), by dsimp only [ψ]; rw [heq]; rfl⟩
      choose idx hidx_eq using hidx
      have hidx_gt : ∀ k : ℕ, k ≤ idx k := fun k => by
        have hstrict : StrictMono idx := fun a b hab => by
          by_contra hle; push Not at hle
          have := (chain (R + 1)).2.monotone hle
          rw [← hidx_eq a, ← hidx_eq b] at this
          exact not_lt_of_ge this (hψ_mono (Nat.add_lt_add_right hab (R + 1)))
        exact hstrict.id_le k
      exact ((hx hmem).comp (tendsto_atTop_mono hidx_gt tendsto_id)).congr fun k => by simp [hidx_eq k]
    exact (tendsto_add_atTop_iff_nat (R + 1)).mp htail
  have hconv_all : ∀ᵐ x ∂(volume : Measure Space),
      ∃ v : ℝ, Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 v) := by
    filter_upwards [ae_all_iff.mpr hconv_ball] with x hx
    obtain ⟨R, hR⟩ := exists_nat_gt (Real.sqrt (Esq (x - 0)))
    have hmem : x ∈ EuBall 0 ((R : ℝ) + 1) := by
      change Esq (x - 0) < ((R : ℝ) + 1) ^ 2
      have h1 : Real.sqrt (Esq (x - 0)) < (R : ℝ) + 1 := by linarith
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Esq (x - 0))]) h1
      have hnn : 0 ≤ Esq (x - 0) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rwa [Real.sq_sqrt hnn] at hsq
    exact hx R hmem
  let yf : Space → ℝ := fun x =>
    if h : ∃ v : ℝ, Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 v) then Classical.choose h else 0
  have hae_conv : ∀ᵐ x ∂(volume : Measure Space),
      Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 (yf x)) := by
    filter_upwards [hconv_all] with x hx
    dsimp only [yf]; rw [dite_eq_left hx]; exact Classical.choose_spec hx
  have hyf_meas : AEStronglyMeasurable yf volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (y (ψ k)).yL6.aestronglyMeasurable) hae_conv
  have hyf_L6 : MemLp yf 6 volume := by
    have h6_bound : ∀ k, ∫⁻ x, ENNReal.ofReal ((y (ψ k)).y x ^ 6) ≤
        ENNReal.ofReal ((sobBound 132 ^ 6).toReal / 132 ^ 3 * G_max ^ 3) := fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_pow_six_of_memLp_six (y (ψ k)).yL6)
        (Eventually.of_forall fun x => by
          change 0 ≤ (y (ψ k)).y x ^ 6
          rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]; positivity)]
      exact ENNReal.ofReal_le_ofReal (field_six_scale_bound (y (ψ k)) hG_pos (hG (ψ k)))
    have hlim_eq : ∀ᵐ x ∂(volume : Measure Space),
        ENNReal.ofReal (yf x ^ 6) = liminf (fun k => ENNReal.ofReal ((y (ψ k)).y x ^ 6)) atTop := by
      filter_upwards [hae_conv] with x hx
      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 6)).liminf_eq.symm
    have hfin6 : ∫⁻ x, ENNReal.ofReal (yf x ^ 6) < ⊤ :=
      calc ∫⁻ x, ENNReal.ofReal (yf x ^ 6)
          = ∫⁻ x, liminf (fun k => ENNReal.ofReal ((y (ψ k)).y x ^ 6)) atTop := lintegral_congr_ae hlim_eq
        _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal ((y (ψ k)).y x ^ 6)) atTop :=
            lintegral_liminf_le' fun k =>
              ((y (ψ k)).yL6.aestronglyMeasurable.pow 6).aemeasurable.ennreal_ofReal
        _ ≤ ENNReal.ofReal ((sobBound 132 ^ 6).toReal / 132 ^ 3 * G_max ^ 3) :=
            liminf_le_of_le (by isBoundedDefault) fun b hb => by
              obtain ⟨k, hk⟩ := hb.exists; exact hk.trans (h6_bound k)
        _ < ⊤ := ENNReal.ofReal_lt_top
    have h_enorm : ∀ x, ‖yf x‖ₑ ^ (6 : ℝ) = ENNReal.ofReal (yf x ^ 6) := fun x => by
      have h6 : yf x ^ 6 = |yf x| ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
      rw [h6, ENNReal.ofReal_pow (abs_nonneg _), ← Real.enorm_eq_ofReal_abs,
        ← ENNReal.rpow_natCast]; norm_num
    exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 6) (by norm_num) (by norm_num) hyf_meas).mpr
      (by simpa [h_enorm] using hfin6)
  let yLim : SegmentProfile :=
    { y := yf
      grad := fun i => gLim i
      yL6 := hyf_L6
      gradL2 := fun i => Lp.memLp (gLim i)
      weak := by
        intro i φ hφ hφc
        have hpd_cont : Continuous (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
          (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
        have hpd_cs : HasCompactSupport (fun x => fderiv ℝ φ x (Pi.single i 1)) :=
          (hφc.fderiv ℝ).comp_left (map_zero (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)))
        have hpd_int : Integrable (fun x => |fderiv ℝ φ x (Pi.single i 1)|) volume :=
          (hpd_cont.integrable_of_hasCompactSupport hpd_cs).norm
        have hlhs_tend : Tendsto (fun k => ∫ x, (y (ψ k)).y x * fderiv ℝ φ x (Pi.single i 1))
            atTop (𝓝 (∫ x, yf x * fderiv ℝ φ x (Pi.single i 1))) :=
          tendsto_integral_of_dominated_convergence (fun x => L * |fderiv ℝ φ x (Pi.single i 1)|)
            (fun k => ((y (ψ k)).yL6.aestronglyMeasurable).mul hpd_cont.aestronglyMeasurable)
            (hpd_int.const_mul L)
            (fun k => by
              filter_upwards [hbd (ψ k)] with x hx
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right hx (abs_nonneg _))
            (by filter_upwards [hae_conv] with x hx; exact hx.mul_const _)
        have hφ_L2 : MemLp φ 2 volume :=
          (memLp_two_iff_integrable_sq hφ.continuous.aestronglyMeasurable).mpr
            (((hφ.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_right).congr
              (Eventually.of_forall fun _ => by dsimp only; rw [Pi.mul_apply, sq]))
        have hrhs_tend : Tendsto (fun k => -∫ x, (y (ψ k)).grad i x * φ x)
            atTop (𝓝 (-∫ x, gLim i x * φ x)) := by
          have hw := (hw_g i (hφ_L2.toLp φ)).comp hψ_mono.tendsto_atTop
          have h1 : ∀ k, inner ℝ (((y (ψ k)).gradL2 i).toLp _) (hφ_L2.toLp φ) =
              ∫ x, (y (ψ k)).grad i x * φ x := fun k => by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [((y (ψ k)).gradL2 i).coeFn_toLp, hφ_L2.coeFn_toLp] with x h1 h2
            simp [h1, h2, mul_comm]
          have h2 : inner ℝ (gLim i) (hφ_L2.toLp φ) = ∫ x, gLim i x * φ x := by
            rw [L2.inner_def]; refine integral_congr_ae ?_
            filter_upwards [hφ_L2.coeFn_toLp] with x hx; simp [hx, mul_comm]
          rw [h2] at hw
          exact (hw.congr fun k => h1 k).neg
        exact tendsto_nhds_unique (hlhs_tend.congr fun k => (y (ψ k)).weak i φ hφ hφc) hrhs_tend }
  exact ⟨ψ, yLim, hψ_mono, hae_conv,
    fun i v => (hw_g i v).comp hψ_mono.tendsto_atTop, fun _ => EventuallyEq.rfl⟩

end

end SSZ.M1

#print axioms SSZ.M1.exists_local_ae_subseq_of_Linf_bound
