import korrektur.M1CapNoSplit
import korrektur.M1CapBinding
import korrektur.M1FlatClosure
import korrektur.M1H1Compactness
import korrektur.SSZClosureLogic

/-!
# M1CapClosure — Vollständiger Abschluss von T05 (`CapCompactnessTarget`) und T03 (`CappedGravityExistenceTarget`)

Dieses Modul schließt beide gedeckelten Hauptsätze:
1. `SSZ.M1.cap_compactness_target : CapCompactnessTarget p` (**T05**)
2. `SSZ.M1.capped_gravity_existence_target : CappedGravityExistenceTarget p` (**T03**)

Die Kompaktheit des Segmentfeldes `y_n` wird dabei ohne kubische Kettenregel
direkt über kompakte radiale Abschneidefunktionen `χ_R * y_n`,
`M1H1Compactness.h1_tight_weak_implies_strong_L2`, Cantor-Diagonalisierung
und dominierte Konvergenz hergeleitet.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped Topology BigOperators ContDiff

namespace SSZ.M1

noncomputable section

private theorem measurableSet_euBall (a : Space) (R : ℝ) : MeasurableSet (EuBall a R) := by
  have hcont : Continuous (fun x : Space => Esq (x - a)) := by
    unfold Esq
    exact continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp (continuous_id.sub continuous_const)).pow 2
  exact (isOpen_lt hcont continuous_const).measurableSet

private theorem toLp_coeFn_eq (f : Lp ℝ 2 (volume : Measure Space)) :
    (Lp.memLp f).toLp f = f := by
  apply Lp.ext; exact (Lp.memLp f).coeFn_toLp

/-! ## 1. Elementares Teilfolgen-Lemma: `L² → 0` impliziert f.ü.-Konvergenz -/

private theorem exists_subseq_ae_of_L2_tendsto {g : ℕ → Space → ℝ} {h : Space → ℝ}
    (hg : ∀ n, AEStronglyMeasurable (g n) volume)
    (hh : AEStronglyMeasurable h volume)
    (hint : ∀ n, Integrable (fun x => (g n x - h x) ^ 2) volume)
    (ht : Tendsto (fun n => ∫ x, (g n x - h x) ^ 2) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ x ∂(volume : Measure Space),
      Tendsto (fun k => g (ψ k) x) atTop (𝓝 (h x)) := by
  have hex : ∀ k : ℕ, ∃ n : ℕ, ∫ x, (g n x - h x) ^ 2 < (1 / 2 : ℝ) ^ k := fun k =>
    (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k))).exists
  have hrec : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ k : ℕ, ∫ x, (g (ψ k) x - h x) ^ 2 < (1 / 2 : ℝ) ^ k := by
    let chooseNext (k : ℕ) (prev : ℕ) : ℕ :=
      Classical.choose (show ∃ n : ℕ, prev < n ∧ ∫ x, (g n x - h x) ^ 2 < (1 / 2 : ℝ) ^ k from by
        have hev := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k))).and
          (eventually_gt_atTop prev)
        obtain ⟨n, hn1, hn2⟩ := hev.exists
        exact ⟨n, hn2, hn1⟩)
    let ψ : ℕ → ℕ := Nat.rec (Classical.choose (hex 0)) (fun k prev => chooseNext (k + 1) prev)
    refine ⟨ψ, strictMono_nat_of_lt_succ fun k => ?_, fun k => ?_⟩
    · exact (Classical.choose_spec (show ∃ n : ℕ, ψ k < n ∧
        ∫ x, (g n x - h x) ^ 2 < (1 / 2 : ℝ) ^ (k + 1) from by
          have hev := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1)))).and
            (eventually_gt_atTop (ψ k))
          obtain ⟨n, hn1, hn2⟩ := hev.exists
          exact ⟨n, hn2, hn1⟩)).1
    · cases k with
      | zero => exact Classical.choose_spec (hex 0)
      | succ k =>
        exact (Classical.choose_spec (show ∃ n : ℕ, ψ k < n ∧
          ∫ x, (g n x - h x) ^ 2 < (1 / 2 : ℝ) ^ (k + 1) from by
            have hev := (ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1)))).and
              (eventually_gt_atTop (ψ k))
            obtain ⟨n, hn1, hn2⟩ := hev.exists
            exact ⟨n, hn2, hn1⟩)).2
  obtain ⟨ψ, hψ_mono, hψ_bd⟩ := hrec
  refine ⟨ψ, hψ_mono, ?_⟩
  have hmeas_k : ∀ k : ℕ, AEMeasurable (fun x => ENNReal.ofReal ((g (ψ k) x - h x) ^ 2)) volume :=
    fun k => (((hg (ψ k)).sub hh).pow 2).aemeasurable.ennreal_ofReal
  have hsum_fin : (∫⁻ x, ∑' k : ℕ, ENNReal.ofReal ((g (ψ k) x - h x) ^ 2)) ≠ ⊤ := by
    rw [lintegral_tsum hmeas_k]
    have hle : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal ((g (ψ k) x - h x) ^ 2) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := fun k => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint (ψ k))
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hψ_bd k).le
    refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum hle) ?_).ne
    have hgeom : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hgeom]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas_k) hsum_fin] with x hx
  have hsum_toReal : Summable (fun k : ℕ => (ENNReal.ofReal ((g (ψ k) x - h x) ^ 2)).toReal) :=
    ENNReal.summable_toReal hx.ne
  have hsum_real : Summable (fun k : ℕ => (g (ψ k) x - h x) ^ 2) := by
    simpa [ENNReal.toReal_ofReal (sq_nonneg _)] using hsum_toReal
  have hsq_tend : Tendsto (fun k : ℕ => (g (ψ k) x - h x) ^ 2) atTop (𝓝 0) :=
    hsum_real.tendsto_atTop_zero
  have habs_tend : Tendsto (fun k : ℕ => |g (ψ k) x - h x|) atTop (𝓝 0) := by
    have h1 := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
    rw [Real.sqrt_zero] at h1
    refine h1.congr fun k => ?_
    change Real.sqrt ((g (ψ k) x - h x) ^ 2) = |g (ψ k) x - h x|
    exact Real.sqrt_sq_eq_abs _
  have hsub_tend : Tendsto (fun k : ℕ => g (ψ k) x - h x) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_tend)
  simpa using hsub_tend.add_const (h x)

/-! ## 2. Lokale `L²`/f.ü.-Kompaktheit für gleichmäßig beschränkte `H¹`-Segmentfelder -/

set_option maxHeartbeats 1600000 in
private theorem exists_local_ae_subseq_of_bounded_seg {cap G_max : ℝ}
    (hcap : 0 < cap) (hG_pos : 0 < G_max)
    (y : ℕ → SegmentProfile)
    (hbd : ∀ n, ∀ᵐ x ∂(volume : Measure Space), -cap ≤ (y n).y x ∧ (y n).y x ≤ 0)
    (hG : ∀ n (i : Fin 3), ∫ x, (y n).grad i x ^ 2 ≤ G_max)
    (gLim : Fin 3 → Lp ℝ 2 (volume : Measure Space))
    (hw_g : ∀ i v, Tendsto (fun n => inner ℝ (((y n).gradL2 i).toLp _) v) atTop (𝓝 (inner ℝ (gLim i) v))) :
    ∃ (ψ : ℕ → ℕ) (yLim : SegmentProfile),
      StrictMono ψ ∧
      (∀ᵐ x ∂(volume : Measure Space), Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 (yLim.y x))) ∧
      (∀ᵐ x ∂(volume : Measure Space), -cap ≤ yLim.y x ∧ yLim.y x ≤ 0) ∧
      (∀ i v, Tendsto (fun k => inner ℝ (((y (ψ k)).gradL2 i).toLp _) v) atTop (𝓝 (inner ℝ (gLim i) v))) ∧
      (∀ i, yLim.grad i =ᵐ[volume] gLim i) := by
  classical
  obtain ⟨C_W, hCW, hW⟩ := radialWindow_bound
  -- Key step: any subsequence `τ` admits a further subsequence `σ` such that
  -- `(y (τ (σ k))).y` converges a.e. on `EuBall 0 (R + 1)`.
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
    have hfin_ball : volume (EuBall (0 : Space) (2 * rad)) < ⊤ :=
      lt_of_le_of_lt (volume_euBall_le 0 (by positivity)) ENNReal.ofReal_lt_top
    have hsupp_u : ∀ k x, x ∉ EuBall (0 : Space) (2 * rad) → (u k).y x = 0 := fun k x hx => by
      change m.a x * (y (τ k)).y x = 0
      rw [(radialMask_outside (a := 0) hrad hx).1, zero_mul]
    have huL2 : ∀ k, MemLp (u k).y 2 volume := fun k => by
      have hdom : Integrable (fun x => (EuBall (0 : Space) (2 * rad)).indicator (fun _ => cap ^ 2) x) volume :=
        (integrable_indicator_iff (measurableSet_euBall 0 (2 * rad))).mpr
          (integrableOn_const (hs := hfin_ball.ne))
      refine memLp_two_iff_integrable_sq ((m.smooth.continuous.aestronglyMeasurable).mul
        (y (τ k)).yL6.aestronglyMeasurable) |>.mpr ?_
      refine hdom.mono' (((m.smooth.continuous.aestronglyMeasurable).mul
        (y (τ k)).yL6.aestronglyMeasurable).pow 2) ?_
      filter_upwards [hbd (τ k)] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      by_cases hmem : x ∈ EuBall (0 : Space) (2 * rad)
      · rw [Set.indicator_of_mem hmem]
        have hmb := m.bounds x
        have hle : |(u k).y x| ≤ cap := by
          change |m.a x * (y (τ k)).y x| ≤ cap
          rw [abs_mul, abs_of_nonneg hmb.1]
          exact mul_le_of_le_one_left (abs_nonneg _) hmb.2 |>.trans (abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩)
        change (u k).y x ^ 2 ≤ cap ^ 2
        rw [← sq_abs ((u k).y x)]
        exact sq_le_sq' (by linarith [abs_nonneg ((u k).y x)]) hle
      · rw [Set.indicator_of_notMem hmem]
        change (u k).y x ^ 2 ≤ 0
        rw [hsupp_u k x hmem]; simp
    have hu_norm : ∀ k, ‖(huL2 k).toLp _‖ ≤ cap * Real.sqrt (volume (EuBall (0 : Space) (2 * rad))).toReal := by
      intro k
      have hsq : ‖(huL2 k).toLp _‖ ^ 2 ≤ cap ^ 2 * (volume (EuBall (0 : Space) (2 * rad))).toReal := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have heq : ∫ x, inner ℝ ((huL2 k).toLp _ x) ((huL2 k).toLp _ x) = ∫ x, (u k).y x ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [(huL2 k).coeFn_toLp] with x hx
          simp [hx, sq]
        rw [heq]
        have hdom : Integrable (fun x => (EuBall (0 : Space) (2 * rad)).indicator (fun _ => cap ^ 2) x) volume :=
          (integrable_indicator_iff (measurableSet_euBall 0 (2 * rad))).mpr
            (integrableOn_const (hs := hfin_ball.ne))
        have hle : ∫ x, (u k).y x ^ 2 ≤
            ∫ x, (EuBall (0 : Space) (2 * rad)).indicator (fun _ => cap ^ 2) x := by
          refine integral_mono_ae (huL2 k).integrable_sq hdom ?_
          filter_upwards [hbd (τ k)] with x hx
          by_cases hmem : x ∈ EuBall (0 : Space) (2 * rad)
          · rw [Set.indicator_of_mem hmem]
            have hmb := m.bounds x
            have hle' : |(u k).y x| ≤ cap := by
              change |m.a x * (y (τ k)).y x| ≤ cap
              rw [abs_mul, abs_of_nonneg hmb.1]
              exact mul_le_of_le_one_left (abs_nonneg _) hmb.2 |>.trans (abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩)
            rw [← sq_abs ((u k).y x)]
            exact sq_le_sq' (by linarith [abs_nonneg ((u k).y x)]) hle'
          · rw [Set.indicator_of_notMem hmem, hsupp_u k x hmem]; simp
        have hdom_eq : ∫ x, (EuBall (0 : Space) (2 * rad)).indicator (fun _ => cap ^ 2) x =
            cap ^ 2 * (volume (EuBall (0 : Space) (2 * rad))).toReal := by
          rw [integral_indicator (measurableSet_euBall 0 (2 * rad)),
            setIntegral_const, smul_eq_mul, mul_comm]; rfl
        linarith
      have hrhs : (cap * Real.sqrt (volume (EuBall (0 : Space) (2 * rad))).toReal) ^ 2 =
          cap ^ 2 * (volume (EuBall (0 : Space) (2 * rad))).toReal := by
        rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
      rw [← hrhs] at hsq
      exact le_of_sq_le_sq hsq (by positivity)
    let K_u := cap * Real.sqrt (volume (EuBall (0 : Space) (2 * rad))).toReal
    let K_g := 2 * G_max + 2 * cap ^ 2 * (C_W / rad) ^ 2 * (volume (EuBall (0 : Space) (2 * rad))).toReal
    have hgu_bd : ∀ k (i : Fin 3), ∫ x, (u k).grad i x ^ 2 ≤ K_g := fun k i => by
      have hdom1 : Integrable (fun x => 2 * (y (τ k)).grad i x ^ 2) volume :=
        ((y (τ k)).gradL2 i).integrable_sq.const_mul 2
      have hdom2 : Integrable (fun x => (EuBall (0 : Space) (2 * rad)).indicator
          (fun _ => 2 * cap ^ 2 * (C_W / rad) ^ 2) x) volume :=
        (integrable_indicator_iff (measurableSet_euBall 0 (2 * rad))).mpr
          (integrableOn_const (hs := hfin_ball.ne))
      have hle : ∫ x, (u k).grad i x ^ 2 ≤
          ∫ x, (2 * (y (τ k)).grad i x ^ 2 + (EuBall (0 : Space) (2 * rad)).indicator
            (fun _ => 2 * cap ^ 2 * (C_W / rad) ^ 2) x) := by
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
          have hy2 : (y (τ k)).y x ^ 2 ≤ cap ^ 2 := by
            rw [← sq_abs ((y (τ k)).y x)]
            exact sq_le_sq' (by linarith [abs_nonneg ((y (τ k)).y x)]) (abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩)
          have ht2 : partialD m.a i x ^ 2 * (y (τ k)).y x ^ 2 ≤ (C_W / rad) ^ 2 * cap ^ 2 :=
            mul_le_mul hdm_sq hy2 (sq_nonneg _) (by positivity)
          linarith
        · rw [Set.indicator_of_notMem hmem]
          have hdm0 : partialD m.a i x = 0 := (radialMask_outside (a := 0) hrad hmem).2 i
          rw [hdm0] at hsq_add; linarith
      rw [integral_add (f := fun x => 2 * (y (τ k)).grad i x ^ 2)
            (g := fun x => (EuBall (0 : Space) (2 * rad)).indicator
              (fun _ => 2 * cap ^ 2 * (C_W / rad) ^ 2) x) hdom1 hdom2,
        integral_const_mul,
        integral_indicator (measurableSet_euBall 0 (2 * rad)),
        setIntegral_const, smul_eq_mul] at hle
      have hG_i := hG (τ k) i
      change _ ≤ 2 * G_max + 2 * cap ^ 2 * (C_W / rad) ^ 2 * volume.real (EuBall 0 (2 * rad))
      linarith
    obtain ⟨σ1, wLim, hσ1_mono, _, hw_u⟩ :=
      hilbert_bounded_seq_weak_subseq (fun k => (huL2 k).toLp _) (by positivity : 0 ≤ K_u) hu_norm
    have hstrong : Tendsto (fun k => ∫ x, ((u (σ1 k)).y x - wLim x) ^ 2) atTop (𝓝 0) :=
      h1_tight_weak_implies_strong_L2 (fun k => (u (σ1 k)).y) (fun k => (u (σ1 k)).grad) wLim
        (fun k => huL2 (σ1 k))
        (fun k i => (u (σ1 k)).gradL2 i)
        (Lp.memLp wLim)
        (fun k => (u (σ1 k)).weak)
        ⟨K_u ^ 2, fun k => by
          have hsq : ∫ x, (u (σ1 k)).y x ^ 2 = ‖(huL2 (σ1 k)).toLp _‖ ^ 2 := by
            rw [← real_inner_self_eq_norm_sq, L2.inner_def]
            refine integral_congr_ae ?_
            filter_upwards [(huL2 (σ1 k)).coeFn_toLp] with x hx; simp [hx, sq]
          rw [hsq]
          have hKu_nn : 0 ≤ K_u := by positivity
          exact sq_le_sq' (by linarith [norm_nonneg ((huL2 (σ1 k)).toLp _)]) (hu_norm (σ1 k))⟩
        ⟨max K_g 0, fun k i => (hgu_bd (σ1 k) i).trans (le_max_left _ _)⟩
        (fun ε hε => ⟨2 * rad, by positivity, fun k => by
          have : ∫ x in (EuBall (0 : Space) (2 * rad))ᶜ, (u (σ1 k)).y x ^ 2 = 0 := by
            refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
            rw [hsupp_u (σ1 k) x hx]; ring
          linarith⟩)
        (fun v => by simpa [toLp_coeFn_eq wLim] using hw_u v)
    have hstrong' : ∀ k, Integrable (fun x => ((u (σ1 k)).y x - wLim x) ^ 2) volume := fun k => by
      have hm := (huL2 (σ1 k)).sub (Lp.memLp wLim)
      simpa [Real.norm_eq_abs, sq_abs] using hm.integrable_sq
    obtain ⟨σ2, hσ2_mono, hae⟩ := exists_subseq_ae_of_L2_tendsto
      (fun k => (huL2 (σ1 k)).aestronglyMeasurable) (Lp.aestronglyMeasurable wLim) hstrong' hstrong
    refine ⟨σ1 ∘ σ2, hσ1_mono.comp hσ2_mono, wLim, Lp.aestronglyMeasurable wLim, ?_⟩
    filter_upwards [hae] with x hx hmem
    have heq : ∀ k, (u (σ1 (σ2 k))).y x = (y (τ (σ1 (σ2 k)))).y x := fun k => by
      change m.a x * (y (τ (σ1 (σ2 k)))).y x = _
      rw [(radialMask_inside (a := 0) hrad hmem).1, one_mul]
    simpa [heq] using hx
  -- Cantor diagonalization over `R = 0, 1, 2, ...`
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
    have hge : k + 1 ≤ σ (k + 1) := hσ.id_le (k + 1)
    exact (chain k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) hge)
  -- For every R, `k ↦ (y (ψ k)).y x` converges a.e. on `EuBall 0 (R + 1)`:
  have hconv_ball : ∀ R : ℕ, ∀ᵐ x ∂(volume : Measure Space),
      x ∈ EuBall 0 ((R : ℝ) + 1) → ∃ L : ℝ, Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 L) := by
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
      have hcomp := (hx hmem).comp (tendsto_atTop_mono hidx_gt tendsto_id)
      exact hcomp.congr fun k => by simp [hidx_eq k]
    exact (tendsto_add_atTop_iff_nat (R + 1)).mp htail
  have hconv_all : ∀ᵐ x ∂(volume : Measure Space),
      ∃ L : ℝ, Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 L) := by
    have hall : ∀ᵐ x ∂(volume : Measure Space),
        ∀ R : ℕ, x ∈ EuBall 0 ((R : ℝ) + 1) → ∃ L : ℝ, Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 L) :=
      ae_all_iff.mpr hconv_ball
    filter_upwards [hall] with x hx
    obtain ⟨R, hR⟩ := exists_nat_gt (Real.sqrt (Esq (x - 0)))
    have hmem : x ∈ EuBall 0 ((R : ℝ) + 1) := by
      change Esq (x - 0) < ((R : ℝ) + 1) ^ 2
      have h1 : Real.sqrt (Esq (x - 0)) < (R : ℝ) + 1 := by linarith
      have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Esq (x - 0))]) h1
      have hEnn : 0 ≤ Esq (x - 0) := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rwa [Real.sq_sqrt hEnn] at hsq
    exact hx R hmem
  let yf : Space → ℝ := fun x =>
    if h : ∃ L : ℝ, Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 L) then Classical.choose h else 0
  have hae_conv : ∀ᵐ x ∂(volume : Measure Space),
      Tendsto (fun k => (y (ψ k)).y x) atTop (𝓝 (yf x)) := by
    filter_upwards [hconv_all] with x hx
    dsimp only [yf]; rw [dite_eq_left hx]
    exact Classical.choose_spec hx
  have hyf_meas : AEStronglyMeasurable yf volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (y (ψ k)).yL6.aestronglyMeasurable) hae_conv
  have hyf_bd : ∀ᵐ x ∂(volume : Measure Space), -cap ≤ yf x ∧ yf x ≤ 0 := by
    filter_upwards [hae_conv, ae_all_iff.mpr fun k => hbd (ψ k)] with x hx hbx
    exact ⟨ge_of_tendsto hx (Eventually.of_forall fun k => (hbx k).1),
      le_of_tendsto hx (Eventually.of_forall fun k => (hbx k).2)⟩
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
      have ht : Tendsto (fun k => ENNReal.ofReal ((y (ψ k)).y x ^ 6)) atTop
          (𝓝 (ENNReal.ofReal (yf x ^ 6))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp (hx.pow 6)
      exact ht.liminf_eq.symm
    have hfin6 : ∫⁻ x, ENNReal.ofReal (yf x ^ 6) < ⊤ :=
      calc ∫⁻ x, ENNReal.ofReal (yf x ^ 6)
          = ∫⁻ x, liminf (fun k => ENNReal.ofReal ((y (ψ k)).y x ^ 6)) atTop := lintegral_congr_ae hlim_eq
        _ ≤ liminf (fun k => ∫⁻ x, ENNReal.ofReal ((y (ψ k)).y x ^ 6)) atTop :=
            lintegral_liminf_le' fun k =>
              ((y (ψ k)).yL6.aestronglyMeasurable.pow 6).aemeasurable.ennreal_ofReal
        _ ≤ ENNReal.ofReal ((sobBound 132 ^ 6).toReal / 132 ^ 3 * G_max ^ 3) :=
            liminf_le_of_le (by isBoundedDefault) fun b hb => by
              obtain ⟨k, hk⟩ := hb.exists
              exact hk.trans (h6_bound k)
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
          tendsto_integral_of_dominated_convergence (fun x => cap * |fderiv ℝ φ x (Pi.single i 1)|)
            (fun k => ((y (ψ k)).yL6.aestronglyMeasurable).mul hpd_cont.aestronglyMeasurable)
            (hpd_int.const_mul cap)
            (fun k => by
              filter_upwards [hbd (ψ k)] with x hx
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hx.1, by linarith [hx.2]⟩) (abs_nonneg _))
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
            filter_upwards [hφ_L2.coeFn_toLp] with x hx
            simp [hx, mul_comm]
          rw [h2] at hw
          exact (hw.congr fun k => h1 k).neg
        have heq_k : ∀ k, ∫ x, (y (ψ k)).y x * fderiv ℝ φ x (Pi.single i 1) =
            -∫ x, (y (ψ k)).grad i x * φ x := fun k => (y (ψ k)).weak i φ hφ hφc
        exact tendsto_nhds_unique (hlhs_tend.congr heq_k) hrhs_tend }
  exact ⟨ψ, yLim, hψ_mono, hae_conv, hyf_bd,
    fun i v => (hw_g i v).comp hψ_mono.tendsto_atTop,
    fun i => EventuallyEq.rfl⟩

/-! ## 3. Konvergenz gewichteter Integrale unter starker `L²`- und f.ü.-Konvergenz -/

private theorem weighted_integral_tendsto {M : ℝ} (hM : 0 ≤ M)
    {w : ℕ → Space → ℝ} {wLim : Space → ℝ}
    {g : ℕ → Space → ℝ} {gLim : Space → ℝ}
    (hw_meas : ∀ n, AEStronglyMeasurable (w n) volume)
    (hw_bd : ∀ n, ∀ᵐ x ∂(volume : Measure Space), 0 ≤ w n x ∧ w n x ≤ M)
    (hwLim_bd : ∀ᵐ x ∂(volume : Measure Space), 0 ≤ wLim x ∧ wLim x ≤ M)
    (hw_ae : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun n => w n x) atTop (𝓝 (wLim x)))
    (hg_int : ∀ n, Integrable (g n) volume)
    (hgLim_int : Integrable gLim volume)
    (hg_nn : ∀ n x, 0 ≤ g n x)
    (hgLim_nn : ∀ x, 0 ≤ gLim x)
    (hg_L1 : Tendsto (fun n => ∫ x, |g n x - gLim x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, w n x * g n x) atTop (𝓝 (∫ x, wLim x * gLim x)) := by
  have hwLim_meas : AEStronglyMeasurable wLim volume :=
    aestronglyMeasurable_of_tendsto_ae atTop hw_meas hw_ae
  have hwg_int : ∀ n, Integrable (fun x => w n x * g n x) volume := fun n =>
    ((hg_int n).const_mul M).mono' ((hw_meas n).mul (hg_int n).1)
      ((hw_bd n).mono fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg hx.1 (hg_nn n x))]
        exact mul_le_mul_of_nonneg_right hx.2 (hg_nn n x))
  have hwgLim_int : Integrable (fun x => wLim x * gLim x) volume :=
    (hgLim_int.const_mul M).mono' (hwLim_meas.mul hgLim_int.1)
      (hwLim_bd.mono fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg hx.1 (hgLim_nn x))]
        exact mul_le_mul_of_nonneg_right hx.2 (hgLim_nn x))
  have ht2 : Tendsto (fun n => ∫ x, |w n x - wLim x| * gLim x) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _x : Space, (0 : ℝ) by simp]
    refine tendsto_integral_of_dominated_convergence (fun x => 2 * M * gLim x)
      (fun n => ((hw_meas n).sub hwLim_meas).norm.mul hgLim_int.1)
      (hgLim_int.const_mul (2 * M))
      (fun n => by
        filter_upwards [hw_bd n, hwLim_bd] with x hx1 hx2
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hgLim_nn x))]
        exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (hgLim_nn x))
      (by
        filter_upwards [hw_ae] with x hx
        have h1 : Tendsto (fun n => |w n x - wLim x|) atTop (𝓝 0) :=
          by simpa [sub_self] using (hx.sub_const (wLim x)).abs
        simpa using h1.mul_const (gLim x))
  have hsum : Tendsto (fun n => M * (∫ x, |g n x - gLim x|) + ∫ x, |w n x - wLim x| * gLim x)
      atTop (𝓝 0) := by simpa using (hg_L1.const_mul M).add ht2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun n => ?_)
  rw [Real.norm_eq_abs, ← integral_sub (hwg_int n) hwgLim_int]
  have h1 : |∫ x, (w n x * g n x - wLim x * gLim x)| ≤
      ∫ x, |w n x * g n x - wLim x * gLim x| := abs_integral_le_integral_abs
  have hdom_int : Integrable (fun x => M * |g n x - gLim x| + |w n x - wLim x| * gLim x) volume :=
    (((hg_int n).sub hgLim_int).abs.const_mul M).add
      ((hgLim_int.const_mul (2 * M)).mono' (((hw_meas n).sub hwLim_meas).norm.mul hgLim_int.1)
        (by
          filter_upwards [hw_bd n, hwLim_bd] with x hx1 hx2
          rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hgLim_nn x))]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (hgLim_nn x)))
  have h2 : ∫ x, |w n x * g n x - wLim x * gLim x| ≤
      ∫ x, (M * |g n x - gLim x| + |w n x - wLim x| * gLim x) := by
    refine integral_mono_ae ((hwg_int n).sub hwgLim_int).abs hdom_int ?_
    filter_upwards [hw_bd n] with x hx
    have hsplit : w n x * g n x - wLim x * gLim x =
        w n x * (g n x - gLim x) + (w n x - wLim x) * gLim x := by ring
    rw [hsplit]
    calc |w n x * (g n x - gLim x) + (w n x - wLim x) * gLim x|
        ≤ |w n x * (g n x - gLim x)| + |(w n x - wLim x) * gLim x| := abs_add_le _ _
      _ = |w n x| * |g n x - gLim x| + |w n x - wLim x| * |gLim x| := by rw [abs_mul, abs_mul]
      _ ≤ M * |g n x - gLim x| + |w n x - wLim x| * gLim x := by
          rw [abs_of_nonneg hx.1, abs_of_nonneg (hgLim_nn x)]
          linarith [mul_le_mul_of_nonneg_right hx.2 (abs_nonneg (g n x - gLim x))]
  rw [integral_add (f := fun x => M * |g n x - gLim x|)
        (g := fun x => |w n x - wLim x| * gLim x)
        (((hg_int n).sub hgLim_int).abs.const_mul M)
        ((hgLim_int.const_mul (2 * M)).mono' (((hw_meas n).sub hwLim_meas).norm.mul hgLim_int.1)
          (by
            filter_upwards [hw_bd n, hwLim_bd] with x hx1 hx2
            rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (hgLim_nn x))]
            exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (hgLim_nn x))),
    integral_const_mul] at h2
  exact h1.trans h2

/-! ## 4. Hauptsatz T05: `CapCompactnessTarget` -/

set_option maxHeartbeats 800000 in
theorem cap_compactness_target (p : Parameters) : CapCompactnessTarget p := by
  intro cap hcap Q hQ e seq hmin
  have he_eq : e = capInfimum p cap Q := (capInfimum_eq_of_witness p hcap hQ hmin.1).symm
  have he : e < p.m * Q := he_eq ▸ capInfimum_lt_mQ p hcap hQ
  obtain ⟨φ, a, u, hφ_mono, hu_eq, hmin_u, ⟨c, hc, hc_loc⟩, htight⟩ :=
    cap_minimizing_tight_bounds p hcap hQ he seq hmin
  -- Uniform energy bound `capFunctional p cap Q (u n) ≤ E` for `n ≥ N0`:
  let E := p.m * Q
  have hE_pos : 0 < E := mul_pos p.mPos hQ
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp (hmin_u.2.eventually (gt_mem_nhds he))
  let v (n : ℕ) := u (n + N0)
  have hmin_v : MinimizingSequence (capFunctional p cap Q) e v :=
    ⟨hmin_u.1, hmin_u.2.comp (tendsto_add_atTop_nat N0)⟩
  have hE_v : ∀ n, capFunctional p cap Q (v n) ≤ E := fun n => (hN0 (n + N0) (Nat.le_add_left _ _)).le
  let N_max := E / mstar p ^ 2
  let G_max := max 1 (8 * Real.pi * p.G * E)
  have hG_pos : 0 < G_max := by positivity
  have hN_v : ∀ n, normSq (v n).1.1 ≤ N_max := fun n => by
    have h := (cap_bounds_of_le p hQ (v n) (hE_v n)).2.2.2.1
    rwa [max_eq_left hE_pos.le] at h
  have hT_v : ∀ n, matterT (v n).1.1 ≤ E := fun n => by
    have h := (cap_bounds_of_le p hQ (v n) (hE_v n)).1
    rwa [max_eq_left hE_pos.le] at h
  have hG_v : ∀ n (i : Fin 3), ∫ x, (v n).1.2.grad i x ^ 2 ≤ G_max := fun n i => by
    have hG := (cap_bounds_of_le p hQ (v n) (hE_v n)).2.2.1
    rw [max_eq_left hE_pos.le] at hG
    have hi_f : ∫ x, (v n).1.2.grad i x ^ 2 ≤ ∫ x, fieldGradientSq (v n).1.2 x :=
      integral_mono (by simpa [Real.norm_eq_abs, sq_abs] using ((v n).1.2.gradL2 i).integrable_sq)
        (v n).2.1.2.2.2.2 fun x =>
        Finset.single_le_sum (fun j _ => sq_nonneg ((v n).1.2.grad j x)) (Finset.mem_univ i)
    exact (hi_f.trans hG).trans (le_max_right _ _)
  -- Helper: `‖f‖₂ ≤ √B` from `∫ f² ≤ B`
  have norm_toLp_le : ∀ {f : Space → ℝ} (hf : MemLp f 2 volume) {B : ℝ} (hB : 0 ≤ B),
      (∫ x, f x ^ 2) ≤ B → ‖hf.toLp f‖ ≤ Real.sqrt B := fun {f} hf {B} hB hle => by
    have hsq : ‖hf.toLp f‖ ^ 2 ≤ B := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have heq : ∫ x, inner ℝ (hf.toLp f x) (hf.toLp f x) = ∫ x, f x ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with x hx
        simp [hx, sq]
      rw [heq]; exact hle
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  -- Extract weakly convergent subsequences for `f.re`, `f.im`, `∇f.re`, `∇f.im`, `∇y`:
  have hre_bd : ∀ n, ‖(v n).1.1.re.fL2.toLp _‖ ≤ Real.sqrt (max N_max 0) := fun n =>
    norm_toLp_le _ (le_max_right _ _) (by
      have h1 : ∫ x, (v n).1.1.re.f x ^ 2 ≤ normSq (v n).1.1 :=
        integral_mono (v n).1.1.re.fL2.integrable_sq (v n).2.1.1.2.1
          fun x => by unfold density; linarith [sq_nonneg ((v n).1.1.im.f x)]
      exact (h1.trans (hN_v n)).trans (le_max_left _ _))
  have him_bd : ∀ n, ‖(v n).1.1.im.fL2.toLp _‖ ≤ Real.sqrt (max N_max 0) := fun n =>
    norm_toLp_le _ (le_max_right _ _) (by
      have h1 : ∫ x, (v n).1.1.im.f x ^ 2 ≤ normSq (v n).1.1 :=
        integral_mono (v n).1.1.im.fL2.integrable_sq (v n).2.1.1.2.1
          fun x => by unfold density; linarith [sq_nonneg ((v n).1.1.re.f x)]
      exact (h1.trans (hN_v n)).trans (le_max_left _ _))
  have hgre_bd : ∀ n i, ‖((v n).1.1.re.gradL2 i).toLp _‖ ≤ Real.sqrt E := fun n i =>
    norm_toLp_le _ hE_pos.le (by
      have h1 : ∫ x, (v n).1.1.re.grad i x ^ 2 ≤ matterT (v n).1.1 :=
        integral_mono ((v n).1.1.re.gradL2 i).integrable_sq (v n).2.1.1.2.2.1
          fun x => (le_add_of_nonneg_right (sq_nonneg ((v n).1.1.im.grad i x))).trans
            (Finset.single_le_sum (f := fun j => (v n).1.1.re.grad j x ^ 2 + (v n).1.1.im.grad j x ^ 2)
              (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      exact h1.trans (hT_v n))
  have hgim_bd : ∀ n i, ‖((v n).1.1.im.gradL2 i).toLp _‖ ≤ Real.sqrt E := fun n i =>
    norm_toLp_le _ hE_pos.le (by
      have h1 : ∫ x, (v n).1.1.im.grad i x ^ 2 ≤ matterT (v n).1.1 :=
        integral_mono ((v n).1.1.im.gradL2 i).integrable_sq (v n).2.1.1.2.2.1
          fun x => (le_add_of_nonneg_left (sq_nonneg ((v n).1.1.re.grad i x))).trans
            (Finset.single_le_sum (f := fun j => (v n).1.1.re.grad j x ^ 2 + (v n).1.1.im.grad j x ^ 2)
              (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      exact h1.trans (hT_v n))
  have hgy_bd : ∀ n i, ‖((v n).1.2.gradL2 i).toLp _‖ ≤ Real.sqrt G_max := fun n i =>
    norm_toLp_le _ hG_pos.le (hG_v n i)
  obtain ⟨τ1, fReLim, hτ1, _, hw_re⟩ :=
    hilbert_bounded_seq_weak_subseq (fun n => (v n).1.1.re.fL2.toLp _) (Real.sqrt_nonneg _) hre_bd
  obtain ⟨τ2, fImLim, hτ2, _, hw_im⟩ :=
    hilbert_bounded_seq_weak_subseq (fun n => (v (τ1 n)).1.1.im.fL2.toLp _) (Real.sqrt_nonneg _)
      (fun n => him_bd (τ1 n))
  obtain ⟨τ3, gReLim, hτ3, hw_gre⟩ :=
    extract_weak_L2_fin3 (fun n i => ((v (τ1 (τ2 n))).1.1.re.gradL2 i).toLp _) (Real.sqrt_nonneg _)
      (fun n i => hgre_bd (τ1 (τ2 n)) i)
  obtain ⟨τ4, gImLim, hτ4, hw_gim⟩ :=
    extract_weak_L2_fin3 (fun n i => ((v (τ1 (τ2 (τ3 n)))).1.1.im.gradL2 i).toLp _) (Real.sqrt_nonneg _)
      (fun n i => hgim_bd (τ1 (τ2 (τ3 n))) i)
  obtain ⟨τ5, gYLim, hτ5, hw_gy⟩ :=
    extract_weak_L2_fin3 (fun n i => ((v (τ1 (τ2 (τ3 (τ4 n))))).1.2.gradL2 i).toLp _) (Real.sqrt_nonneg _)
      (fun n i => hgy_bd (τ1 (τ2 (τ3 (τ4 n)))) i)
  let σ := τ1 ∘ τ2 ∘ τ3 ∘ τ4 ∘ τ5
  have hσ : StrictMono σ := hτ1.comp (hτ2.comp (hτ3.comp (hτ4.comp hτ5)))
  obtain ⟨ψ, yLim, hψ, hae_y, hyLim_bd, hw_gy', hgrad_y_eq⟩ :=
    exists_local_ae_subseq_of_bounded_seg hcap hG_pos (fun n => (v (σ n)).1.2)
      (fun n => (v (σ n)).2.2) (fun n => hG_v (σ n)) gYLim hw_gy
  let idx := σ ∘ ψ
  have hidx_mono : StrictMono idx := hσ.comp hψ
  let w (k : ℕ) := v (idx k)
  have hw_re' : ∀ z, Tendsto (fun k => inner ℝ ((w k).1.1.re.fL2.toLp _) z) atTop (𝓝 (inner ℝ fReLim z)) :=
    fun z => (hw_re z).comp (hτ2.comp (hτ3.comp (hτ4.comp (hτ5.comp hψ)))).tendsto_atTop
  have hw_im' : ∀ z, Tendsto (fun k => inner ℝ ((w k).1.1.im.fL2.toLp _) z) atTop (𝓝 (inner ℝ fImLim z)) :=
    fun z => (hw_im z).comp (hτ3.comp (hτ4.comp (hτ5.comp hψ))).tendsto_atTop
  have hw_gre' : ∀ i z, Tendsto (fun k => inner ℝ (((w k).1.1.re.gradL2 i).toLp _) z) atTop (𝓝 (inner ℝ (gReLim i) z)) :=
    fun i z => (hw_gre i z).comp (hτ4.comp (hτ5.comp hψ)).tendsto_atTop
  have hw_gim' : ∀ i z, Tendsto (fun k => inner ℝ (((w k).1.1.im.gradL2 i).toLp _) z) atTop (𝓝 (inner ℝ (gImLim i) z)) :=
    fun i z => (hw_gim i z).comp (hτ5.comp hψ).tendsto_atTop
  -- Strong L² convergence of `f.re` and `f.im`:
  have hre_strong : Tendsto (fun k => ∫ x, ((w k).1.1.re.f x - fReLim x) ^ 2) atTop (𝓝 0) :=
    h1_tight_weak_implies_strong_L2 (fun k => (w k).1.1.re.f) (fun k => (w k).1.1.re.grad) fReLim
      (fun k => (w k).1.1.re.fL2) (fun k i => (w k).1.1.re.gradL2 i) (Lp.memLp fReLim)
      (fun k => (w k).1.1.re.weak)
      ⟨N_max, fun k =>
        (integral_mono (w k).1.1.re.fL2.integrable_sq (w k).2.1.1.2.1
          fun x => by unfold density; linarith [sq_nonneg ((w k).1.1.im.f x)]).trans (hN_v (idx k))⟩
      ⟨E, fun k i => by
        have h1 : ∫ x, (w k).1.1.re.grad i x ^ 2 ≤ matterT (w k).1.1 :=
          integral_mono ((w k).1.1.re.gradL2 i).integrable_sq (w k).2.1.1.2.2.1
            fun x => (le_add_of_nonneg_right (sq_nonneg ((w k).1.1.im.grad i x))).trans
              (Finset.single_le_sum (f := fun j => (w k).1.1.re.grad j x ^ 2 + (w k).1.1.im.grad j x ^ 2)
                (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
        exact h1.trans (hT_v (idx k))⟩
      (fun ε hε => by
        obtain ⟨R, hR, hR_lt⟩ := htight ε hε
        refine ⟨R, hR, fun k => ?_⟩
        have hle : ∫ x in (EuBall 0 R)ᶜ, (w k).1.1.re.f x ^ 2 ≤
            ∫ x in (EuBall 0 R)ᶜ, density (w k).1.1 x :=
          setIntegral_mono_on (w k).1.1.re.fL2.integrable_sq.integrableOn
            (w k).2.1.1.2.1.integrableOn
            (measurableSet_euBall 0 R).compl
            fun x _ => by unfold density; linarith [sq_nonneg ((w k).1.1.im.f x)]
        exact lt_of_le_of_lt hle (hR_lt (idx k + N0)))
      (fun v => by simpa [toLp_coeFn_eq fReLim] using hw_re' v)
  have him_strong : Tendsto (fun k => ∫ x, ((w k).1.1.im.f x - fImLim x) ^ 2) atTop (𝓝 0) :=
    h1_tight_weak_implies_strong_L2 (fun k => (w k).1.1.im.f) (fun k => (w k).1.1.im.grad) fImLim
      (fun k => (w k).1.1.im.fL2) (fun k i => (w k).1.1.im.gradL2 i) (Lp.memLp fImLim)
      (fun k => (w k).1.1.im.weak)
      ⟨N_max, fun k =>
        (integral_mono (w k).1.1.im.fL2.integrable_sq (w k).2.1.1.2.1
          fun x => by unfold density; linarith [sq_nonneg ((w k).1.1.re.f x)]).trans (hN_v (idx k))⟩
      ⟨E, fun k i => by
        have h1 : ∫ x, (w k).1.1.im.grad i x ^ 2 ≤ matterT (w k).1.1 :=
          integral_mono ((w k).1.1.im.gradL2 i).integrable_sq (w k).2.1.1.2.2.1
            fun x => (le_add_of_nonneg_left (sq_nonneg ((w k).1.1.re.grad i x))).trans
              (Finset.single_le_sum (f := fun j => (w k).1.1.re.grad j x ^ 2 + (w k).1.1.im.grad j x ^ 2)
                (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
        exact h1.trans (hT_v (idx k))⟩
      (fun ε hε => by
        obtain ⟨R, hR, hR_lt⟩ := htight ε hε
        refine ⟨R, hR, fun k => ?_⟩
        have hle : ∫ x in (EuBall 0 R)ᶜ, (w k).1.1.im.f x ^ 2 ≤
            ∫ x in (EuBall 0 R)ᶜ, density (w k).1.1 x :=
          setIntegral_mono_on (w k).1.1.im.fL2.integrable_sq.integrableOn
            (w k).2.1.1.2.1.integrableOn
            (measurableSet_euBall 0 R).compl
            fun x _ => by unfold density; linarith [sq_nonneg ((w k).1.1.re.f x)]
        exact lt_of_le_of_lt hle (hR_lt (idx k + N0)))
      (fun v => by simpa [toLp_coeFn_eq fImLim] using hw_im' v)
  -- Assemble `fLim : MatterProfile`:
  let fLim : MatterProfile :=
    { re := { f := fReLim, grad := fun i => gReLim i
              fL2 := Lp.memLp fReLim, gradL2 := fun i => Lp.memLp (gReLim i)
              weak := weakGradient_of_weak_L2_limit (fun k => (w k).1.1.re.f)
                (fun k => (w k).1.1.re.grad) fReLim (fun i => gReLim i)
                (fun k => (w k).1.1.re.fL2) (fun k i => (w k).1.1.re.gradL2 i)
                (Lp.memLp fReLim) (fun i => Lp.memLp (gReLim i))
                (fun v => by simpa [toLp_coeFn_eq fReLim] using hw_re' v)
                (fun i v => by simpa [toLp_coeFn_eq (gReLim i)] using hw_gre' i v)
                (fun k => (w k).1.1.re.weak) }
      im := { f := fImLim, grad := fun i => gImLim i
              fL2 := Lp.memLp fImLim, gradL2 := fun i => Lp.memLp (gImLim i)
              weak := weakGradient_of_weak_L2_limit (fun k => (w k).1.1.im.f)
                (fun k => (w k).1.1.im.grad) fImLim (fun i => gImLim i)
                (fun k => (w k).1.1.im.fL2) (fun k i => (w k).1.1.im.gradL2 i)
                (Lp.memLp fImLim) (fun i => Lp.memLp (gImLim i))
                (fun v => by simpa [toLp_coeFn_eq fImLim] using hw_im' v)
                (fun i v => by simpa [toLp_coeFn_eq (gImLim i)] using hw_gim' i v)
                (fun k => (w k).1.1.im.weak) } }
  -- `L¹` convergence of `density` and `potential`:
  have hρ_L1 : Tendsto (fun k => ∫ x, |density (w k).1.1 x - density fLim x|) atTop (𝓝 0) :=
    flat_density_L1_tendsto_of_L2 (fun k => (w k).1.1) fLim hre_strong him_strong
  have hP_L1 : Tendsto (fun k => ∫ x, |potential p (density (w k).1.1 x) - potential p (density fLim x)|)
      atTop (𝓝 0) := by
    have hlim : Tendsto (fun k => p.m ^ 2 * ∫ x, |density (w k).1.1 x - density fLim x|) atTop (𝓝 0) := by
      simpa using hρ_L1.const_mul (p.m ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
      (Eventually.of_forall fun k => ?_)
    rw [← integral_const_mul]
    have hf_dens_int : Integrable (density fLim) volume :=
      (Lp.memLp fReLim).integrable_sq.add (Lp.memLp fImLim).integrable_sq
    have hf_pot_int : Integrable (fun x => potential p (density fLim x)) volume := by
      refine (hf_dens_int.const_mul (p.m ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
      · have hmp : Measurable (potential p) := by
          unfold potential SSZPaper.saturatingPotential
          exact (measurable_const.mul measurable_id).add
            (measurable_const.mul (Real.measurable_log.comp
              (measurable_const.add (measurable_const.mul measurable_id))))
        exact (hmp.comp_aemeasurable hf_dens_int.1.aemeasurable).aestronglyMeasurable
      · have hd0 := density_nonnegative fLim x
        rw [Real.norm_of_nonneg ((concrete_potential_lower p _ hd0).trans' (mul_nonneg (sq_nonneg _) hd0))]
        exact concrete_potential_upper p _ hd0
    have hcoef_eq : |p.m ^ 2 - p.lam| + p.lam = p.m ^ 2 := by
      rw [abs_of_pos (by linarith [p.lamLt])]; ring
    exact integral_mono ((w k).2.1.1.2.2.2.sub hf_pot_int).abs
      (((w k).2.1.1.2.1.sub hf_dens_int).abs.const_mul _)
      fun x => by
        simpa [hcoef_eq] using flat_potential_lipschitz p (density_nonnegative (w k).1.1 x) (density_nonnegative fLim x)
  have hf_dens_int : Integrable (density fLim) volume :=
    (Lp.memLp fReLim).integrable_sq.add (Lp.memLp fImLim).integrable_sq
  have hf_pot_int : Integrable (fun x => potential p (density fLim x)) volume := by
    refine (hf_dens_int.const_mul (p.m ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hmp : Measurable (potential p) := by
        unfold potential SSZPaper.saturatingPotential
        exact (measurable_const.mul measurable_id).add
          (measurable_const.mul (Real.measurable_log.comp
            (measurable_const.add (measurable_const.mul measurable_id))))
      exact (hmp.comp_aemeasurable hf_dens_int.1.aemeasurable).aestronglyMeasurable
    · have hd0 := density_nonnegative fLim x
      rw [Real.norm_of_nonneg ((concrete_potential_lower p _ hd0).trans' (mul_nonneg (sq_nonneg _) hd0))]
      exact concrete_potential_upper p _ hd0
  have hf_grad_int : Integrable (matterGradientSq fLim) volume :=
    integrable_finsetSum Finset.univ fun i _ =>
      (Lp.memLp (gReLim i)).integrable_sq.add (Lp.memLp (gImLim i)).integrable_sq
  have hy_grad_int : Integrable (fieldGradientSq yLim) volume :=
    integrable_finsetSum Finset.univ fun i _ => (yLim.gradL2 i).integrable_sq
  -- Nonvanishing of `normSq fLim`:
  have hf_N_pos : 0 < normSq fLim := by
    have hball_tend : Tendsto (fun k => ∫ x in EuBall (0 : Space) 2, density (w k).1.1 x)
        atTop (𝓝 (∫ x in EuBall (0 : Space) 2, density fLim x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hρ_L1
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun k => ?_)
      rw [Real.norm_eq_abs, ← integral_sub (w k).2.1.1.2.1.integrableOn hf_dens_int.integrableOn]
      exact abs_integral_le_integral_abs.trans
        (setIntegral_le_integral ((w k).2.1.1.2.1.sub hf_dens_int).abs
          (Eventually.of_forall fun _ => abs_nonneg _))
    have hc_le : c ≤ ∫ x in EuBall (0 : Space) 2, density fLim x :=
      ge_of_tendsto hball_tend (Eventually.of_forall fun k => hc_loc (idx k + N0))
    have hle_all : ∫ x in EuBall (0 : Space) 2, density fLim x ≤ normSq fLim :=
      setIntegral_le_integral hf_dens_int (Eventually.of_forall fun x => density_nonnegative _ x)
    linarith
  have hJ_int : Integrable (fun x => Real.exp (-4 * yLim.y x) * density fLim x) volume :=
    (hf_dens_int.const_mul (Real.exp (4 * cap))).mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable
        (yLim.yL6.aestronglyMeasurable.const_mul (-4))).mul hf_dens_int.1)
      (hyLim_bd.mono fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (density_nonnegative _ x))]
        exact mul_le_mul_of_nonneg_right (cap_exp_bounds hx.1 hx.2).1.2 (density_nonnegative _ x))
  have hJ_pos : 0 < weightedNorm fLim yLim := by
    have hle : normSq fLim ≤ weightedNorm fLim yLim :=
      integral_mono_ae hf_dens_int hJ_int (hyLim_bd.mono fun x hx =>
        le_mul_of_one_le_left (density_nonnegative _ x) (cap_exp_bounds hx.1 hx.2).1.1)
    exact lt_of_lt_of_le hf_N_pos hle
  have hV_int : Integrable (fun x => Real.exp (-2 * yLim.y x) * potential p (density fLim x)) volume :=
    (hf_pot_int.const_mul (Real.exp (2 * cap))).mono'
      ((Real.continuous_exp.comp_aestronglyMeasurable
        (yLim.yL6.aestronglyMeasurable.const_mul (-2))).mul hf_pot_int.1)
      (hyLim_bd.mono fun x hx => by
        have hp0 : 0 ≤ potential p (density fLim x) :=
          (concrete_potential_lower p _ (density_nonnegative _ x)).trans'
            (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hp0)]
        exact mul_le_mul_of_nonneg_right (cap_exp_bounds hx.1 hx.2).2.1.2 hp0)
  let uLim : CapDomain p cap :=
    ⟨(fLim, yLim), ⟨⟨⟨hf_N_pos, hf_dens_int, hf_grad_int, hf_pot_int⟩,
      hJ_pos, hJ_int, hV_int, hy_grad_int⟩, hyLim_bd⟩⟩
  -- Convergence of `J` and `V`:
  have hJ_tend : Tendsto (fun k => weightedNorm (w k).1.1 (w k).1.2)
      atTop (𝓝 (weightedNorm fLim yLim)) :=
    weighted_integral_tendsto (Real.exp_nonneg (4 * cap))
      (fun k => Real.continuous_exp.comp_aestronglyMeasurable
        ((w k).1.2.yL6.aestronglyMeasurable.const_mul (-4)))
      (fun k => (w k).2.2.mono fun x hx => ⟨Real.exp_nonneg _, (cap_exp_bounds hx.1 hx.2).1.2⟩)
      (hyLim_bd.mono fun x hx => ⟨Real.exp_nonneg _, (cap_exp_bounds hx.1 hx.2).1.2⟩)
      (hae_y.mono fun x hx => (Real.continuous_exp.tendsto _).comp (hx.const_mul (-4)))
      (fun k => (w k).2.1.1.2.1) hf_dens_int
      (fun k x => density_nonnegative _ x) (fun x => density_nonnegative _ x) hρ_L1
  have hV_tend : Tendsto (fun k => weightedV p (w k).1.1 (w k).1.2)
      atTop (𝓝 (weightedV p fLim yLim)) :=
    weighted_integral_tendsto (Real.exp_nonneg (2 * cap))
      (fun k => Real.continuous_exp.comp_aestronglyMeasurable
        ((w k).1.2.yL6.aestronglyMeasurable.const_mul (-2)))
      (fun k => (w k).2.2.mono fun x hx => ⟨Real.exp_nonneg _, (cap_exp_bounds hx.1 hx.2).2.1.2⟩)
      (hyLim_bd.mono fun x hx => ⟨Real.exp_nonneg _, (cap_exp_bounds hx.1 hx.2).2.1.2⟩)
      (hae_y.mono fun x hx => (Real.continuous_exp.tendsto _).comp (hx.const_mul (-2)))
      (fun k => (w k).2.1.1.2.2.2) hf_pot_int
      (fun k x => (concrete_potential_lower p _ (density_nonnegative _ x)).trans'
        (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))
      (fun x => (concrete_potential_lower p _ (density_nonnegative _ x)).trans'
        (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))) hP_L1
  have hK_tend : Tendsto (fun k => Q ^ 2 / (4 * weightedNorm (w k).1.1 (w k).1.2))
      atTop (𝓝 (Q ^ 2 / (4 * weightedNorm fLim yLim))) :=
    tendsto_const_nhds.div (hJ_tend.const_mul 4) (by positivity)
  -- Energy convergence for `T + W₂` and weak LSC for all 9 gradient components:
  have hE_tend : Tendsto (fun k => capFunctional p cap Q (w k)) atTop (𝓝 e) :=
    hmin_v.2.comp hidx_mono.tendsto_atTop
  have hTW_tend : Tendsto (fun k => matterT (w k).1.1 + W2 p (w k).1.2) atTop
      (𝓝 (e - Q ^ 2 / (4 * weightedNorm fLim yLim) - weightedV p fLim yLim)) := by
    have h1 := (hE_tend.sub hK_tend).sub hV_tend
    refine h1.congr fun k => ?_
    change Q ^ 2 / (4 * weightedNorm (w k).1.1 (w k).1.2) + matterT (w k).1.1 +
        weightedV p (w k).1.1 (w k).1.2 + W2 p (w k).1.2 -
        Q ^ 2 / (4 * weightedNorm (w k).1.1 (w k).1.2) - weightedV p (w k).1.1 (w k).1.2 = _
    ring
  have hπG_pos : 0 < 8 * Real.pi * p.G := by have := p.GPos; positivity
  have hsq_eq : ∀ {f : Space → ℝ} (hf : MemLp f 2 volume), ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 :=
    fun {f} hf => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hf.coeFn_toLp] with x hx; simp [hx, sq]
  let gTerms (n : ℕ) : Fin 9 → ℝ
    | ⟨0, _⟩ => ∫ x, (w n).1.1.re.grad 0 x ^ 2
    | ⟨1, _⟩ => ∫ x, (w n).1.1.re.grad 1 x ^ 2
    | ⟨2, _⟩ => ∫ x, (w n).1.1.re.grad 2 x ^ 2
    | ⟨3, _⟩ => ∫ x, (w n).1.1.im.grad 0 x ^ 2
    | ⟨4, _⟩ => ∫ x, (w n).1.1.im.grad 1 x ^ 2
    | ⟨5, _⟩ => ∫ x, (w n).1.1.im.grad 2 x ^ 2
    | ⟨6, _⟩ => (1 / (8 * Real.pi * p.G)) * ∫ x, (w n).1.2.grad 0 x ^ 2
    | ⟨7, _⟩ => (1 / (8 * Real.pi * p.G)) * ∫ x, (w n).1.2.grad 1 x ^ 2
    | ⟨8, _⟩ => (1 / (8 * Real.pi * p.G)) * ∫ x, (w n).1.2.grad 2 x ^ 2
  let gLimTerms : Fin 9 → ℝ
    | ⟨0, _⟩ => ∫ x, gReLim 0 x ^ 2
    | ⟨1, _⟩ => ∫ x, gReLim 1 x ^ 2
    | ⟨2, _⟩ => ∫ x, gReLim 2 x ^ 2
    | ⟨3, _⟩ => ∫ x, gImLim 0 x ^ 2
    | ⟨4, _⟩ => ∫ x, gImLim 1 x ^ 2
    | ⟨5, _⟩ => ∫ x, gImLim 2 x ^ 2
    | ⟨6, _⟩ => (1 / (8 * Real.pi * p.G)) * ∫ x, gYLim 0 x ^ 2
    | ⟨7, _⟩ => (1 / (8 * Real.pi * p.G)) * ∫ x, gYLim 1 x ^ 2
    | ⟨8, _⟩ => (1 / (8 * Real.pi * p.G)) * ∫ x, gYLim 2 x ^ 2
  have hsum_eq : ∀ n, ∑ j : Fin 9, gTerms n j = matterT (w n).1.1 + W2 p (w n).1.2 := fun n => by
    have hfin : ∑ j : Fin 9, gTerms n j = gTerms n 0 + gTerms n 1 + gTerms n 2 +
        gTerms n 3 + gTerms n 4 + gTerms n 5 + gTerms n 6 + gTerms n 7 + gTerms n 8 := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_one]; simp only [Fin.reduceSucc]; ring
    rw [hfin]
    have hT_eq : matterT (w n).1.1 =
        (∫ x, (w n).1.1.re.grad 0 x ^ 2) + (∫ x, (w n).1.1.re.grad 1 x ^ 2) +
        (∫ x, (w n).1.1.re.grad 2 x ^ 2) + (∫ x, (w n).1.1.im.grad 0 x ^ 2) +
        (∫ x, (w n).1.1.im.grad 1 x ^ 2) + (∫ x, (w n).1.1.im.grad 2 x ^ 2) := by
      unfold matterT matterGradientSq
      rw [integral_finsetSum Finset.univ
        (f := fun i x => (w n).1.1.re.grad i x ^ 2 + (w n).1.1.im.grad i x ^ 2)
        fun i _ => (((w n).1.1.re.gradL2 i).integrable_sq).add (((w n).1.1.im.gradL2 i).integrable_sq),
        Fin.sum_univ_three]
      rw [integral_add ((w n).1.1.re.gradL2 0).integrable_sq ((w n).1.1.im.gradL2 0).integrable_sq,
        integral_add ((w n).1.1.re.gradL2 1).integrable_sq ((w n).1.1.im.gradL2 1).integrable_sq,
        integral_add ((w n).1.1.re.gradL2 2).integrable_sq ((w n).1.1.im.gradL2 2).integrable_sq]
      ring
    have hW_eq : W2 p (w n).1.2 =
        (1 / (8 * Real.pi * p.G)) * (∫ x, (w n).1.2.grad 0 x ^ 2) +
        (1 / (8 * Real.pi * p.G)) * (∫ x, (w n).1.2.grad 1 x ^ 2) +
        (1 / (8 * Real.pi * p.G)) * (∫ x, (w n).1.2.grad 2 x ^ 2) := by
      unfold W2 fieldGradientSq
      rw [integral_finsetSum Finset.univ fun i _ => ((w n).1.2.gradL2 i).integrable_sq,
        Fin.sum_univ_three]
      ring
    rw [hT_eq, hW_eq]
    change gTerms n 0 + gTerms n 1 + gTerms n 2 + gTerms n 3 + gTerms n 4 +
      gTerms n 5 + gTerms n 6 + gTerms n 7 + gTerms n 8 = _
    dsimp only [gTerms]; ring
  have hsum_lim : ∑ j : Fin 9, gLimTerms j = matterT fLim + W2 p yLim := by
    have hT_eq : matterT fLim =
        (∫ x, gReLim 0 x ^ 2) + (∫ x, gReLim 1 x ^ 2) + (∫ x, gReLim 2 x ^ 2) +
        (∫ x, gImLim 0 x ^ 2) + (∫ x, gImLim 1 x ^ 2) + (∫ x, gImLim 2 x ^ 2) := by
      unfold matterT matterGradientSq
      rw [integral_finsetSum Finset.univ
        (f := fun i x => gReLim i x ^ 2 + gImLim i x ^ 2)
        fun i _ => ((Lp.memLp (gReLim i)).integrable_sq).add ((Lp.memLp (gImLim i)).integrable_sq),
        Fin.sum_univ_three]
      rw [integral_add (Lp.memLp (gReLim 0)).integrable_sq (Lp.memLp (gImLim 0)).integrable_sq,
        integral_add (Lp.memLp (gReLim 1)).integrable_sq (Lp.memLp (gImLim 1)).integrable_sq,
        integral_add (Lp.memLp (gReLim 2)).integrable_sq (Lp.memLp (gImLim 2)).integrable_sq]
      ring
    have hW_eq : W2 p yLim =
        (1 / (8 * Real.pi * p.G)) * (∫ x, gYLim 0 x ^ 2) +
        (1 / (8 * Real.pi * p.G)) * (∫ x, gYLim 1 x ^ 2) +
        (1 / (8 * Real.pi * p.G)) * (∫ x, gYLim 2 x ^ 2) := by
      unfold W2 fieldGradientSq
      have hy_ae : ∫ x, (∑ i : Fin 3, yLim.grad i x ^ 2) = ∫ x, ∑ i : Fin 3, gYLim i x ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hgrad_y_eq] with x hx
        refine Finset.sum_congr rfl fun i _ => by rw [hx i]
      rw [hy_ae, integral_finsetSum Finset.univ fun i _ => (Lp.memLp (gYLim i)).integrable_sq,
        Fin.sum_univ_three]
      ring
    rw [hT_eq, hW_eq]
    rw [show (∑ j : Fin 9, gLimTerms j) = gLimTerms 0 + gLimTerms 1 + gLimTerms 2 +
      gLimTerms 3 + gLimTerms 4 + gLimTerms 5 + gLimTerms 6 + gLimTerms 7 + gLimTerms 8 by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_one]; simp only [Fin.reduceSucc]; ring]
    dsimp only [gLimTerms]; ring
  have hlsc_j : ∀ (j : Fin 9) (ε : ℝ), 0 < ε → ∀ᶠ n in atTop, gLimTerms j - ε ≤ gTerms n j := by
    intro j ε hε
    have hnorm_lp : ∀ g : Lp ℝ 2 (volume : Measure Space), ‖g‖ ^ 2 = ∫ x, g x ^ 2 := fun g => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp [sq]
    fin_cases j
    · filter_upwards [flat_l2_norm_sq_lsc _ (gReLim 0) (hw_gre' 0) ε hε] with n hn
      rw [hsq_eq, hnorm_lp] at hn; exact hn
    · filter_upwards [flat_l2_norm_sq_lsc _ (gReLim 1) (hw_gre' 1) ε hε] with n hn
      rw [hsq_eq, hnorm_lp] at hn; exact hn
    · filter_upwards [flat_l2_norm_sq_lsc _ (gReLim 2) (hw_gre' 2) ε hε] with n hn
      rw [hsq_eq, hnorm_lp] at hn; exact hn
    · filter_upwards [flat_l2_norm_sq_lsc _ (gImLim 0) (hw_gim' 0) ε hε] with n hn
      rw [hsq_eq, hnorm_lp] at hn; exact hn
    · filter_upwards [flat_l2_norm_sq_lsc _ (gImLim 1) (hw_gim' 1) ε hε] with n hn
      rw [hsq_eq, hnorm_lp] at hn; exact hn
    · filter_upwards [flat_l2_norm_sq_lsc _ (gImLim 2) (hw_gim' 2) ε hε] with n hn
      rw [hsq_eq, hnorm_lp] at hn; exact hn
    · filter_upwards [flat_l2_norm_sq_lsc _ (gYLim 0) (hw_gy' 0) (ε * (8 * Real.pi * p.G)) (by positivity)] with n hn
      rw [hsq_eq, hnorm_lp] at hn
      change 1 / (8 * Real.pi * p.G) * (∫ x, gYLim 0 x ^ 2) - ε ≤
        1 / (8 * Real.pi * p.G) * (∫ x, (v (σ (ψ n))).1.2.grad 0 x ^ 2)
      have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1 / (8 * Real.pi * p.G))
      have heq : 1 / (8 * Real.pi * p.G) * ((∫ x, gYLim 0 x ^ 2) - ε * (8 * Real.pi * p.G)) =
          1 / (8 * Real.pi * p.G) * (∫ x, gYLim 0 x ^ 2) - ε := by
        field_simp [hπG_pos.ne', p.GPos.ne']
      linarith
    · filter_upwards [flat_l2_norm_sq_lsc _ (gYLim 1) (hw_gy' 1) (ε * (8 * Real.pi * p.G)) (by positivity)] with n hn
      rw [hsq_eq, hnorm_lp] at hn
      change 1 / (8 * Real.pi * p.G) * (∫ x, gYLim 1 x ^ 2) - ε ≤
        1 / (8 * Real.pi * p.G) * (∫ x, (v (σ (ψ n))).1.2.grad 1 x ^ 2)
      have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1 / (8 * Real.pi * p.G))
      have heq : 1 / (8 * Real.pi * p.G) * ((∫ x, gYLim 1 x ^ 2) - ε * (8 * Real.pi * p.G)) =
          1 / (8 * Real.pi * p.G) * (∫ x, gYLim 1 x ^ 2) - ε := by
        field_simp [hπG_pos.ne', p.GPos.ne']
      linarith
    · filter_upwards [flat_l2_norm_sq_lsc _ (gYLim 2) (hw_gy' 2) (ε * (8 * Real.pi * p.G)) (by positivity)] with n hn
      rw [hsq_eq, hnorm_lp] at hn
      change 1 / (8 * Real.pi * p.G) * (∫ x, gYLim 2 x ^ 2) - ε ≤
        1 / (8 * Real.pi * p.G) * (∫ x, (v (σ (ψ n))).1.2.grad 2 x ^ 2)
      have hmul := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 1 / (8 * Real.pi * p.G))
      have heq : 1 / (8 * Real.pi * p.G) * ((∫ x, gYLim 2 x ^ 2) - ε * (8 * Real.pi * p.G)) =
          1 / (8 * Real.pi * p.G) * (∫ x, gYLim 2 x ^ 2) - ε := by
        field_simp [hπG_pos.ne', p.GPos.ne']
      linarith
  have hTW_lim_le : matterT fLim + W2 p yLim ≤
      e - Q ^ 2 / (4 * weightedNorm fLim yLim) - weightedV p fLim yLim := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev_all : ∀ᶠ n in atTop, ∀ j : Fin 9, gLimTerms j - ε / 9 ≤ gTerms n j :=
      eventually_all.mpr fun j => hlsc_j j (ε / 9) (by positivity)
    have hsum_ev : ∀ᶠ n in atTop, matterT fLim + W2 p yLim - ε ≤ matterT (w n).1.1 + W2 p (w n).1.2 := by
      filter_upwards [hev_all] with n hn
      have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hn j
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, hsum_lim, hsum_eq] at h1
      have h9 : (9 : ℝ) * (ε / 9) = ε := by ring
      linarith
    have hle := ge_of_tendsto hTW_tend hsum_ev
    linarith
  have hE_uLim_le : capFunctional p cap Q uLim ≤ e := by
    change Q ^ 2 / (4 * weightedNorm fLim yLim) + matterT fLim + weightedV p fLim yLim + W2 p yLim ≤ e
    linarith
  have hE_uLim_eq : capFunctional p cap Q uLim = e :=
    le_antisymm hE_uLim_le (hmin.1.1 uLim)
  have huLim_min : SSZPaper.GlobalMinimum (capFunctional p cap Q) uLim :=
    fun z => hE_uLim_eq.le.trans (hmin.1.1 z)
  have hsum_tend : Tendsto (fun n => ∑ j : Fin 9, gTerms n j) atTop (𝓝 (∑ j : Fin 9, gLimTerms j)) := by
    have hTW_eq : e - Q ^ 2 / (4 * weightedNorm fLim yLim) - weightedV p fLim yLim =
        matterT fLim + W2 p yLim := by
      have : Q ^ 2 / (4 * weightedNorm fLim yLim) + matterT fLim + weightedV p fLim yLim + W2 p yLim = e :=
        hE_uLim_eq
      linarith
    rw [hTW_eq] at hTW_tend
    rw [hsum_lim]
    exact hTW_tend.congr fun n => (hsum_eq n).symm
  have hj_tend := flat_tendsto_of_sum_and_lsc (by norm_num : 0 < 9) (fun j n => gTerms n j) gLimTerms hsum_tend hlsc_j
  -- Strong L² convergence of all 9 gradient components:
  have hnorm_of_sq : ∀ {fn : ℕ → Space → ℝ} {f : Space → ℝ}
      (hfn : ∀ n, MemLp (fn n) 2 volume) (hf : MemLp f 2 volume),
      Tendsto (fun n => ∫ x, fn n x ^ 2) atTop (𝓝 (∫ x, f x ^ 2)) →
      Tendsto (fun n => ‖(hfn n).toLp (fn n)‖) atTop (𝓝 ‖hf.toLp f‖) := fun {fn} {f} hfn hf ht => by
    have h1 := (Real.continuous_sqrt.tendsto _).comp ht
    have h_eq : ∀ n, Real.sqrt (∫ x, fn n x ^ 2) = ‖(hfn n).toLp (fn n)‖ := fun n => by
      rw [← hsq_eq (hfn n), Real.sqrt_sq (norm_nonneg _)]
    have h_eq' : Real.sqrt (∫ x, f x ^ 2) = ‖hf.toLp f‖ := by
      rw [← hsq_eq hf, Real.sqrt_sq (norm_nonneg _)]
    rw [h_eq'] at h1
    exact h1.congr h_eq
  have hgre_strong : ∀ i : Fin 3, Tendsto (fun n => ∫ x, ((w n).1.1.re.grad i x - gReLim i x) ^ 2)
      atTop (𝓝 0) := fun i =>
    flat_l2_sq_tendsto_of_weak_and_norm _ _ (fun n => (w n).1.1.re.gradL2 i) (Lp.memLp (gReLim i))
      (fun v => by simpa [toLp_coeFn_eq (gReLim i)] using hw_gre' i v)
      (hnorm_of_sq (fun n => (w n).1.1.re.gradL2 i) (Lp.memLp (gReLim i))
        (by fin_cases i; exact hj_tend ⟨0, by omega⟩; exact hj_tend ⟨1, by omega⟩; exact hj_tend ⟨2, by omega⟩))
  have hgim_strong : ∀ i : Fin 3, Tendsto (fun n => ∫ x, ((w n).1.1.im.grad i x - gImLim i x) ^ 2)
      atTop (𝓝 0) := fun i =>
    flat_l2_sq_tendsto_of_weak_and_norm _ _ (fun n => (w n).1.1.im.gradL2 i) (Lp.memLp (gImLim i))
      (fun v => by simpa [toLp_coeFn_eq (gImLim i)] using hw_gim' i v)
      (hnorm_of_sq (fun n => (w n).1.1.im.gradL2 i) (Lp.memLp (gImLim i))
        (by fin_cases i; exact hj_tend ⟨3, by omega⟩; exact hj_tend ⟨4, by omega⟩; exact hj_tend ⟨5, by omega⟩))
  have hgy_strong : ∀ i : Fin 3, Tendsto (fun n => ∫ x, ((w n).1.2.grad i x - gYLim i x) ^ 2)
      atTop (𝓝 0) := fun i => by
    have ht_sc : Tendsto (fun n => (1 / (8 * Real.pi * p.G)) * ∫ x, (w n).1.2.grad i x ^ 2)
        atTop (𝓝 ((1 / (8 * Real.pi * p.G)) * ∫ x, gYLim i x ^ 2)) := by
      fin_cases i; exact hj_tend ⟨6, by omega⟩; exact hj_tend ⟨7, by omega⟩; exact hj_tend ⟨8, by omega⟩
    have ht : Tendsto (fun n => ∫ x, (w n).1.2.grad i x ^ 2) atTop (𝓝 (∫ x, gYLim i x ^ 2)) := by
      have h := ht_sc.const_mul (8 * Real.pi * p.G)
      have hmul_eq : ∀ x : ℝ, 8 * Real.pi * p.G * (1 / (8 * Real.pi * p.G) * x) = x := fun x => by
        field_simp [hπG_pos.ne', p.GPos.ne']
      rw [hmul_eq] at h
      exact h.congr fun n => hmul_eq _
    have hwy_i : ∀ v : Lp ℝ 2 (volume : Measure Space),
        Tendsto (fun n => inner ℝ (((w n).1.2.gradL2 i).toLp _) v) atTop
          (𝓝 (inner ℝ ((Lp.memLp (gYLim i)).toLp _) v)) := fun v => by
      simpa [toLp_coeFn_eq (gYLim i), w, idx, Function.comp_apply] using hw_gy' i v
    exact flat_l2_sq_tendsto_of_weak_and_norm _ _ (fun n => (w n).1.2.gradL2 i) (Lp.memLp (gYLim i))
      hwy_i (hnorm_of_sq (fun n => (w n).1.2.gradL2 i) (Lp.memLp (gYLim i)) ht)
  -- Final export:
  let finalIdx (k : ℕ) := φ (idx k + N0)
  let finalShift (k : ℕ) := a (idx k + N0)
  have hfinal_mono : StrictMono finalIdx := fun i j hij =>
    hφ_mono (Nat.add_lt_add_right (hidx_mono hij) N0)
  refine ⟨uLim, finalIdx, finalShift, hfinal_mono, huLim_min, ?_⟩
  have hsum_dist : Tendsto (fun k =>
      ((∫ x, ((w k).1.1.re.f x - fReLim x) ^ 2) + (∫ x, ((w k).1.1.im.f x - fImLim x) ^ 2)) +
      (∑ i : Fin 3, ((∫ x, ((w k).1.1.re.grad i x - gReLim i x) ^ 2) +
        (∫ x, ((w k).1.1.im.grad i x - gImLim i x) ^ 2))) +
      (∑ i : Fin 3, ∫ x, ((w k).1.2.grad i x - gYLim i x) ^ 2)) atTop (𝓝 0) := by
    have h1 := hre_strong.add him_strong
    have h2 : Tendsto (fun k => ∑ i : Fin 3, ((∫ x, ((w k).1.1.re.grad i x - gReLim i x) ^ 2) +
        (∫ x, ((w k).1.1.im.grad i x - gImLim i x) ^ 2))) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => (hgre_strong i).add (hgim_strong i)
    have h3 : Tendsto (fun k => ∑ i : Fin 3, ∫ x, ((w k).1.2.grad i x - gYLim i x) ^ 2)
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => hgy_strong i
    simpa using (h1.add h2).add h3
  refine hsum_dist.congr fun k => ?_
  have hw_eq : w k = shiftCap (seq (finalIdx k)) (finalShift k) := hu_eq (idx k + N0)
  unfold matterDistanceSq fieldDistanceSq
  rw [hw_eq]
  have h_re_int : (∫ x, ((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.re.f x - fReLim x) ^ 2) +
      (∫ x, ((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.im.f x - fImLim x) ^ 2) =
      ∫ x, ((seq (finalIdx k)).1.1.re.f (x + finalShift k) - fReLim x) ^ 2 +
        ((seq (finalIdx k)).1.1.im.f (x + finalShift k) - fImLim x) ^ 2 := by
    exact (integral_add
      (((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.re.fL2.sub (Lp.memLp fReLim)).integrable_sq)
      (((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.im.fL2.sub (Lp.memLp fImLim)).integrable_sq)).symm
  have h_gr_int : ∑ i : Fin 3,
      ((∫ x, ((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.re.grad i x - gReLim i x) ^ 2) +
        (∫ x, ((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.im.grad i x - gImLim i x) ^ 2)) =
      ∫ x, ∑ i : Fin 3, (((seq (finalIdx k)).1.1.re.grad i (x + finalShift k) - gReLim i x) ^ 2 +
        ((seq (finalIdx k)).1.1.im.grad i (x + finalShift k) - gImLim i x) ^ 2) := by
    have h1 : ∀ i : Fin 3,
        (∫ x, ((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.re.grad i x - gReLim i x) ^ 2) +
        (∫ x, ((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.im.grad i x - gImLim i x) ^ 2) =
        ∫ x, (((seq (finalIdx k)).1.1.re.grad i (x + finalShift k) - gReLim i x) ^ 2 +
          ((seq (finalIdx k)).1.1.im.grad i (x + finalShift k) - gImLim i x) ^ 2) := fun i =>
      (integral_add
        ((((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.re.gradL2 i).sub (Lp.memLp (gReLim i))).integrable_sq)
        ((((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.im.gradL2 i).sub (Lp.memLp (gImLim i))).integrable_sq)).symm
    simp_rw [h1]
    exact (integral_finsetSum Finset.univ fun i _ =>
      ((((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.re.gradL2 i).sub (Lp.memLp (gReLim i))).integrable_sq).add
      ((((shiftCap (seq (finalIdx k)) (finalShift k)).1.1.im.gradL2 i).sub (Lp.memLp (gImLim i))).integrable_sq)).symm
  have h_gy_int : ∑ i : Fin 3,
      ∫ x, ((shiftCap (seq (finalIdx k)) (finalShift k)).1.2.grad i x - gYLim i x) ^ 2 =
      ∫ x, ∑ i : Fin 3, ((seq (finalIdx k)).1.2.grad i (x + finalShift k) - gYLim i x) ^ 2 :=
    (integral_finsetSum Finset.univ fun i _ =>
      (((shiftCap (seq (finalIdx k)) (finalShift k)).1.2.gradL2 i).sub (Lp.memLp (gYLim i))).integrable_sq).symm
  rw [h_re_int, h_gr_int, h_gy_int]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_all_iff.mpr hgrad_y_eq] with x hx
  refine Finset.sum_congr rfl fun i _ => ?_
  change (_ - gYLim i x) ^ 2 = (_ - yLim.grad i x) ^ 2
  rw [hx i]

/-! ## 5. Hauptsatz T03: `CappedGravityExistenceTarget` -/

theorem capped_gravity_existence_target (p : Parameters) : CappedGravityExistenceTarget p :=
  cap_existence_from_compactness p (cap_nonempty p) (cap_strict_binding p) (cap_compactness_target p)

end

end SSZ.M1

#print axioms SSZ.M1.cap_compactness_target
#print axioms SSZ.M1.capped_gravity_existence_target
