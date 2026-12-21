import korrektur.M1BoundedT08
import korrektur.M1FlatClosure
import korrektur.M1SchwacheKompaktheit

/-!
# M1BoundedMinimizer — Minimiererexistenz aus konvergenter `BoundedField`-Folge (T09)

Dieses Modul beweist den allgemeinen Abschlussbaustein für subkritische Minimierungsfolgen
unter `BoundedField d M`:
1. `bounded_weighted_integral_tendsto`: dominierte Konvergenz für gewichtete Integrale
   `∫ w_n g_n → ∫ w g` bei `0 ≤ w_n ≤ M`, `w_n → w` f.ü. und `g_n → g` in `L¹`.
2. `bounded_potential_L1_tendsto`: `L¹`-Konvergenz `∫ |U(ρ_n) - U(ρ)| → 0` aus
   `∫ |ρ_n - ρ| → 0` mittels `M1FlatClosure.flat_potential_lipschitz`.
3. `bounded_quartic_global_min_of_limits`: aus starker `L²`-Konvergenz der Materie,
   f.ü.-Konvergenz des Feldes, schwacher `L²`-Konvergenz aller Gradienten und
   `BoundedField d M` folgen Grenzzulässigkeit (`QuarticAdmissible p f y`),
   Energieunterhalbstetigkeit `F_Q(f, y) ≤ e` und `GlobalMinimum (quarticFunctional p Q) ⟨(f, y), _⟩`.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace SSZ.M1

noncomputable section

/-! ## 1. Dominierte Konvergenz für gewichtete Integrale und Potential -/

theorem bounded_weighted_integral_tendsto {M : ℝ} (_hM : 0 ≤ M)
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
  have hwn_gLim_int : ∀ n, Integrable (fun x => w n x * gLim x) volume := fun n =>
    (hgLim_int.const_mul M).mono' ((hw_meas n).mul hgLim_int.1)
      ((hw_bd n).mono fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg hx.1 (hgLim_nn x))]
        exact mul_le_mul_of_nonneg_right hx.2 (hgLim_nn x))
  -- Teil 1: `∫ w_n (g_n - gLim) → 0`
  have hpart1 : Tendsto (fun n => (∫ x, w n x * g n x) - (∫ x, w n x * gLim x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hg_L1.const_mul M)
    rw [← integral_sub (hwg_int n) (hwn_gLim_int n)]
    calc ‖∫ x, w n x * g n x - w n x * gLim x‖
        ≤ ∫ x, ‖w n x * g n x - w n x * gLim x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, M * |g n x - gLim x| := by
          refine integral_mono_ae ((hwg_int n).sub (hwn_gLim_int n)).norm
            (((hg_int n).sub hgLim_int).norm.const_mul M) ?_
          filter_upwards [hw_bd n] with x hx
          rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1]
          exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
      _ = M * ∫ x, |g n x - gLim x| := integral_const_mul _ _
  -- Teil 2: `∫ w_n gLim → ∫ wLim gLim` durch dominierte Konvergenz
  have hpart2 : Tendsto (fun n => ∫ x, w n x * gLim x) atTop (𝓝 (∫ x, wLim x * gLim x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => M * gLim x)
      (fun n => (hw_meas n).mul hgLim_int.1) (hgLim_int.const_mul M) ?_ ?_
    · intro n
      filter_upwards [hw_bd n] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg hx.1 (hgLim_nn x))]
      exact mul_le_mul_of_nonneg_right hx.2 (hgLim_nn x)
    · filter_upwards [hw_ae] with x ht
      exact ht.mul_const (gLim x)
  have hsum := hpart1.add hpart2
  rw [zero_add] at hsum
  exact hsum.congr fun n => sub_add_cancel _ _

theorem bounded_potential_L1_tendsto (p : Parameters)
    {ρ : ℕ → Space → ℝ} {ρLim : Space → ℝ}
    (hρ_nn : ∀ n x, 0 ≤ ρ n x)
    (hρLim_nn : ∀ x, 0 ≤ ρLim x)
    (hρ_int : ∀ n, Integrable (ρ n) volume)
    (hρLim_int : Integrable ρLim volume)
    (hρ_L1 : Tendsto (fun n => ∫ x, |ρ n x - ρLim x|) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |potential p (ρ n x) - potential p (ρLim x)|) atTop (𝓝 0) := by
  have hpot_nn : ∀ u, 0 ≤ u → 0 ≤ potential p u := fun u hu =>
    (concrete_potential_lower p u hu).trans' (mul_nonneg (sq_nonneg _) hu)
  have hpot_int : ∀ n, Integrable (fun x => potential p (ρ n x)) volume := fun n =>
    ((hρ_int n).const_mul (p.m ^ 2)).mono'
      (by
        have hcont : Continuous (fun u : ℝ => potential p (max 0 u)) := by
          unfold potential SSZPaper.saturatingPotential
          refine (continuous_const.mul (continuous_const.max continuous_id)).add ?_
          refine continuous_const.mul (Continuous.log
            (continuous_const.add (continuous_const.mul (continuous_const.max continuous_id)))
            fun u => by linarith [mul_nonneg p.bPos.le (le_max_left (0 : ℝ) u)])
        have heq : (fun x => potential p (ρ n x)) = fun x => potential p (max 0 (ρ n x)) :=
          funext fun x => by rw [max_eq_right (hρ_nn n x)]
        rw [heq]; exact hcont.comp_aestronglyMeasurable (hρ_int n).1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hpot_nn _ (hρ_nn n x))]
        exact concrete_potential_upper p _ (hρ_nn n x))
  have hpotLim_int : Integrable (fun x => potential p (ρLim x)) volume :=
    (hρLim_int.const_mul (p.m ^ 2)).mono'
      (by
        have hcont : Continuous (fun u : ℝ => potential p (max 0 u)) := by
          unfold potential SSZPaper.saturatingPotential
          refine (continuous_const.mul (continuous_const.max continuous_id)).add ?_
          refine continuous_const.mul (Continuous.log
            (continuous_const.add (continuous_const.mul (continuous_const.max continuous_id)))
            fun u => by linarith [mul_nonneg p.bPos.le (le_max_left (0 : ℝ) u)])
        have heq : (fun x => potential p (ρLim x)) = fun x => potential p (max 0 (ρLim x)) :=
          funext fun x => by rw [max_eq_right (hρLim_nn x)]
        rw [heq]; exact hcont.comp_aestronglyMeasurable hρLim_int.1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hpot_nn _ (hρLim_nn x))]
        exact concrete_potential_upper p _ (hρLim_nn x))
  refine squeeze_zero (fun n => integral_nonneg fun x => abs_nonneg _)
    (fun n => ?_) (by simpa using hρ_L1.const_mul (p.m ^ 2))
  rw [← integral_const_mul]
  refine integral_mono ((hpot_int n).sub hpotLim_int).norm
    (((hρ_int n).sub hρLim_int).norm.const_mul (p.m ^ 2)) fun x => ?_
  have hlip := flat_potential_lipschitz p (hρ_nn n x) (hρLim_nn x)
  rwa [abs_of_pos (by linarith [p.lamLt] : 0 < p.m ^ 2 - p.lam), sub_add_cancel] at hlip

/-! ## 2. Schwache Unterhalbstetigkeit der `L²`-Gradientenenergie -/

theorem grad_energy_lsc_of_weak_L2 {g : ℕ → Fin 3 → Space → ℝ} {gLim : Fin 3 → Space → ℝ}
    (hg : ∀ n i, MemLp (g n i) 2 volume)
    (hgLim : ∀ i, MemLp (gLim i) 2 volume)
    {C : ℝ}
    (hC : ∀ n, ∫ x, ∑ i : Fin 3, g n i x ^ 2 ≤ C)
    (hweak : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪(hg n i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪(hgLim i).toLp _, v⟫_ℝ)) :
    ∫ x, ∑ i : Fin 3, gLim i x ^ 2 ≤ C := by
  have hnorm_sq_eq : ∀ (f : Space → ℝ) (hf : MemLp f 2 volume),
      ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 := fun f hf => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]; simp only [RCLike.inner_apply, conj_trivial, sq]
  have hinner_tend : Tendsto
      (fun n => ∑ i : Fin 3, (2 * ⟪(hg n i).toLp _, (hgLim i).toLp _⟫_ℝ - ‖(hgLim i).toLp _‖ ^ 2))
      atTop (𝓝 (∑ i : Fin 3, ‖(hgLim i).toLp _‖ ^ 2)) := by
    have hterm : ∀ i : Fin 3, Tendsto
        (fun n => 2 * ⟪(hg n i).toLp _, (hgLim i).toLp _⟫_ℝ - ‖(hgLim i).toLp _‖ ^ 2)
        atTop (𝓝 (‖(hgLim i).toLp _‖ ^ 2)) := fun i => by
      have h1 := ((hweak i ((hgLim i).toLp _)).const_mul 2).sub_const (‖(hgLim i).toLp _‖ ^ 2)
      rw [real_inner_self_eq_norm_sq] at h1
      simpa only [two_mul, add_sub_cancel_right] using h1
    exact tendsto_finsetSum _ fun i _ => hterm i
  have hle_n : ∀ n,
      ∑ i : Fin 3, (2 * ⟪(hg n i).toLp _, (hgLim i).toLp _⟫_ℝ - ‖(hgLim i).toLp _‖ ^ 2) ≤ C := by
    intro n
    have hstep : ∀ i : Fin 3,
        2 * ⟪(hg n i).toLp _, (hgLim i).toLp _⟫_ℝ - ‖(hgLim i).toLp _‖ ^ 2 ≤
        ‖(hg n i).toLp _‖ ^ 2 := fun i => by
      have hsq : 0 ≤ ‖(hg n i).toLp _ - (hgLim i).toLp _‖ ^ 2 := sq_nonneg _
      rw [norm_sub_sq_real] at hsq
      linarith
    have hsum_le : ∑ i : Fin 3, (2 * ⟪(hg n i).toLp _, (hgLim i).toLp _⟫_ℝ - ‖(hgLim i).toLp _‖ ^ 2) ≤
        ∑ i : Fin 3, ‖(hg n i).toLp _‖ ^ 2 := Finset.sum_le_sum fun i _ => hstep i
    have hsum_eq : ∑ i : Fin 3, ‖(hg n i).toLp _‖ ^ 2 = ∫ x, ∑ i : Fin 3, g n i x ^ 2 := by
      simp_rw [hnorm_sq_eq _ (hg n _)]
      exact (integral_finsetSum _ fun i _ => (hg n i).integrable_sq).symm
    exact (hsum_le.trans_eq hsum_eq).trans (hC n)
  have hlim_le := le_of_tendsto hinner_tend (Eventually.of_forall hle_n)
  have hlim_eq : ∑ i : Fin 3, ‖(hgLim i).toLp _‖ ^ 2 = ∫ x, ∑ i : Fin 3, gLim i x ^ 2 := by
    simp_rw [hnorm_sq_eq _ (hgLim _)]
    exact (integral_finsetSum _ fun i _ => (hgLim i).integrable_sq).symm
  linarith

/-! ## 3. Globaler Minimierer aus konvergenter `BoundedField`-Minimierungsfolge -/

theorem bounded_quartic_global_min_of_limits (p : Parameters) {Q e d M G_bd : ℝ}
    (hd : 0 < d) (hdM : d ≤ M)
    (he_wit : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (un : ℕ → QuarticDomain p)
    (hmin : MinimizingSequence (quarticFunctional p Q) e un)
    (hbd : ∀ n, BoundedField d M (un n).1.2)
    (fLim : MatterProfile) (yLim : SegmentProfile)
    (hnorm_pos : 0 < normSq fLim)
    (hre_L2 : Tendsto (fun n => ∫ x, ((un n).1.1.re.f x - fLim.re.f x) ^ 2) atTop (𝓝 0))
    (him_L2 : Tendsto (fun n => ∫ x, ((un n).1.1.im.f x - fLim.im.f x) ^ 2) atTop (𝓝 0))
    (hy_ae : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun n => (un n).1.2.y x) atTop (𝓝 (yLim.y x)))
    (hG_bd : ∀ n i, ‖((un n).1.2.gradL2 i).toLp _‖ ≤ G_bd)
    (hweak_re : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪((un n).1.1.re.gradL2 i).toLp _, v⟫_ℝ) atTop
        (𝓝 ⟪(fLim.re.gradL2 i).toLp _, v⟫_ℝ))
    (hweak_im : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪((un n).1.1.im.gradL2 i).toLp _, v⟫_ℝ) atTop
        (𝓝 ⟪(fLim.im.gradL2 i).toLp _, v⟫_ℝ))
    (hweak_y : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪((un n).1.2.gradL2 i).toLp _, v⟫_ℝ) atTop
        (𝓝 ⟪(yLim.gradL2 i).toLp _, v⟫_ℝ)) :
    ∃ u : QuarticDomain p, SSZPaper.GlobalMinimum (quarticFunctional p Q) u := by
  have hyLim_bd : BoundedField d M yLim :=
    boundedField_of_ae_tendsto hd hdM (fun n => (un n).1.2) yLim hbd hy_ae
  -- L¹-Konvergenz der Dichte `ρ_n → ρ` und des Potentials `U(ρ_n) → U(ρ)`
  have hρ_L1 : Tendsto (fun n => ∫ x, |density (un n).1.1 x - density fLim x|) atTop (𝓝 0) :=
    flat_density_L1_tendsto_of_L2 (fun n => (un n).1.1) fLim hre_L2 him_L2
  have hdens_int_lim : Integrable (density fLim) volume :=
    fLim.re.fL2.integrable_sq.add fLim.im.fL2.integrable_sq
  have hpot_nn : ∀ u, 0 ≤ u → 0 ≤ potential p u := fun u hu =>
    (concrete_potential_lower p u hu).trans' (mul_nonneg (sq_nonneg _) hu)
  have hpot_int_lim : Integrable (fun x => potential p (density fLim x)) volume :=
    (hdens_int_lim.const_mul (p.m ^ 2)).mono'
      (by
        have hcont : Continuous (fun u : ℝ => potential p (max 0 u)) := by
          unfold potential SSZPaper.saturatingPotential
          refine (continuous_const.mul (continuous_const.max continuous_id)).add ?_
          refine continuous_const.mul (Continuous.log
            (continuous_const.add (continuous_const.mul (continuous_const.max continuous_id)))
            fun u => by linarith [mul_nonneg p.bPos.le (le_max_left (0 : ℝ) u)])
        have heq : (fun x => potential p (density fLim x)) =
            fun x => potential p (max 0 (density fLim x)) :=
          funext fun x => by rw [max_eq_right (density_nonnegative fLim x)]
        rw [heq]; exact hcont.comp_aestronglyMeasurable hdens_int_lim.1)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (hpot_nn _ (density_nonnegative fLim x))]
        exact concrete_potential_upper p _ (density_nonnegative fLim x))
  have hpot_L1 : Tendsto (fun n => ∫ x, |potential p (density (un n).1.1 x) -
      potential p (density fLim x)|) atTop (𝓝 0) :=
    bounded_potential_L1_tendsto p (fun n x => density_nonnegative _ x)
      (fun x => density_nonnegative _ x) (fun n => (un n).2.1.1.2.1) hdens_int_lim hρ_L1
  -- Konvergenz von `weightedNorm` und `weightedV`
  have hJ_tend : Tendsto (fun n => weightedNorm (un n).1.1 (un n).1.2) atTop
      (𝓝 (weightedNorm fLim yLim)) := by
    refine bounded_weighted_integral_tendsto (M := d ^ (-8 : ℤ)) (by positivity)
      (fun n => (Real.measurable_exp.comp_aemeasurable
        ((un n).1.2.yL6.aestronglyMeasurable.aemeasurable.const_mul (-4))).aestronglyMeasurable)
      (fun n => (boundedField_weight_bounds (hbd n)).mono fun x hx =>
        ⟨Real.exp_nonneg _, hx.2.1⟩)
      ((boundedField_weight_bounds hyLim_bd).mono fun x hx => ⟨Real.exp_nonneg _, hx.2.1⟩)
      (hy_ae.mono fun x ht => (Real.continuous_exp.tendsto _).comp (ht.const_mul (-4)))
      (fun n => (un n).2.1.1.2.1) hdens_int_lim
      (fun n x => density_nonnegative _ x) (fun x => density_nonnegative _ x) hρ_L1
  have hV_tend : Tendsto (fun n => weightedV p (un n).1.1 (un n).1.2) atTop
      (𝓝 (weightedV p fLim yLim)) := by
    refine bounded_weighted_integral_tendsto (M := d ^ (-4 : ℤ)) (by positivity)
      (fun n => (Real.measurable_exp.comp_aemeasurable
        ((un n).1.2.yL6.aestronglyMeasurable.aemeasurable.const_mul (-2))).aestronglyMeasurable)
      (fun n => (boundedField_weight_bounds (hbd n)).mono fun x hx =>
        ⟨Real.exp_nonneg _, hx.2.2.2.1⟩)
      ((boundedField_weight_bounds hyLim_bd).mono fun x hx => ⟨Real.exp_nonneg _, hx.2.2.2.1⟩)
      (hy_ae.mono fun x ht => (Real.continuous_exp.tendsto _).comp (ht.const_mul (-2)))
      (fun n => (un n).2.1.1.2.2.2) hpot_int_lim
      (fun n x => hpot_nn _ (density_nonnegative _ x))
      (fun x => hpot_nn _ (density_nonnegative _ x)) hpot_L1
  have hJ_int_lim : Integrable (fun x => Real.exp (-4 * yLim.y x) * density fLim x) volume :=
    (hdens_int_lim.const_mul (d ^ (-8 : ℤ))).mono'
      (((Real.measurable_exp.comp_aemeasurable
        (yLim.yL6.aestronglyMeasurable.aemeasurable.const_mul (-4))).aestronglyMeasurable).mul
        hdens_int_lim.1)
      ((boundedField_weight_bounds hyLim_bd).mono fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (density_nonnegative _ x))]
        exact mul_le_mul_of_nonneg_right hx.2.1 (density_nonnegative _ x))
  have hV_int_lim : Integrable (fun x => Real.exp (-2 * yLim.y x) *
      potential p (density fLim x)) volume :=
    (hpot_int_lim.const_mul (d ^ (-4 : ℤ))).mono'
      (((Real.measurable_exp.comp_aemeasurable
        (yLim.yL6.aestronglyMeasurable.aemeasurable.const_mul (-2))).aestronglyMeasurable).mul
        hpot_int_lim.1)
      ((boundedField_weight_bounds hyLim_bd).mono fun x hx => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
          (hpot_nn _ (density_nonnegative _ x)))]
        exact mul_le_mul_of_nonneg_right hx.2.2.2.1 (hpot_nn _ (density_nonnegative _ x)))
  have hJ_pos_lim : 0 < weightedNorm fLim yLim := by
    have hM_pos : 0 < M := lt_of_lt_of_le hd hdM
    have hle : M ^ (-8 : ℤ) * normSq fLim ≤ weightedNorm fLim yLim := by
      unfold normSq weightedNorm
      rw [← integral_const_mul]
      refine integral_mono_ae (hdens_int_lim.const_mul _) hJ_int_lim ?_
      filter_upwards [boundedField_weight_bounds hyLim_bd] with x hx
      exact mul_le_mul_of_nonneg_right hx.1 (density_nonnegative _ x)
    exact lt_of_lt_of_le (by positivity) hle
  -- Integrierbarkeit der Gradienten- und quartischen Terme des Limes
  have hmg_int_lim : Integrable (matterGradientSq fLim) volume :=
    integrable_finsetSum _ fun i _ =>
      (fLim.re.gradL2 i).integrable_sq.add (fLim.im.gradL2 i).integrable_sq
  have hfg_int_lim : Integrable (fieldGradientSq yLim) volume :=
    integrable_finsetSum _ fun i _ => (yLim.gradL2 i).integrable_sq
  -- Für jedes `δ > 0` gilt ab großem `N`: `F_Q(fLim, yLim) ≤ e + δ`
  have hF_le : quarticEnergy p Q fLim yLim ≤ e →
      Integrable (fun x => Real.exp (2 * yLim.y x) * (fieldGradientSq yLim x) ^ 2) volume →
      ∀ (hadm : QuarticAdmissible p fLim yLim),
      ∃ u : QuarticDomain p, SSZPaper.GlobalMinimum (quarticFunctional p Q) u :=
    fun hle _ hadm =>
      let u : QuarticDomain p := ⟨⟨fLim, yLim⟩, hadm⟩
      ⟨u, fun v => hle.trans (he_wit.1 v)⟩
  -- Gemeinsame Schranke für `W₄(y_n)` und Konvergenz über Unterfolgen-/ε-Argument
  have hW4_bd_all : ∀ n, W4 p (un n).1.2 ≤ quarticFunctional p Q (un n) := fun n => by
    change W4 p (un n).1.2 ≤ quarticEnergy p Q (un n).1.1 (un n).1.2
    unfold quarticEnergy gravityEnergy
    have hQ : 0 ≤ Q ^ 2 / (4 * weightedNorm (un n).1.1 (un n).1.2) :=
      div_nonneg (sq_nonneg Q) (by linarith [(un n).2.1.2.1])
    have hT : 0 ≤ matterT (un n).1.1 := integral_nonneg fun x =>
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hV : 0 ≤ weightedV p (un n).1.1 (un n).1.2 := integral_nonneg fun x =>
      mul_nonneg (Real.exp_nonneg _) (hpot_nn _ (density_nonnegative _ x))
    have hW2 : 0 ≤ W2 p (un n).1.2 := by
      unfold W2; exact div_nonneg (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by have := p.GPos; positivity)
    linarith
  have hW4_int_lim : Integrable (fun x => Real.exp (2 * yLim.y x) * (fieldGradientSq yLim x) ^ 2) volume := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmin.2) 1 one_pos
    have htail_bd : ∀ k, W4 p (un (k + N)).1.2 ≤ e + 1 := fun k => by
      have h1 := hN (k + N) (Nat.le_add_left N k)
      rw [Real.dist_eq] at h1
      linarith [hW4_bd_all (k + N), (abs_lt.mp h1).2]
    exact (weighted_W4_lsc_of_bounded p hd hdM
      (fun k => (un (k + N)).1.2) yLim (fun k => hbd (k + N))
      (hy_ae.mono fun x ht => ht.comp (tendsto_add_atTop_nat N))
      (fun k i => hG_bd (k + N) i)
      (fun i v => (hweak_y i v).comp (tendsto_add_atTop_nat N))
      (fun k => (un (k + N)).2.2) htail_bd).1
  have hadm : QuarticAdmissible p fLim yLim :=
    ⟨⟨⟨hnorm_pos, hdens_int_lim, hmg_int_lim, hpot_int_lim⟩,
      hJ_pos_lim, hJ_int_lim, hV_int_lim, hfg_int_lim⟩, hW4_int_lim⟩
  -- Bolzano–Weierstrass auf `(T_n, W2_n, W4_n)` für saubere gliedweise Unterhalbstetigkeit
  have hle_e : quarticEnergy p Q fLim yLim ≤ e := by
    have hT_nn : ∀ n, 0 ≤ matterT (un n).1.1 := fun n => integral_nonneg fun x =>
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hW2_nn : ∀ n, 0 ≤ W2 p (un n).1.2 := fun n => by
      unfold W2; exact div_nonneg (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by have := p.GPos; positivity)
    have hW4_nn : ∀ n, 0 ≤ W4 p (un n).1.2 := fun n => boundedField_W4_nonneg p (un n).1.2
    have hQ_nn : ∀ n, 0 ≤ Q ^ 2 / (4 * weightedNorm (un n).1.1 (un n).1.2) := fun n =>
      div_nonneg (sq_nonneg Q) (by linarith [(un n).2.1.2.1])
    have hV_nn : ∀ n, 0 ≤ weightedV p (un n).1.1 (un n).1.2 := fun n => integral_nonneg fun x =>
      mul_nonneg (Real.exp_nonneg _) (hpot_nn _ (density_nonnegative _ x))
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hmin.2) 1 one_pos
    have hbd_tail : ∀ k, quarticFunctional p Q (un (k + N0)) ≤ e + 1 := fun k => by
      have h1 := hN0 (k + N0) (Nat.le_add_left N0 k)
      rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
    have hT_mem : ∀ k, matterT (un (k + N0)).1.1 ∈ Set.Icc (0 : ℝ) (e + 1) := fun k =>
      ⟨hT_nn _, by
        have h := hbd_tail k; change quarticEnergy p Q _ _ ≤ _ at h
        unfold quarticEnergy gravityEnergy at h
        linarith [hQ_nn (k + N0), hV_nn (k + N0), hW2_nn (k + N0), hW4_nn (k + N0)]⟩
    have hW2_mem : ∀ k, W2 p (un (k + N0)).1.2 ∈ Set.Icc (0 : ℝ) (e + 1) := fun k =>
      ⟨hW2_nn _, by
        have h := hbd_tail k; change quarticEnergy p Q _ _ ≤ _ at h
        unfold quarticEnergy gravityEnergy at h
        linarith [hQ_nn (k + N0), hT_nn (k + N0), hV_nn (k + N0), hW4_nn (k + N0)]⟩
    have hW4_mem : ∀ k, W4 p (un (k + N0)).1.2 ∈ Set.Icc (0 : ℝ) (e + 1) := fun k =>
      ⟨hW4_nn _, by linarith [hW4_bd_all (k + N0), hbd_tail k]⟩
    -- 3-fach verschachtelte konvergente Teilfolge via `isCompact_Icc`
    obtain ⟨T0, _, φ1, hφ1, hT_lim⟩ := isCompact_Icc.tendsto_subseq hT_mem
    obtain ⟨W2_0, _, φ2, hφ2, hW2_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun k => hW2_mem (φ1 k))
    obtain ⟨W4_0, _, φ3, hφ3, hW4_lim⟩ :=
      isCompact_Icc.tendsto_subseq (fun k => hW4_mem (φ1 (φ2 k)))
    let idx : ℕ → ℕ := fun k => φ1 (φ2 (φ3 k)) + N0
    have hidx : Tendsto idx atTop atTop :=
      (tendsto_add_atTop_nat N0).comp (hφ1.tendsto_atTop.comp (hφ2.tendsto_atTop.comp hφ3.tendsto_atTop))
    have hT_sub : Tendsto (fun k => matterT (un (idx k)).1.1) atTop (𝓝 T0) :=
      hT_lim.comp (hφ2.tendsto_atTop.comp hφ3.tendsto_atTop)
    have hW2_sub : Tendsto (fun k => W2 p (un (idx k)).1.2) atTop (𝓝 W2_0) :=
      hW2_lim.comp hφ3.tendsto_atTop
    have hW4_sub : Tendsto (fun k => W4 p (un (idx k)).1.2) atTop (𝓝 W4_0) := hW4_lim
    -- `T` aufspalten in `T_re` + `T_im`
    have hTre_mem : ∀ k, ∫ x, ∑ i : Fin 3, (un (idx k)).1.1.re.grad i x ^ 2 ∈ Set.Icc (0 : ℝ) (e + 1) :=
      fun k => ⟨integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _, by
        have hle : ∫ x, ∑ i : Fin 3, (un (idx k)).1.1.re.grad i x ^ 2 ≤ matterT (un (idx k)).1.1 := by
          unfold matterT matterGradientSq
          refine integral_mono (integrable_finsetSum _ fun i _ => ((un (idx k)).1.1.re.gradL2 i).integrable_sq)
            (un (idx k)).2.1.1.2.2.1 fun x => Finset.sum_le_sum fun i _ => by
              linarith [sq_nonneg ((un (idx k)).1.1.im.grad i x)]
        linarith [(hT_mem (φ1 (φ2 (φ3 k)))).2]⟩
    obtain ⟨Tre_0, _, φ4, hφ4, hTre_lim⟩ := isCompact_Icc.tendsto_subseq hTre_mem
    let idx' : ℕ → ℕ := fun k => idx (φ4 k)
    have hidx' : Tendsto idx' atTop atTop := hidx.comp hφ4.tendsto_atTop
    have hT_sub' : Tendsto (fun k => matterT (un (idx' k)).1.1) atTop (𝓝 T0) :=
      hT_sub.comp hφ4.tendsto_atTop
    have hW2_sub' : Tendsto (fun k => W2 p (un (idx' k)).1.2) atTop (𝓝 W2_0) :=
      hW2_sub.comp hφ4.tendsto_atTop
    have hW4_sub' : Tendsto (fun k => W4 p (un (idx' k)).1.2) atTop (𝓝 W4_0) :=
      hW4_sub.comp hφ4.tendsto_atTop
    have hTim_lim : Tendsto (fun k => ∫ x, ∑ i : Fin 3, (un (idx' k)).1.1.im.grad i x ^ 2)
        atTop (𝓝 (T0 - Tre_0)) := by
      refine (hT_sub'.sub hTre_lim).congr fun k => ?_
      have hsplit : matterT (un (idx' k)).1.1 =
          (∫ x, ∑ i : Fin 3, (un (idx' k)).1.1.re.grad i x ^ 2) +
          (∫ x, ∑ i : Fin 3, (un (idx' k)).1.1.im.grad i x ^ 2) := by
        unfold matterT matterGradientSq
        rw [← integral_add
          (integrable_finsetSum _ fun i _ => ((un (idx' k)).1.1.re.gradL2 i).integrable_sq)
          (integrable_finsetSum _ fun i _ => ((un (idx' k)).1.1.im.gradL2 i).integrable_sq)]
        exact integral_congr_ae (Eventually.of_forall fun x => Finset.sum_add_distrib)
      dsimp only [Function.comp_apply, idx']
      linarith
    have hTre_le : ∫ x, ∑ i : Fin 3, fLim.re.grad i x ^ 2 ≤ Tre_0 :=
      le_of_forall_pos_le_add fun ε hε => by
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hTre_lim) ε hε
        exact grad_energy_lsc_of_weak_L2
          (g := fun k i => (un (idx' (k + K))).1.1.re.grad i)
          (fun k i => (un (idx' (k + K))).1.1.re.gradL2 i) fLim.re.gradL2
          (fun k => by
            have h := hK (k + K) (Nat.le_add_left K k)
            rw [Real.dist_eq] at h; dsimp only [Function.comp_apply, idx'] at h ⊢
            linarith [(abs_lt.mp h).2])
          (fun i v => (hweak_re i v).comp (hidx'.comp (tendsto_add_atTop_nat K)))
    have hTim_le : ∫ x, ∑ i : Fin 3, fLim.im.grad i x ^ 2 ≤ T0 - Tre_0 :=
      le_of_forall_pos_le_add fun ε hε => by
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hTim_lim) ε hε
        exact grad_energy_lsc_of_weak_L2
          (g := fun k i => (un (idx' (k + K))).1.1.im.grad i)
          (fun k i => (un (idx' (k + K))).1.1.im.gradL2 i) fLim.im.gradL2
          (fun k => by
            have h := hK (k + K) (Nat.le_add_left K k)
            rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2])
          (fun i v => (hweak_im i v).comp (hidx'.comp (tendsto_add_atTop_nat K)))
    have hT_le : matterT fLim ≤ T0 := by
      have hsplit : matterT fLim =
          (∫ x, ∑ i : Fin 3, fLim.re.grad i x ^ 2) +
          (∫ x, ∑ i : Fin 3, fLim.im.grad i x ^ 2) := by
        unfold matterT matterGradientSq
        rw [← integral_add
          (integrable_finsetSum _ fun i _ => (fLim.re.gradL2 i).integrable_sq)
          (integrable_finsetSum _ fun i _ => (fLim.im.gradL2 i).integrable_sq)]
        exact integral_congr_ae (Eventually.of_forall fun x => Finset.sum_add_distrib)
      linarith
    have hW2_le : W2 p yLim ≤ W2_0 :=
      le_of_forall_pos_le_add fun ε hε => by
        have hG := p.GPos; have hpi := Real.pi_pos
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hW2_sub') ε hε
        have hgrad := grad_energy_lsc_of_weak_L2
          (g := fun k i => (un (idx' (k + K))).1.2.grad i)
          (fun k i => (un (idx' (k + K))).1.2.gradL2 i) yLim.gradL2
          (C := (8 * Real.pi * p.G) * (W2_0 + ε))
          (fun k => by
            have h := hK (k + K) (Nat.le_add_left K k)
            rw [Real.dist_eq] at h
            have h1 : W2 p (un (idx' (k + K))).1.2 ≤ W2_0 + ε := by linarith [(abs_lt.mp h).2]
            unfold W2 fieldGradientSq at h1
            have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * Real.pi * p.G)
            have hl : 8 * Real.pi * p.G * ((∫ x, ∑ i : Fin 3, (un (idx' (k + K))).1.2.grad i x ^ 2) /
                (8 * Real.pi * p.G)) = ∫ x, ∑ i : Fin 3, (un (idx' (k + K))).1.2.grad i x ^ 2 := by
              field_simp [hG.ne', hpi.ne']
            linarith)
          (fun i v => (hweak_y i v).comp (hidx'.comp (tendsto_add_atTop_nat K)))
        unfold W2 fieldGradientSq
        calc (∫ x, ∑ i : Fin 3, yLim.grad i x ^ 2) / (8 * Real.pi * p.G)
            ≤ (8 * Real.pi * p.G * (W2_0 + ε)) / (8 * Real.pi * p.G) :=
              div_le_div_of_nonneg_right hgrad (by positivity)
          _ = W2_0 + ε := by field_simp [hG.ne', hpi.ne']
    have hW4_le : W4 p yLim ≤ W4_0 :=
      le_of_forall_pos_le_add fun ε hε => by
        obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hW4_sub') ε hε
        exact (weighted_W4_lsc_of_bounded p hd hdM
          (fun k => (un (idx' (k + K))).1.2) yLim (fun k => hbd (idx' (k + K)))
          (hy_ae.mono fun x ht => ht.comp (hidx'.comp (tendsto_add_atTop_nat K)))
          (fun k i => hG_bd (idx' (k + K)) i)
          (fun i v => (hweak_y i v).comp (hidx'.comp (tendsto_add_atTop_nat K)))
          (fun k => (un (idx' (k + K))).2.2)
          (fun k => by
            have h := hK (k + K) (Nat.le_add_left K k)
            rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2])).2
    have hQ_sub : Tendsto (fun k => Q ^ 2 / (4 * weightedNorm (un (idx' k)).1.1 (un (idx' k)).1.2))
        atTop (𝓝 (Q ^ 2 / (4 * weightedNorm fLim yLim))) :=
      (tendsto_const_nhds.div (hJ_tend.const_mul 4) (by positivity)).comp hidx'
    have hV_sub : Tendsto (fun k => weightedV p (un (idx' k)).1.1 (un (idx' k)).1.2)
        atTop (𝓝 (weightedV p fLim yLim)) := hV_tend.comp hidx'
    have hsum_eq : Q ^ 2 / (4 * weightedNorm fLim yLim) + T0 + weightedV p fLim yLim + W2_0 + W4_0 = e := by
      have h1 := (((hQ_sub.add hT_sub').add hV_sub).add hW2_sub').add hW4_sub'
      have h2 : Tendsto (fun k => quarticFunctional p Q (un (idx' k))) atTop (𝓝 e) :=
        hmin.2.comp hidx'
      have h1' : Tendsto (fun k => quarticFunctional p Q (un (idx' k))) atTop
          (𝓝 (Q ^ 2 / (4 * weightedNorm fLim yLim) + T0 + weightedV p fLim yLim + W2_0 + W4_0)) :=
        h1.congr fun k => by change _ = quarticEnergy p Q _ _; rfl
      exact tendsto_nhds_unique h1' h2
    unfold quarticEnergy gravityEnergy
    linarith
  exact hF_le hle_e hW4_int_lim hadm

end

end SSZ.M1

#print axioms SSZ.M1.bounded_weighted_integral_tendsto
#print axioms SSZ.M1.bounded_potential_L1_tendsto
#print axioms SSZ.M1.grad_energy_lsc_of_weak_L2
#print axioms SSZ.M1.bounded_quartic_global_min_of_limits
