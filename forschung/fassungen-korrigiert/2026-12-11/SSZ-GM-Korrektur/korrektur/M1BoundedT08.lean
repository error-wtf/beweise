import korrektur.M1PlateauAsymptotic
import korrektur.M1QuarticLSC
import korrektur.M1H1Compactness
import korrektur.M1CubicFieldCompactness

/-!
# M1BoundedT08 — Gewichtete quartische Unterhalbstetigkeit unter `BoundedField d M` (T09)

Dieses Modul verallgemeinert die `L²`/`L⁴`-Abschlussbausteine von `SafeField` (`1/4 ≤ exp y ≤ 4`)
auf beliebige gleichmäßige Feldschranken `BoundedField d M y` (`0 < d ≤ exp(y/2) ≤ M` f.ü.):

1. `boundedField_of_ae_tendsto`: `BoundedField d M` bleibt unter f.ü.-Konvergenz erhalten.
2. `boundedField_gradL4_integral_le`: aus `W₄(y) ≤ C` folgt `∫ |∇y|⁴ ≤ (8πG / (ℓ² d⁴)) · C`.
3. `weighted_grad_weak_L2`: aus `BoundedField d M (y_n)`, `y_n → y` f.ü., gleichmäßiger
   `L²`-Gradientenschranke und schwacher `L²`-Konvergenz `∇y_n ⇀ ∇y` folgt schwache
   `L²`-Konvergenz `e^{y_n/2} ∇y_n ⇀ e^{y/2} ∇y`.
4. `weighted_W4_lsc_of_bounded`: daraus folgt über `M1QuarticLSC.quartic_lsc_of_weak_L2`
   unmittelbar sowohl `Integrable (e^{2y} |∇y|⁴)` als auch `W₄(y) ≤ C` für jedes `C` mit
   `∀ n, W₄(y_n) ≤ C`.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace SSZ.M1

noncomputable section

/-! ## 1. Erhalt von `BoundedField d M` und `L⁴`-Gradientenschranke -/

theorem boundedField_W4_nonneg (p : Parameters) (y : SegmentProfile) :
    0 ≤ W4 p y := by
  unfold W4
  have := p.ellPos; have := p.GPos
  exact mul_nonneg (by positivity) (integral_nonneg fun x =>
    mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))

theorem boundedField_of_ae_tendsto {d M : ℝ} (hd : 0 < d) (hdM : d ≤ M)
    (yn : ℕ → SegmentProfile) (y : SegmentProfile)
    (hyn_bd : ∀ n, BoundedField d M (yn n))
    (hy_ae : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun n => (yn n).y x) atTop (𝓝 (y.y x))) :
    BoundedField d M y := by
  refine ⟨hd, hdM, ?_⟩
  have hall : ∀ᵐ x ∂(volume : Measure Space), ∀ n,
      d ≤ Real.exp ((yn n).y x / 2) ∧ Real.exp ((yn n).y x / 2) ≤ M :=
    ae_all_iff.mpr fun n => (hyn_bd n).2.2
  filter_upwards [hall, hy_ae] with x hx ht
  have hexp : Tendsto (fun n => Real.exp ((yn n).y x / 2)) atTop (𝓝 (Real.exp (y.y x / 2))) :=
    (Real.continuous_exp.tendsto _).comp (ht.div_const 2)
  exact ⟨ge_of_tendsto hexp (Eventually.of_forall fun n => (hx n).1),
    le_of_tendsto hexp (Eventually.of_forall fun n => (hx n).2)⟩

theorem boundedField_gradL4_integrable (_p : Parameters) {d M : ℝ}
    {y : SegmentProfile} (hy : BoundedField d M y)
    (hW4_int : Integrable (fun x => Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2) volume) :
    Integrable (fun x => (fieldGradientSq y x) ^ 2) volume := by
  have hd_pos : 0 < d := hy.1
  have hdom := hW4_int.const_mul (d ^ (-4 : ℤ))
  have hmeas : AEStronglyMeasurable (fun x => (fieldGradientSq y x) ^ 2) volume :=
    (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
      (y.gradL2 i).aestronglyMeasurable.pow 2).pow 2
  refine hdom.mono' hmeas ?_
  filter_upwards [boundedField_weight_bounds hy] with x hx
  have he4_lo : d ^ 4 ≤ Real.exp (2 * y.y x) := hx.2.2.2.2.1
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 := mul_le_mul_of_nonneg_right he4_lo (sq_nonneg (fieldGradientSq y x))
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ d ^ (-4 : ℤ))
  have hl : d ^ (-4 : ℤ) * (d ^ 4 * (fieldGradientSq y x) ^ 2) = (fieldGradientSq y x) ^ 2 := by
    rw [show d ^ (-4 : ℤ) = (d ^ 4)⁻¹ by norm_cast]
    field_simp [hd_pos.ne']
  linarith

theorem boundedField_gradL4_integral_le (p : Parameters) {d M C : ℝ}
    {y : SegmentProfile} (hy : BoundedField d M y)
    (hW4_int : Integrable (fun x => Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2) volume)
    (hW4_le : W4 p y ≤ C) :
    ∫ x, (fieldGradientSq y x) ^ 2 ≤ (8 * Real.pi * p.G / (p.ell ^ 2 * d ^ 4)) * C := by
  have hd_pos : 0 < d := hy.1
  have hell := p.ellPos; have hG := p.GPos; have hpi := Real.pi_pos
  have hg4_int := boundedField_gradL4_integrable p hy hW4_int
  have hmono : ∫ x, (fieldGradientSq y x) ^ 2 ≤
      d ^ (-4 : ℤ) * ∫ x, Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae hg4_int (hW4_int.const_mul _) ?_
    filter_upwards [boundedField_weight_bounds hy] with x hx
    have he4_lo : d ^ 4 ≤ Real.exp (2 * y.y x) := hx.2.2.2.2.1
    have h1 := mul_le_mul_of_nonneg_right he4_lo (sq_nonneg (fieldGradientSq y x))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ d ^ (-4 : ℤ))
    have hl : d ^ (-4 : ℤ) * (d ^ 4 * (fieldGradientSq y x) ^ 2) = (fieldGradientSq y x) ^ 2 := by
      rw [show d ^ (-4 : ℤ) = (d ^ 4)⁻¹ by norm_cast]
      field_simp [hd_pos.ne']
    linarith
  have hI_le : ∫ x, Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2 ≤
      (8 * Real.pi * p.G / p.ell ^ 2) * C := by
    unfold W4 at hW4_le
    have hcoef : 0 < 8 * Real.pi * p.G / p.ell ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hW4_le hcoef.le
    have hl : (8 * Real.pi * p.G / p.ell ^ 2) *
        (p.ell ^ 2 / (8 * Real.pi * p.G) * ∫ x, Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2) =
        ∫ x, Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2 := by
      field_simp [hell.ne', hG.ne', hpi.ne']
    linarith
  calc ∫ x, (fieldGradientSq y x) ^ 2
      ≤ d ^ (-4 : ℤ) * ∫ x, Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2 := hmono
    _ ≤ d ^ (-4 : ℤ) * ((8 * Real.pi * p.G / p.ell ^ 2) * C) :=
        mul_le_mul_of_nonneg_left hI_le (by positivity)
    _ = (8 * Real.pi * p.G / (p.ell ^ 2 * d ^ 4)) * C := by
        rw [show d ^ (-4 : ℤ) = (d ^ 4)⁻¹ by norm_cast]
        field_simp [hell.ne', hG.ne', hpi.ne', hd_pos.ne']

/-! ## 2. Schwache `L²`-Konvergenz des gewichteten Gradienten `e^{y_n/2} ∇y_n` -/

theorem exp_half_mul_memLp2 {d M : ℝ} {y : SegmentProfile}
    (hy : BoundedField d M y) {g : Space → ℝ} (hg : MemLp g 2 volume) :
    MemLp (fun x => Real.exp (y.y x / 2) * g x) 2 volume := by
  have hexp_meas : AEStronglyMeasurable (fun x => Real.exp (y.y x / 2)) volume :=
    (Real.measurable_exp.comp_aemeasurable
      (y.yL6.aestronglyMeasurable.aemeasurable.div_const 2)).aestronglyMeasurable
  refine (hg.norm.const_mul M).mono' (hexp_meas.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hy.2.2] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)

/-- Schwache `L²`-Konvergenz `∇y_n ⇀ ∇y` + `y_n → y` f.ü. + gleichmäßige `L²`-Schranke
    unter `BoundedField d M` impliziert schwache `L²`-Konvergenz der gewichteten
    Gradienten `e^{y_n/2} ∇y_n ⇀ e^{y/2} ∇y`. -/
theorem weighted_grad_weak_L2 {d M G_bd : ℝ} (hd : 0 < d) (hdM : d ≤ M)
    (yn : ℕ → SegmentProfile) (y : SegmentProfile)
    (hyn_bd : ∀ n, BoundedField d M (yn n))
    (hy_ae : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun n => (yn n).y x) atTop (𝓝 (y.y x)))
    (hG_bd : ∀ n i, ‖((yn n).gradL2 i).toLp _‖ ≤ G_bd)
    (hweak : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪((yn n).gradL2 i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪(y.gradL2 i).toLp _, v⟫_ℝ)) :
    ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪(exp_half_mul_memLp2 (hyn_bd n) ((yn n).gradL2 i)).toLp _, v⟫_ℝ)
        atTop (𝓝 ⟪(exp_half_mul_memLp2 (boundedField_of_ae_tendsto hd hdM yn y hyn_bd hy_ae)
          (y.gradL2 i)).toLp _, v⟫_ℝ) := by
  have hy_bd := boundedField_of_ae_tendsto hd hdM yn y hyn_bd hy_ae
  have hM_pos : 0 < M := lt_of_lt_of_le hd hdM
  have hG_nn : 0 ≤ G_bd := (norm_nonneg _).trans (hG_bd 0 0)
  intro i v
  have hv_mem : MemLp (v : Space → ℝ) 2 volume := Lp.memLp v
  let vn : ℕ → Lp ℝ 2 (volume : Measure Space) :=
    fun n => (exp_half_mul_memLp2 (hyn_bd n) hv_mem).toLp _
  let vLim : Lp ℝ 2 (volume : Measure Space) :=
    (exp_half_mul_memLp2 hy_bd hv_mem).toLp _
  -- Umschreiben der Skalarprodukte via `L2.inner_def`
  have hinner_eq_n : ∀ n,
      ⟪(exp_half_mul_memLp2 (hyn_bd n) ((yn n).gradL2 i)).toLp _, v⟫_ℝ =
      ⟪((yn n).gradL2 i).toLp _, vn n⟫_ℝ := fun n => by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(exp_half_mul_memLp2 (hyn_bd n) ((yn n).gradL2 i)).coeFn_toLp,
      ((yn n).gradL2 i).coeFn_toLp,
      (exp_half_mul_memLp2 (hyn_bd n) hv_mem).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hinner_eq_lim :
      ⟪(exp_half_mul_memLp2 hy_bd (y.gradL2 i)).toLp _, v⟫_ℝ =
      ⟪(y.gradL2 i).toLp _, vLim⟫_ℝ := by
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(exp_half_mul_memLp2 hy_bd (y.gradL2 i)).coeFn_toLp,
      (y.gradL2 i).coeFn_toLp,
      (exp_half_mul_memLp2 hy_bd hv_mem).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  simp_rw [hinner_eq_n, hinner_eq_lim]
  -- Starke `L²`-Konvergenz `vn n → vLim` durch dominierte Konvergenz
  have hvn_sq_tend : Tendsto (fun n => ∫ x, ((vn n : Space → ℝ) x - (vLim : Space → ℝ) x) ^ 2)
      atTop (𝓝 0) := by
    have hv_sq_int : Integrable (fun x => (v : Space → ℝ) x ^ 2) volume :=
      (hv_mem.integrable_sq)
    have hdom_int : Integrable (fun x => (2 * M) ^ 2 * (v : Space → ℝ) x ^ 2) volume :=
      hv_sq_int.const_mul ((2 * M) ^ 2)
    have h0_eq : ∫ _ : Space, (0 : ℝ) = 0 := integral_zero _ _
    rw [← h0_eq]
    refine tendsto_integral_of_dominated_convergence
      (fun x => (2 * M) ^ 2 * (v : Space → ℝ) x ^ 2) ?_ hdom_int ?_ ?_
    · intro n
      exact (((Lp.memLp (vn n)).aestronglyMeasurable.sub
        (Lp.memLp vLim).aestronglyMeasurable).pow 2)
    · intro n
      filter_upwards [(exp_half_mul_memLp2 (hyn_bd n) hv_mem).coeFn_toLp,
        (exp_half_mul_memLp2 hy_bd hv_mem).coeFn_toLp,
        (hyn_bd n).2.2, hy_bd.2.2] with x h1 h2 hb1 hb2
      rw [h1, h2, Real.norm_of_nonneg (sq_nonneg _)]
      have hdiff : |Real.exp ((yn n).y x / 2) - Real.exp (y.y x / 2)| ≤ 2 * M := by
        rw [abs_le]; constructor <;> linarith [hb1.1, hb1.2, hb2.1, hb2.2]
      calc (Real.exp ((yn n).y x / 2) * v x - Real.exp (y.y x / 2) * v x) ^ 2
          = |Real.exp ((yn n).y x / 2) - Real.exp (y.y x / 2)| ^ 2 * v x ^ 2 := by
            rw [← sub_mul, mul_pow, sq_abs]
        _ ≤ (2 * M) ^ 2 * v x ^ 2 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hdiff 2) (sq_nonneg _)
    · have hall1 : ∀ᵐ x ∂(volume : Measure Space), ∀ n,
          (vn n : Space → ℝ) x = Real.exp ((yn n).y x / 2) * v x :=
        ae_all_iff.mpr fun n => (exp_half_mul_memLp2 (hyn_bd n) hv_mem).coeFn_toLp
      filter_upwards [hall1, (exp_half_mul_memLp2 hy_bd hv_mem).coeFn_toLp, hy_ae]
        with x h1 h2 ht
      have hfun : (fun n => ((vn n : Space → ℝ) x - (vLim : Space → ℝ) x) ^ 2) =
          fun n => (Real.exp ((yn n).y x / 2) * v x - Real.exp (y.y x / 2) * v x) ^ 2 := by
        ext n; rw [h1 n, h2]
      rw [hfun]
      have hexp : Tendsto (fun n => Real.exp ((yn n).y x / 2)) atTop (𝓝 (Real.exp (y.y x / 2))) :=
        (Real.continuous_exp.tendsto _).comp (ht.div_const 2)
      have h0 : Tendsto (fun n => (Real.exp ((yn n).y x / 2) * v x -
          Real.exp (y.y x / 2) * v x) ^ 2) atTop
          (𝓝 ((Real.exp (y.y x / 2) * v x - Real.exp (y.y x / 2) * v x) ^ 2)) :=
        ((hexp.mul_const (v x)).sub_const _).pow 2
      simpa using h0
  -- Kombination von `vn n → vLim` stark und `∇y_n ⇀ ∇y` schwach via Cauchy–Schwarz
  have hnorm_tend : Tendsto (fun n => ‖vn n - vLim‖) atTop (𝓝 0) := by
    have hsq : ∀ n, ‖vn n - vLim‖ ^ 2 = ∫ x, ((vn n : Space → ℝ) x - (vLim : Space → ℝ) x) ^ 2 := by
      intro n
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (vn n) vLim] with x hx
      rw [hx]; simp only [Pi.sub_apply, RCLike.inner_apply, conj_trivial, sq]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hvn_sq_tend
    simp only [Real.sqrt_zero] at hsqrt
    refine hsqrt.congr fun n => ?_
    change Real.sqrt (∫ x, ((vn n : Space → ℝ) x - (vLim : Space → ℝ) x) ^ 2) = ‖vn n - vLim‖
    rw [← hsq n, Real.sqrt_sq (norm_nonneg _)]
  have hterm1 : Tendsto (fun n => ⟪((yn n).gradL2 i).toLp _, vn n - vLim⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hnorm_tend.const_mul G_bd)
    calc |⟪((yn n).gradL2 i).toLp _, vn n - vLim⟫_ℝ|
        ≤ ‖((yn n).gradL2 i).toLp _‖ * ‖vn n - vLim‖ := abs_real_inner_le_norm _ _
      _ ≤ G_bd * ‖vn n - vLim‖ := mul_le_mul_of_nonneg_right (hG_bd n i) (norm_nonneg _)
  have hsum := hterm1.add (hweak i vLim)
  rw [zero_add] at hsum
  exact hsum.congr fun n => by rw [inner_sub_right]; ring

/-! ## 3. Gewichtete quartische Unterhalbstetigkeit `W₄(y) ≤ C` -/

theorem weighted_W4_lsc_of_bounded (p : Parameters) {d M G_bd C : ℝ}
    (hd : 0 < d) (hdM : d ≤ M)
    (yn : ℕ → SegmentProfile) (y : SegmentProfile)
    (hyn_bd : ∀ n, BoundedField d M (yn n))
    (hy_ae : ∀ᵐ x ∂(volume : Measure Space), Tendsto (fun n => (yn n).y x) atTop (𝓝 (y.y x)))
    (hG_bd : ∀ n i, ‖((yn n).gradL2 i).toLp _‖ ≤ G_bd)
    (hweak : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪((yn n).gradL2 i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪(y.gradL2 i).toLp _, v⟫_ℝ))
    (hW4_int : ∀ n, Integrable (fun x => Real.exp (2 * (yn n).y x) * (fieldGradientSq (yn n) x) ^ 2) volume)
    (hW4_le : ∀ n, W4 p (yn n) ≤ C) :
    Integrable (fun x => Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2) volume ∧
    W4 p y ≤ C := by
  have hy_bd := boundedField_of_ae_tendsto hd hdM yn y hyn_bd hy_ae
  have hell := p.ellPos; have hG := p.GPos; have hpi := Real.pi_pos
  let gn : ℕ → Fin 3 → Space → ℝ := fun n i x => Real.exp ((yn n).y x / 2) * (yn n).grad i x
  let g : Fin 3 → Space → ℝ := fun i x => Real.exp (y.y x / 2) * y.grad i x
  have hgn_lp : ∀ n i, MemLp (gn n i) 2 volume :=
    fun n i => exp_half_mul_memLp2 (hyn_bd n) ((yn n).gradL2 i)
  have hg_lp : ∀ i, MemLp (g i) 2 volume :=
    fun i => exp_half_mul_memLp2 hy_bd (y.gradL2 i)
  have hsq_eq : ∀ (z : SegmentProfile) (x : Space),
      (∑ i : Fin 3, (Real.exp (z.y x / 2) * z.grad i x) ^ 2) ^ 2 =
      Real.exp (2 * z.y x) * (fieldGradientSq z x) ^ 2 := fun z x => by
    unfold fieldGradientSq
    simp_rw [mul_pow, ← Finset.mul_sum, mul_pow]
    congr 1
    rw [← pow_mul, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hgn4 : ∀ n, Integrable (fun x => (∑ i : Fin 3, gn n i x ^ 2) ^ 2) volume := fun n => by
    have heq : (fun x => (∑ i : Fin 3, gn n i x ^ 2) ^ 2) =
        fun x => Real.exp (2 * (yn n).y x) * (fieldGradientSq (yn n) x) ^ 2 :=
      funext fun x => hsq_eq (yn n) x
    rw [heq]; exact hW4_int n
  let C' := (8 * Real.pi * p.G / p.ell ^ 2) * C
  have hC' : ∀ n, ∫ x, (∑ i : Fin 3, gn n i x ^ 2) ^ 2 ≤ C' := fun n => by
    have heq : (fun x => (∑ i : Fin 3, gn n i x ^ 2) ^ 2) =
        fun x => Real.exp (2 * (yn n).y x) * (fieldGradientSq (yn n) x) ^ 2 :=
      funext fun x => hsq_eq (yn n) x
    rw [heq]
    have hle := hW4_le n
    unfold W4 at hle
    have hmul := mul_le_mul_of_nonneg_left hle
      (by positivity : 0 ≤ 8 * Real.pi * p.G / p.ell ^ 2)
    have hl : (8 * Real.pi * p.G / p.ell ^ 2) *
        (p.ell ^ 2 / (8 * Real.pi * p.G) * ∫ x, Real.exp (2 * (yn n).y x) * (fieldGradientSq (yn n) x) ^ 2) =
        ∫ x, Real.exp (2 * (yn n).y x) * (fieldGradientSq (yn n) x) ^ 2 := by
      field_simp [hell.ne', hG.ne', hpi.ne']
    linarith
  have hw := weighted_grad_weak_L2 hd hdM yn y hyn_bd hy_ae hG_bd hweak
  obtain ⟨hint_lim, hle_lim⟩ := quartic_lsc_of_weak_L2 gn g hgn_lp hg_lp hgn4 hC' hw
  have heq_lim : (fun x => (∑ i : Fin 3, g i x ^ 2) ^ 2) =
      fun x => Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2 :=
    funext fun x => hsq_eq y x
  rw [heq_lim] at hint_lim hle_lim
  refine ⟨hint_lim, ?_⟩
  unfold W4
  have hmul := mul_le_mul_of_nonneg_left hle_lim
    (by positivity : 0 ≤ p.ell ^ 2 / (8 * Real.pi * p.G))
  have hr : p.ell ^ 2 / (8 * Real.pi * p.G) * C' = C := by
    dsimp only [C']; field_simp [hell.ne', hG.ne', hpi.ne']
  linarith

end

end SSZ.M1

#print axioms SSZ.M1.boundedField_of_ae_tendsto
#print axioms SSZ.M1.boundedField_gradL4_integral_le
#print axioms SSZ.M1.weighted_grad_weak_L2
#print axioms SSZ.M1.weighted_W4_lsc_of_bounded
