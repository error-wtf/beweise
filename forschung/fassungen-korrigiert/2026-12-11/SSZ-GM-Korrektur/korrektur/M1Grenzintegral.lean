import korrektur.M1Kompaktheitsreduktion
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

theorem moving_integral_zero (d g : ℕ → Space → ℝ) (b : Space → ℝ)
    (hi : ∀ n, Integrable (d n)) (hg : ∀ n, Integrable (g n)) (hb : Integrable b)
    (hn : ∀ x, 0 ≤ b x) (hd : ∀ n x, 0 ≤ d n x)
    (hle : ∀ n, ∀ᵐ x ∂volume, d n x ≤ g n x)
    (ht : Tendsto (fun n => ∫ x, g n x) atTop (𝓝 (∫ x, b x)))
    (ha : ∀ᵐ x ∂volume, Tendsto (fun n => g n x - d n x) atTop (𝓝 (b x))) :
    Tendsto (fun n => ∫ x, d n x) atTop (𝓝 0) := by
  let c (n : ℕ) (x : Space) := min (g n x - d n x) (b x)
  have hc (n : ℕ) : Integrable (c n) := ((hg n).sub (hi n)).inf hb
  have hlim : Tendsto (fun n => ∫ x, c n x) atTop (𝓝 (∫ x, b x)) := by
    refine tendsto_integral_of_dominated_convergence b
      (fun n => (hc n).aestronglyMeasurable) hb ?_ ?_
    · intro n
      filter_upwards [hle n] with x hx
      have h : 0 ≤ c n x := le_min (sub_nonneg.mpr hx) (hn x)
      rw [Real.norm_eq_abs,abs_of_nonneg h]
      exact min_le_right _ _
    · filter_upwards [ha] with x hx
      simpa only [min_self] using hx.min (tendsto_const_nhds (x := b x))
  have h0 := ht.sub hlim
  rw [sub_self] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
    (fun n => integral_nonneg (hd n)) ?_
  intro n
  have h := integral_mono (hc n) ((hg n).sub (hi n)) (fun _ => min_le_left _ _)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (hg n) (hi n)] at h
  exact le_sub_comm.mp h

theorem uniform_shift_ae (y : ℕ → SegmentProfile) (z : SegmentProfile) (a : ℕ → Space)
    (h : FieldUniformConvergence y z a) :
    ∀ᵐ x ∂volume, Tendsto (fun n => (y n).y (x+a n)) atTop (𝓝 (z.y x)) := by
  choose N hN using fun k : ℕ => h (1/((k:ℝ)+1)) (by positivity)
  have H : ∀ᵐ x ∂volume, ∀ k n : ℕ, N k ≤ n →
      |(y n).y (x+a n) - z.y x| ≤ 1/((k:ℝ)+1) := by
    apply ae_all_iff.mpr
    intro k
    apply ae_all_iff.mpr
    intro n
    by_cases hkn : N k ≤ n
    · exact (hN k n hkn).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => (hkn h').elim
  filter_upwards [H] with x hx
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨k,hk⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)).exists
  filter_upwards [eventually_ge_atTop (N k)] with n hn
  rw [Real.dist_eq]
  exact (hx k n hn).trans_lt hk

theorem ae_subseq_nonneg (d : ℕ → Space → ℝ) (hi : ∀ n, Integrable (d n))
    (hd : ∀ n x, 0 ≤ d n x) (ht : Tendsto (fun n => ∫ x, d n x) atTop (𝓝 0)) :
    ∃ i : ℕ → ℕ, StrictMono i ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => d (i n) x) atTop (𝓝 0) := by
  have hm : TendstoInMeasure volume d atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 1) (by norm_num) (by norm_num)
    have h := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
    simp only [Function.comp_def, ENNReal.ofReal_zero] at h
    apply h.congr'
    filter_upwards with n
    change ENNReal.ofReal (∫ x, d n x) = eLpNorm (d n - 0) 1 volume
    rw [sub_zero,eLpNorm_one_eq_lintegral_enorm (hi n).aestronglyMeasurable,
      ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall (hd n))]
    apply lintegral_congr
    intro x
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_nonneg (hd n x)]
  exact hm.exists_seq_tendsto_ae
end SSZ.M1
#print axioms SSZ.M1.moving_integral_zero
#print axioms SSZ.M1.uniform_shift_ae
#print axioms SSZ.M1.ae_subseq_nonneg
