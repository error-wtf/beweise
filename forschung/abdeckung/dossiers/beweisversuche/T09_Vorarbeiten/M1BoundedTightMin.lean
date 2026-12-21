import korrektur.M1BoundedExtraction

/-!
# M1BoundedTightMin — Globaler Minimierer aus straffer `BoundedField d M`-Minimierungsfolge (T09)

Dieses Modul verknüpft:
1. `M1SchwacheKompaktheit.hilbert_tuple_bounded_seq_weak_subseq` (11-Tupel in `L²(ℝ³)`),
2. `M1H1Compactness.h1_tight_weak_implies_strong_L2` (starke `L²`-Konvergenz von `re.f` und `im.f`),
3. `M1CubicFieldCompactness.weakGradient_of_weak_L2_limit` (`WeakGradient`-Erhalt der Materie),
4. `M1BoundedExtraction.exists_local_ae_subseq_of_Linf_bound` (f.ü.-Konvergenz von `y_n`),
5. `M1BoundedMinimizer.bounded_quartic_global_min_of_limits` (Grenzzulässigkeit & `GlobalMinimum`)

zum vollständigen Satz `bounded_tight_quartic_global_min`.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set Topology
open scoped BigOperators InnerProductSpace

namespace SSZ.M1

noncomputable section

private theorem toLp_coeFn_eq_t (f : Lp ℝ 2 (volume : Measure Space)) :
    (Lp.memLp f).toLp f = f := by
  ext1; exact (Lp.memLp f).coeFn_toLp

private theorem l2_norm_sq_eq_integral {f : Space → ℝ} (hf : MemLp f 2 volume) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]; simp only [RCLike.inner_apply, conj_trivial, sq]

/-- **Hauptbaustein für `hsub_min` (T09):** Jede straffe Minimierungsfolge in `QuarticDomain p`
    mit gleichmäßiger Feldschranke `BoundedField d M` und positiver Mindestmasse `m₀ > 0`
    liefert einen globalen Minimierer von `quarticFunctional p Q`. -/
theorem bounded_tight_quartic_global_min (p : Parameters) {Q e d M : ℝ}
    (hd : 0 < d) (hdM : d ≤ M)
    (he_wit : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (un : ℕ → QuarticDomain p)
    (hmin : MinimizingSequence (quarticFunctional p Q) e un)
    (hbd : ∀ n, BoundedField d M (un n).1.2)
    (hmass : ∃ m0 > 0, ∀ n, m0 ≤ normSq (un n).1.1)
    (htight_re : ∀ ε > 0, ∃ R > 0, ∀ n, ∫ x in (EuBall 0 R)ᶜ, (un n).1.1.re.f x ^ 2 < ε)
    (htight_im : ∀ ε > 0, ∃ R > 0, ∀ n, ∫ x in (EuBall 0 R)ᶜ, (un n).1.1.im.f x ^ 2 < ε) :
    ∃ u : QuarticDomain p, SSZPaper.GlobalMinimum (quarticFunctional p Q) u := by
  have hM_pos : 0 < M := lt_of_lt_of_le hd hdM
  have hms_pos : 0 < mstar p ^ 2 := by unfold mstar; rw [Real.sq_sqrt (by linarith [p.lamLt])]; linarith [p.lamLt]
  -- Endstück mit `F_Q(u_n) ≤ e + 1`
  obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp hmin.2) 1 one_pos
  let vn : ℕ → QuarticDomain p := fun k => un (k + N0)
  have hE_bd : ∀ k, quarticFunctional p Q (vn k) ≤ e + 1 := fun k => by
    have h := hN0 (k + N0) (Nat.le_add_left N0 k)
    rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).2]
  have hpot_nn : ∀ u, 0 ≤ u → 0 ≤ potential p u := fun u hu =>
    (concrete_potential_lower p u hu).trans' (mul_nonneg (sq_nonneg _) hu)
  have hE_nn : 0 ≤ e + 1 := by
    have h0 : 0 ≤ quarticFunctional p Q (vn 0) := by
      change 0 ≤ quarticEnergy p Q _ _; unfold quarticEnergy gravityEnergy
      have hQ : 0 ≤ Q ^ 2 / (4 * weightedNorm (vn 0).1.1 (vn 0).1.2) :=
        div_nonneg (sq_nonneg Q) (by linarith [(vn 0).2.1.2.1])
      have hT : 0 ≤ matterT (vn 0).1.1 := integral_nonneg fun _ =>
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hV : 0 ≤ weightedV p (vn 0).1.1 (vn 0).1.2 := integral_nonneg fun _ =>
        mul_nonneg (Real.exp_nonneg _) (hpot_nn _ (density_nonnegative _ _))
      have hW2 : 0 ≤ W2 p (vn 0).1.2 := by
        unfold W2; exact div_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by have := p.GPos; positivity)
      have hW4 : 0 ≤ W4 p (vn 0).1.2 := boundedField_W4_nonneg p _
      linarith
    linarith [hE_bd 0]
  -- Gleichmäßige Schranken an `T_k`, `normSq_k` und `W2_k`
  have hT_bd : ∀ k, matterT (vn k).1.1 ≤ e + 1 := fun k => by
    have h := hE_bd k; change quarticEnergy p Q _ _ ≤ _ at h; unfold quarticEnergy gravityEnergy at h
    have hQ : 0 ≤ Q ^ 2 / (4 * weightedNorm (vn k).1.1 (vn k).1.2) :=
      div_nonneg (sq_nonneg Q) (by linarith [(vn k).2.1.2.1])
    have hV : 0 ≤ weightedV p (vn k).1.1 (vn k).1.2 := integral_nonneg fun _ =>
      mul_nonneg (Real.exp_nonneg _) (hpot_nn _ (density_nonnegative _ _))
    have hW2 : 0 ≤ W2 p (vn k).1.2 := by
      unfold W2; exact div_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by have := p.GPos; positivity)
    have hW4 : 0 ≤ W4 p (vn k).1.2 := boundedField_W4_nonneg p _
    linarith
  have hV_bd : ∀ k, weightedV p (vn k).1.1 (vn k).1.2 ≤ e + 1 := fun k => by
    have h := hE_bd k; change quarticEnergy p Q _ _ ≤ _ at h; unfold quarticEnergy gravityEnergy at h
    have hQ : 0 ≤ Q ^ 2 / (4 * weightedNorm (vn k).1.1 (vn k).1.2) :=
      div_nonneg (sq_nonneg Q) (by linarith [(vn k).2.1.2.1])
    have hT : 0 ≤ matterT (vn k).1.1 := integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hW2 : 0 ≤ W2 p (vn k).1.2 := by
      unfold W2; exact div_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by have := p.GPos; positivity)
    have hW4 : 0 ≤ W4 p (vn k).1.2 := boundedField_W4_nonneg p _
    linarith
  have hW2_bd : ∀ k, W2 p (vn k).1.2 ≤ e + 1 := fun k => by
    have h := hE_bd k; change quarticEnergy p Q _ _ ≤ _ at h; unfold quarticEnergy gravityEnergy at h
    have hQ : 0 ≤ Q ^ 2 / (4 * weightedNorm (vn k).1.1 (vn k).1.2) :=
      div_nonneg (sq_nonneg Q) (by linarith [(vn k).2.1.2.1])
    have hT : 0 ≤ matterT (vn k).1.1 := integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hV : 0 ≤ weightedV p (vn k).1.1 (vn k).1.2 := integral_nonneg fun _ =>
      mul_nonneg (Real.exp_nonneg _) (hpot_nn _ (density_nonnegative _ _))
    have hW4 : 0 ≤ W4 p (vn k).1.2 := boundedField_W4_nonneg p _
    linarith
  let M_f : ℝ := M ^ 4 / mstar p ^ 2 * (e + 1)
  have hnorm_bd : ∀ k, normSq (vn k).1.1 ≤ M_f := fun k => by
    have hle : M ^ (-4 : ℤ) * mstar p ^ 2 * normSq (vn k).1.1 ≤ weightedV p (vn k).1.1 (vn k).1.2 := by
      unfold normSq weightedV
      rw [← integral_const_mul]
      refine integral_mono_ae ((vn k).2.1.1.2.1.const_mul _) (vn k).2.1.2.2.2.1 ?_
      filter_upwards [boundedField_weight_bounds (hbd (k + N0))] with x hx
      calc M ^ (-4 : ℤ) * mstar p ^ 2 * density (vn k).1.1 x
          = M ^ (-4 : ℤ) * (mstar p ^ 2 * density (vn k).1.1 x) := by ring
        _ ≤ Real.exp (-2 * (vn k).1.2.y x) * potential p (density (vn k).1.1 x) :=
            mul_le_mul hx.2.2.1 (concrete_potential_lower p _ (density_nonnegative _ x))
              (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)) (Real.exp_nonneg _)
    have hcoef : 0 < M ^ 4 / mstar p ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left (hle.trans (hV_bd k)) hcoef.le
    have hl : (M ^ 4 / mstar p ^ 2) * (M ^ (-4 : ℤ) * mstar p ^ 2 * normSq (vn k).1.1) =
        normSq (vn k).1.1 := by
      have hms_ne : mstar p ≠ 0 := fun h0 => by rw [h0] at hms_pos; norm_num at hms_pos
      rw [show M ^ (-4 : ℤ) = (M ^ 4)⁻¹ by norm_cast]
      field_simp [hM_pos.ne', hms_ne]
    linarith
  let G_max : ℝ := max (e + 1) (8 * Real.pi * p.G * (e + 1) + 1)
  have hG_pos : 0 < G_max := lt_of_lt_of_le (by have := p.GPos; have := Real.pi_pos; positivity) (le_max_right _ _)
  have hG_bd_int : ∀ k i, ∫ x, (vn k).1.2.grad i x ^ 2 ≤ G_max := fun k i => by
    have hG := p.GPos; have hpi := Real.pi_pos
    have h1 := hW2_bd k; unfold W2 fieldGradientSq at h1
    have hsum_le : ∫ x, ∑ j : Fin 3, (vn k).1.2.grad j x ^ 2 ≤ 8 * Real.pi * p.G * (e + 1) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 8 * Real.pi * p.G)
      have hl : 8 * Real.pi * p.G * ((∫ x, ∑ j : Fin 3, (vn k).1.2.grad j x ^ 2) /
          (8 * Real.pi * p.G)) = ∫ x, ∑ j : Fin 3, (vn k).1.2.grad j x ^ 2 := by
        field_simp [hG.ne', hpi.ne']
      linarith
    have hle_i : ∫ x, (vn k).1.2.grad i x ^ 2 ≤ ∫ x, ∑ j : Fin 3, (vn k).1.2.grad j x ^ 2 :=
      integral_mono ((vn k).1.2.gradL2 i).integrable_sq (vn k).2.1.2.2.2.2 fun x =>
        Finset.single_le_sum (f := fun j => (vn k).1.2.grad j x ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact (hle_i.trans (hsum_le.trans (by linarith))).trans (le_max_right _ _)
  have hTre_bd_int : ∀ k i, ∫ x, (vn k).1.1.re.grad i x ^ 2 ≤ e + 1 := fun k i => by
    have hle : ∫ x, (vn k).1.1.re.grad i x ^ 2 ≤ matterT (vn k).1.1 := by
      unfold matterT matterGradientSq
      refine integral_mono ((vn k).1.1.re.gradL2 i).integrable_sq (vn k).2.1.1.2.2.1 fun x => ?_
      have h1 := Finset.single_le_sum
        (f := fun j => (vn k).1.1.re.grad j x ^ 2 + (vn k).1.1.im.grad j x ^ 2)
        (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
      linarith [sq_nonneg ((vn k).1.1.im.grad i x)]
    linarith [hT_bd k]
  have hTim_bd_int : ∀ k i, ∫ x, (vn k).1.1.im.grad i x ^ 2 ≤ e + 1 := fun k i => by
    have hle : ∫ x, (vn k).1.1.im.grad i x ^ 2 ≤ matterT (vn k).1.1 := by
      unfold matterT matterGradientSq
      refine integral_mono ((vn k).1.1.im.gradL2 i).integrable_sq (vn k).2.1.1.2.2.1 fun x => ?_
      have h1 := Finset.single_le_sum
        (f := fun j => (vn k).1.1.re.grad j x ^ 2 + (vn k).1.1.im.grad j x ^ 2)
        (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
      linarith [sq_nonneg ((vn k).1.1.re.grad i x)]
    linarith [hT_bd k]
  have hre_bd_int : ∀ k, ∫ x, (vn k).1.1.re.f x ^ 2 ≤ M_f := fun k => by
    have hle : ∫ x, (vn k).1.1.re.f x ^ 2 ≤ normSq (vn k).1.1 :=
      integral_mono (vn k).1.1.re.fL2.integrable_sq (vn k).2.1.1.2.1 fun x => by
        unfold density; linarith [sq_nonneg ((vn k).1.1.im.f x)]
    linarith [hnorm_bd k]
  have him_bd_int : ∀ k, ∫ x, (vn k).1.1.im.f x ^ 2 ≤ M_f := fun k => by
    have hle : ∫ x, (vn k).1.1.im.f x ^ 2 ≤ normSq (vn k).1.1 :=
      integral_mono (vn k).1.1.im.fL2.integrable_sq (vn k).2.1.1.2.1 fun x => by
        unfold density; linarith [sq_nonneg ((vn k).1.1.re.f x)]
    linarith [hnorm_bd k]
  -- Gemeinsame schwach konvergente Teilfolge des 11-Komponenten-Tupels in `L²(ℝ³)`
  let R_tot : ℝ := Real.sqrt (max M_f G_max) + 1
  have hR_nn : 0 ≤ R_tot := by positivity
  have hnorm_of_sq : ∀ (f : Space → ℝ) (hf : MemLp f 2 volume),
      ∫ x, f x ^ 2 ≤ max M_f G_max → ‖hf.toLp f‖ ≤ R_tot := fun f hf hle => by
    have hsq : ‖hf.toLp f‖ ^ 2 ≤ R_tot ^ 2 := by
      rw [l2_norm_sq_eq_integral hf]
      have h1 : (Real.sqrt (max M_f G_max)) ^ 2 = max M_f G_max :=
        Real.sq_sqrt (by linarith [show 0 ≤ G_max from hG_pos.le, le_max_right M_f G_max])
      nlinarith [Real.sqrt_nonneg (max M_f G_max)]
    exact le_of_sq_le_sq hsq hR_nn
  let tup : Fin 11 → ℕ → Lp ℝ 2 (volume : Measure Space) := fun idx k =>
    match idx with
    | ⟨0, _⟩ => (vn k).1.1.re.fL2.toLp _
    | ⟨1, _⟩ => (vn k).1.1.im.fL2.toLp _
    | ⟨2, _⟩ => ((vn k).1.1.re.gradL2 0).toLp _
    | ⟨3, _⟩ => ((vn k).1.1.re.gradL2 1).toLp _
    | ⟨4, _⟩ => ((vn k).1.1.re.gradL2 2).toLp _
    | ⟨5, _⟩ => ((vn k).1.1.im.gradL2 0).toLp _
    | ⟨6, _⟩ => ((vn k).1.1.im.gradL2 1).toLp _
    | ⟨7, _⟩ => ((vn k).1.1.im.gradL2 2).toLp _
    | ⟨8, _⟩ => ((vn k).1.2.gradL2 0).toLp _
    | ⟨9, _⟩ => ((vn k).1.2.gradL2 1).toLp _
    | ⟨10, _⟩ => ((vn k).1.2.gradL2 2).toLp _
  have hG_ge : e + 1 ≤ G_max := le_max_left _ _
  have htup_bd : ∀ idx k, ‖tup idx k‖ ≤ R_tot := fun idx k => by
    fin_cases idx
    · exact hnorm_of_sq _ _ ((hre_bd_int k).trans (le_max_left _ _))
    · exact hnorm_of_sq _ _ ((him_bd_int k).trans (le_max_left _ _))
    · exact hnorm_of_sq _ _ ((hTre_bd_int k 0).trans (hG_ge.trans (le_max_right _ _)))
    · exact hnorm_of_sq _ _ ((hTre_bd_int k 1).trans (hG_ge.trans (le_max_right _ _)))
    · exact hnorm_of_sq _ _ ((hTre_bd_int k 2).trans (hG_ge.trans (le_max_right _ _)))
    · exact hnorm_of_sq _ _ ((hTim_bd_int k 0).trans (hG_ge.trans (le_max_right _ _)))
    · exact hnorm_of_sq _ _ ((hTim_bd_int k 1).trans (hG_ge.trans (le_max_right _ _)))
    · exact hnorm_of_sq _ _ ((hTim_bd_int k 2).trans (hG_ge.trans (le_max_right _ _)))
    · exact hnorm_of_sq _ _ ((hG_bd_int k 0).trans (le_max_right _ _))
    · exact hnorm_of_sq _ _ ((hG_bd_int k 1).trans (le_max_right _ _))
    · exact hnorm_of_sq _ _ ((hG_bd_int k 2).trans (le_max_right _ _))
  obtain ⟨φ, lim, hφ, _, hweak_tup⟩ :=
    hilbert_tuple_bounded_seq_weak_subseq 11 tup hR_nn htup_bd
  let gReLim : Fin 3 → Lp ℝ 2 (volume : Measure Space) := fun i =>
    match i with | ⟨0, _⟩ => lim ⟨2, by omega⟩ | ⟨1, _⟩ => lim ⟨3, by omega⟩ | ⟨2, _⟩ => lim ⟨4, by omega⟩
  let gImLim : Fin 3 → Lp ℝ 2 (volume : Measure Space) := fun i =>
    match i with | ⟨0, _⟩ => lim ⟨5, by omega⟩ | ⟨1, _⟩ => lim ⟨6, by omega⟩ | ⟨2, _⟩ => lim ⟨7, by omega⟩
  let gYLim : Fin 3 → Lp ℝ 2 (volume : Measure Space) := fun i =>
    match i with | ⟨0, _⟩ => lim ⟨8, by omega⟩ | ⟨1, _⟩ => lim ⟨9, by omega⟩ | ⟨2, _⟩ => lim ⟨10, by omega⟩
  have hw_re_g : ∀ i v, Tendsto (fun k => ⟪((vn (φ k)).1.1.re.gradL2 i).toLp _, v⟫_ℝ)
      atTop (𝓝 ⟪gReLim i, v⟫_ℝ) := fun i v => by
    fin_cases i
    · exact hweak_tup ⟨2, by omega⟩ v
    · exact hweak_tup ⟨3, by omega⟩ v
    · exact hweak_tup ⟨4, by omega⟩ v
  have hw_im_g : ∀ i v, Tendsto (fun k => ⟪((vn (φ k)).1.1.im.gradL2 i).toLp _, v⟫_ℝ)
      atTop (𝓝 ⟪gImLim i, v⟫_ℝ) := fun i v => by
    fin_cases i
    · exact hweak_tup ⟨5, by omega⟩ v
    · exact hweak_tup ⟨6, by omega⟩ v
    · exact hweak_tup ⟨7, by omega⟩ v
  have hw_y_g : ∀ i v, Tendsto (fun k => ⟪((vn (φ k)).1.2.gradL2 i).toLp _, v⟫_ℝ)
      atTop (𝓝 ⟪gYLim i, v⟫_ℝ) := fun i v => by
    fin_cases i
    · exact hweak_tup ⟨8, by omega⟩ v
    · exact hweak_tup ⟨9, by omega⟩ v
    · exact hweak_tup ⟨10, by omega⟩ v
  -- Lokale f.ü.-Diagonalfolge für `y`
  let L_y : ℝ := max (2 * max |Real.log d| |Real.log M|) 1
  have hL_pos : 0 < L_y := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨ψ, yLim, hψ, hy_ae, hw_y_sub, hg_y_eq⟩ :=
    exists_local_ae_subseq_of_Linf_bound hL_pos hG_pos
      (fun k => (vn (φ k)).1.2)
      (fun k => (boundedField_weight_bounds (hbd (φ k + N0))).mono fun x hx =>
        hx.2.2.2.2.2.2.trans (le_max_left _ _))
      (fun k i => hG_bd_int (φ k) i) gYLim hw_y_g
  let idx : ℕ → ℕ := fun k => φ (ψ k) + N0
  have hidx_tend : Tendsto idx atTop atTop :=
    (tendsto_add_atTop_nat N0).comp (hφ.comp hψ).tendsto_atTop
  -- Starke `L²`-Konvergenz und `WeakGradient` für `re` und `im`
  let fRe : Space → ℝ := (lim ⟨0, by omega⟩ : Space → ℝ)
  let fIm : Space → ℝ := (lim ⟨1, by omega⟩ : Space → ℝ)
  have hfRe_lp : MemLp fRe 2 volume := Lp.memLp _
  have hfIm_lp : MemLp fIm 2 volume := Lp.memLp _
  have hre_L2 : Tendsto (fun k => ∫ x, ((un (idx k)).1.1.re.f x - fRe x) ^ 2) atTop (𝓝 0) :=
    h1_tight_weak_implies_strong_L2
      (fun k => (un (idx k)).1.1.re.f) (fun k => (un (idx k)).1.1.re.grad) fRe
      (fun k => (un (idx k)).1.1.re.fL2) (fun k i => (un (idx k)).1.1.re.gradL2 i)
      hfRe_lp (fun k => (un (idx k)).1.1.re.weak)
      ⟨M_f, fun k => hre_bd_int (φ (ψ k))⟩
      ⟨e + 1, fun k i => hTre_bd_int (φ (ψ k)) i⟩
      (fun ε hε => by obtain ⟨R, hR, h⟩ := htight_re ε hε; exact ⟨R, hR, fun k => h (idx k)⟩)
      (fun v => by
        have h := (hweak_tup ⟨0, by omega⟩ v).comp hψ.tendsto_atTop
        rw [toLp_coeFn_eq_t]
        exact h.congr fun k => rfl)
  have him_L2 : Tendsto (fun k => ∫ x, ((un (idx k)).1.1.im.f x - fIm x) ^ 2) atTop (𝓝 0) :=
    h1_tight_weak_implies_strong_L2
      (fun k => (un (idx k)).1.1.im.f) (fun k => (un (idx k)).1.1.im.grad) fIm
      (fun k => (un (idx k)).1.1.im.fL2) (fun k i => (un (idx k)).1.1.im.gradL2 i)
      hfIm_lp (fun k => (un (idx k)).1.1.im.weak)
      ⟨M_f, fun k => him_bd_int (φ (ψ k))⟩
      ⟨e + 1, fun k i => hTim_bd_int (φ (ψ k)) i⟩
      (fun ε hε => by obtain ⟨R, hR, h⟩ := htight_im ε hε; exact ⟨R, hR, fun k => h (idx k)⟩)
      (fun v => by
        have h := (hweak_tup ⟨1, by omega⟩ v).comp hψ.tendsto_atTop
        rw [toLp_coeFn_eq_t]
        exact h.congr fun k => rfl)
  have hw_re_lim : WeakGradient fRe (fun i => (gReLim i : Space → ℝ)) :=
    weakGradient_of_weak_L2_limit
      (fun k => (un (idx k)).1.1.re.f) (fun k i => (un (idx k)).1.1.re.grad i)
      fRe (fun i => (gReLim i : Space → ℝ))
      (fun k => (un (idx k)).1.1.re.fL2) (fun k i => (un (idx k)).1.1.re.gradL2 i)
      hfRe_lp (fun i => Lp.memLp _)
      (fun v => by
        have h := (hweak_tup ⟨0, by omega⟩ v).comp hψ.tendsto_atTop
        rw [toLp_coeFn_eq_t]
        exact h.congr fun k => rfl)
      (fun i v => by
        have h := (hw_re_g i v).comp hψ.tendsto_atTop
        rw [toLp_coeFn_eq_t]
        exact h.congr fun k => rfl)
      (fun k => (un (idx k)).1.1.re.weak)
  have hw_im_lim : WeakGradient fIm (fun i => (gImLim i : Space → ℝ)) :=
    weakGradient_of_weak_L2_limit
      (fun k => (un (idx k)).1.1.im.f) (fun k i => (un (idx k)).1.1.im.grad i)
      fIm (fun i => (gImLim i : Space → ℝ))
      (fun k => (un (idx k)).1.1.im.fL2) (fun k i => (un (idx k)).1.1.im.gradL2 i)
      hfIm_lp (fun i => Lp.memLp _)
      (fun v => by
        have h := (hweak_tup ⟨1, by omega⟩ v).comp hψ.tendsto_atTop
        rw [toLp_coeFn_eq_t]
        exact h.congr fun k => rfl)
      (fun i v => by
        have h := (hw_im_g i v).comp hψ.tendsto_atTop
        rw [toLp_coeFn_eq_t]
        exact h.congr fun k => rfl)
      (fun k => (un (idx k)).1.1.im.weak)
  let fLim : MatterProfile :=
    { re := ⟨fRe, fun i => gReLim i, hfRe_lp, fun i => Lp.memLp _, hw_re_lim⟩
      im := ⟨fIm, fun i => gImLim i, hfIm_lp, fun i => Lp.memLp _, hw_im_lim⟩ }
  -- Positive Grenzmasse `0 < normSq fLim`
  have hnorm_pos : 0 < normSq fLim := by
    obtain ⟨m0, hm0_pos, hm0⟩ := hmass
    have hdens_lim_int : Integrable (density fLim) volume :=
      fLim.re.fL2.integrable_sq.add fLim.im.fL2.integrable_sq
    have hρ_L1 := flat_density_L1_tendsto_of_L2 (fun k => (un (idx k)).1.1) fLim hre_L2 him_L2
    have hnorm_tend : Tendsto (fun k => normSq (un (idx k)).1.1) atTop (𝓝 (normSq fLim)) := by
      have hsub_tend : Tendsto (fun k => normSq (un (idx k)).1.1 - normSq fLim) atTop (𝓝 0) :=
        squeeze_zero_norm (fun k => by
          unfold normSq
          rw [← integral_sub (un (idx k)).2.1.1.2.1 hdens_lim_int]
          exact norm_integral_le_integral_norm _) hρ_L1
      simpa using hsub_tend.add_const (normSq fLim)
    exact lt_of_lt_of_le hm0_pos (ge_of_tendsto hnorm_tend (Eventually.of_forall fun k => hm0 (idx k)))
  -- Abschluss über `bounded_quartic_global_min_of_limits`
  have hweak_y_eq : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun k => ⟪((un (idx k)).1.2.gradL2 i).toLp _, v⟫_ℝ) atTop
        (𝓝 ⟪(yLim.gradL2 i).toLp _, v⟫_ℝ) := fun i v => by
    have h1 := hw_y_sub i v
    have heq : (yLim.gradL2 i).toLp _ = gYLim i := by
      ext1; exact (yLim.gradL2 i).coeFn_toLp.trans (hg_y_eq i)
    rwa [heq]
  exact bounded_quartic_global_min_of_limits p hd hdM he_wit
    (fun k => un (idx k)) ⟨he_wit, hmin.2.comp hidx_tend⟩
    (fun k => hbd (idx k)) fLim yLim hnorm_pos hre_L2 him_L2 hy_ae
    (fun k i => hnorm_of_sq _ _ ((hG_bd_int (φ (ψ k)) i).trans (le_max_right _ _)))
    (fun i v => by
      have h := (hw_re_g i v).comp hψ.tendsto_atTop
      change Tendsto _ atTop (𝓝 ⟪(Lp.memLp (gReLim i)).toLp _, v⟫_ℝ)
      rw [toLp_coeFn_eq_t]
      exact h.congr fun k => rfl)
    (fun i v => by
      have h := (hw_im_g i v).comp hψ.tendsto_atTop
      change Tendsto _ atTop (𝓝 ⟪(Lp.memLp (gImLim i)).toLp _, v⟫_ℝ)
      rw [toLp_coeFn_eq_t]
      exact h.congr fun k => rfl)
    hweak_y_eq

end

end SSZ.M1

#print axioms SSZ.M1.bounded_tight_quartic_global_min
