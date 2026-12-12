import korrektur.M1Materieskalierung
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace SSZ.M1

def smoothAt (n : ℕ) (f : Space → ℝ) := moll f ((kern n).normed volume)

theorem coord_rep (L : Space →L[ℝ] ℝ) :
    L = ∑ i : Fin 3, L (Pi.single i (1:ℝ)) • (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) := by
  ext v
  rw [clm_projSum_apply]
  have h : v = ∑ i, v i • (Pi.single i (1:ℝ) : Space) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply,mul_ite]
  conv => lhs; rw [h,map_sum]
  simp [mul_comm]

theorem coord_C1 {u : Space → ℝ} (hd : Differentiable ℝ u)
    (hc : ∀ i : Fin 3, Continuous fun x => fderiv ℝ u x (Pi.single i 1)) :
    ContDiff ℝ 1 u := by
  refine contDiff_one_iff_fderiv.mpr ⟨hd, ?_⟩
  have he : fderiv ℝ u = fun x => ∑ i : Fin 3, fderiv ℝ u x (Pi.single i (1:ℝ)) •
      (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) := funext fun _ => coord_rep _
  rw [he]
  exact continuous_finsetSum _ fun i _ => (hc i).smul continuous_const

theorem smoothAt_grad (f : RealProfile) (n : ℕ) (x : Space) (i : Fin 3) :
    fderiv ℝ (smoothAt n f.f) x (Pi.single i 1) = smoothAt n (f.grad i) x := by
  have hl := f.fL2.locallyIntegrable (by norm_num)
  unfold smoothAt
  rw [(hasFDerivAt_moll (kern_smooth n) (kern_compact n) hl x).1.fderiv]
  exact moll_weak_commute (kern_smooth n) (kern_compact n) hl f.weak x i

theorem smoothAt_C1 (f : RealProfile) (n : ℕ) : ContDiff ℝ 1 (smoothAt n f.f) := by
  apply coord_C1
  · exact fun x => (hasFDerivAt_moll (kern_smooth n) (kern_compact n)
      (f.fL2.locallyIntegrable (by norm_num)) x).1.differentiableAt
  · intro i
    simp only [smoothAt_grad]
    exact continuous_moll (kern_smooth n) (kern_compact n) ((f.gradL2 i).locallyIntegrable (by norm_num))

def compactH (f : RealProfile) (n : ℕ) := cut 0 (n+1) * smoothAt n f.f

theorem compactH_C1 (f : RealProfile) (n : ℕ) : ContDiff ℝ 1 (compactH f n) :=
  (coord_C1 (differentiable_cut 0 _) (continuous_partial_cut 0 _)).mul (smoothAt_C1 f n)

theorem compactH_bound (f : RealProfile) (n : ℕ) (x : Space) :
    ‖fderiv ℝ (compactH f n) x‖ ≤
      5 * (∑ i : Fin 3, (‖smoothAt n (f.grad i) x‖ + ‖smoothAt n f.f x‖)) := by
  let R : ℝ := n+1
  have hR : 0 < R := by unfold R; positivity
  have hcut : ‖cut 0 R x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (cut_nonneg ..)]; exact cut_le_one ..
  have hder (i : Fin 3) : ‖fderiv ℝ (cut 0 R) x (Pi.single i 1)‖ ≤ 5 := by
    have H := Finset.single_le_sum (f := fun j => (gradCut 0 R x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h := Real.sqrt_le_sqrt H
    rw [Real.sqrt_sq_eq_abs] at h
    rw [Real.norm_eq_abs]
    apply h.trans ((emag_gradCut_le 0 hR x).trans _)
    rw [div_le_iff₀ hR]
    unfold R
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Nat.cast_nonneg (α := ℝ) n]
  let L := fderiv ℝ (compactH f n) x
  have hco (i : Fin 3) : ‖L (Pi.single i 1)‖ ≤ 5 * (‖smoothAt n (f.grad i) x‖ + ‖smoothAt n f.f x‖) := by
    have h := (differentiable_cut 0 R x).hasFDerivAt.mul
      ((smoothAt_C1 f n).differentiable (by simp) x).hasFDerivAt
    change ‖fderiv ℝ (cut 0 R * smoothAt n f.f) x (Pi.single i 1)‖ ≤ _
    rw [h.fderiv,add_apply,smul_apply,
      smul_apply,smoothAt_grad,smul_eq_mul,smul_eq_mul]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    nlinarith [mul_le_mul_of_nonneg_right hcut (norm_nonneg (smoothAt n (f.grad i) x)),
      mul_le_mul_of_nonneg_left (hder i) (norm_nonneg (smoothAt n f.f x)),
      norm_nonneg (smoothAt n (f.grad i) x)]
  apply L.opNorm_le_bound (by positivity)
  intro v
  conv => lhs; rw [coord_rep L,clm_projSum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul (hco i) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)

theorem smoothAt_L2 {u : Space → ℝ} (hu : MemLp u 2 volume) {B : ℝ} (hb : 0 ≤ B)
    (h : (∫ x, (u x)^2) ≤ B) (n : ℕ) :
    eLpNorm (smoothAt n u) 2 volume ≤ ENNReal.ofReal (B+1) := by
  have H := integral_moll_sq_le (kern_smooth n) (kern_compact n)
      ((kern n).nonneg_normed) ((kern n).integral_normed) hu
  have h2 := eLpNorm_two_sq_gen (memLp_two_moll n hu).aestronglyMeasurable H.1
  have hh : eLpNorm (smoothAt n u) 2 volume ^ 2 ≤ ENNReal.ofReal (B+1)^2 := by
    unfold smoothAt
    rw [h2, ← ENNReal.ofReal_pow (by positivity)]
    exact ENNReal.ofReal_le_ofReal (H.2.trans (by nlinarith))
  have h3 := ENNReal.rpow_le_rpow hh (by norm_num : (0:ℝ) ≤ 1/2)
  simpa only [← ENNReal.rpow_natCast_mul, show ((2:ℕ):ℝ)*(1/2)=1 by norm_num, ENNReal.rpow_one] using h3

def sobBound (B : ℝ) : ℝ≥0∞ :=
  (SNormLESNormFDerivOfEqConst ℝ (volume : Measure Space) 2 : ℝ≥0∞) *
    (ENNReal.ofReal 5 * ∑ _i : Fin 3, (ENNReal.ofReal (B+1) + ENNReal.ofReal (B+1)))

theorem compactH_L6 (f : RealProfile) {B : ℝ} (hb : 0 ≤ B)
    (hf : (∫ x, (f.f x)^2) ≤ B) (hg : ∀ i, (∫ x, (f.grad i x)^2) ≤ B)
    (n : ℕ) : eLpNorm (compactH f n) 6 volume ≤ sobBound B := by
  have hc := compactH_C1 f n
  have hs : HasCompactSupport (compactH f n) :=
    (cut_hasCompactSupport 0 (show (0:ℝ) < n+1 by positivity)).mul_right
  have H := eLpNorm_le_eLpNorm_fderiv_of_eq volume hc hs (p := 2) (p' := 6)
    (by norm_num) (by rw [finrank_space]; decide) (by rw [finrank_space]; norm_num)
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at H
  apply H.trans
  apply mul_le_mul_right
  let A := fun i : Fin 3 => fun x => ‖smoothAt n (f.grad i) x‖
  let U := fun x => ‖smoothAt n f.f x‖
  have hm := (contDiff_one_iff_fderiv.mp hc).2.aestronglyMeasurable (μ := volume)
  have he : ∀ᵐ x ∂volume, ‖fderiv ℝ (compactH f n) x‖ ≤ 5 * ‖(∑ i, (A i + U)) x‖ := by
    filter_upwards with x
    rw [Finset.sum_apply,Real.norm_eq_abs,abs_of_nonneg (by unfold A U; simp only [Pi.add_apply]; positivity)]
    exact compactH_bound f n x
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm he 2).trans
  apply mul_le_mul_right
  apply (eLpNorm_sum_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
  apply Finset.sum_le_sum
  intro i _
  apply (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
  unfold A U smoothAt
  rw [eLpNorm_norm _ (memLp_two_moll n (f.gradL2 i)).aestronglyMeasurable,
    eLpNorm_norm _ (memLp_two_moll n f.fL2).aestronglyMeasurable]
  exact add_le_add (smoothAt_L2 (f.gradL2 i) hb (hg i) n) (smoothAt_L2 f.fL2 hb hf n)

theorem smoothAt_measure (f : RealProfile) :
    TendstoInMeasure volume (fun n => smoothAt n f.f) atTop f.f := by
  apply tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num)
  have h1 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp (tendsto_integral_sq_moll_sub f.fL2)
  have h2 := Tendsto.ennrpow_const ((1:ℝ)/2) h1
  simp only [Function.comp_def, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_pos (by norm_num : (0:ℝ)<1/2)] at h2
  apply h2.congr'
  filter_upwards with n
  have H := (memLp_two_moll n f.fL2).sub f.fL2
  have he := eLpNorm_two_sq_gen H.aestronglyMeasurable H.integrable_sq
  change (ENNReal.ofReal (∫ x, ((moll f.f ((kern n).normed volume) - f.f) x)^2)) ^ ((1:ℝ)/2) = _
  rw [← he, ← ENNReal.rpow_natCast_mul, show ((2:ℕ):ℝ)*(1/2)=1 by norm_num,ENNReal.rpow_one]
  rfl

theorem compactH_ae (f : RealProfile) :
    ∃ ns : ℕ → ℕ, ∀ᵐ x ∂volume, Tendsto (fun n => compactH f (ns n) x) atTop (𝓝 (f.f x)) := by
  obtain ⟨ns,hns,H⟩ := (smoothAt_measure f).exists_seq_tendsto_ae
  refine ⟨ns,?_⟩
  filter_upwards [H] with x hx
  apply hx.congr'
  obtain ⟨m,hm⟩ := exists_nat_gt (Esq (x - 0))
  filter_upwards [eventually_ge_atTop m] with n hn
  have hs : (m:ℝ) ≤ (ns n : ℝ) := by exact_mod_cast hn.trans (hns.id_le n)
  rw [compactH,Pi.mul_apply,cut_eq_one_of_le (by positivity) (by nlinarith),one_mul]

theorem lpSix_identity {u : Space → ℝ} (hu : AEStronglyMeasurable u volume) :
    eLpNorm u 6 volume ^ 6 = ∫⁻ x, ENNReal.ofReal ((u x)^6) := by
  have H := eLpNorm_nnreal_pow_eq_lintegral (p := 6) (by norm_num) hu
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at H
  have hp (a : ℝ≥0∞) : a ^ (6:ℝ) = a ^ (6:ℕ) := by
    exact_mod_cast ENNReal.rpow_natCast a 6
  simp only [hp] at H
  rw [H]
  apply lintegral_congr
  intro x
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),Real.norm_eq_abs]
  rw [Even.pow_abs (by decide : Even 6)]

theorem sobBound_finite (B : ℝ) : sobBound B ≠ ⊤ := by
  unfold sobBound
  rw [Fin.sum_univ_three]
  exact ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))

theorem realProfile_six (f : RealProfile) {B : ℝ} (hb : 0 ≤ B)
    (hf : (∫ x, (f.f x)^2) ≤ B) (hg : ∀ i, (∫ x, (f.grad i x)^2) ≤ B) :
    Integrable (fun x => (f.f x)^6) ∧ (∫ x, (f.f x)^6) ≤ (sobBound B ^ 6).toReal := by
  obtain ⟨ns,hns⟩ := compactH_ae f
  let F := fun (n : ℕ) (x : Space) => ENNReal.ofReal ((compactH f (ns n) x)^6)
  have hc n := (compactH_C1 f (ns n)).continuous
  have H : (∫⁻ x, ENNReal.ofReal ((f.f x)^6)) ≤ sobBound B ^ 6 := by
    calc
      _ = ∫⁻ x, liminf (fun n => F n x) atTop := by
        apply lintegral_congr_ae
        filter_upwards [hns] with x hx
        exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.pow 6)).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, F n x) atTop := lintegral_liminf_le
        (fun n => (ENNReal.continuous_ofReal.comp ((hc n).pow 6)).measurable)
      _ ≤ _ := by
        refine liminf_le_of_frequently_le ?_
        apply Eventually.frequently
        filter_upwards with n
        unfold F
        rw [← lpSix_identity (hc n).aestronglyMeasurable]
        exact pow_le_pow_left' (compactH_L6 f hb hf hg _) _
  have hfin : sobBound B ^ 6 ≠ ⊤ := ENNReal.pow_ne_top (sobBound_finite B)
  have hm : MemLp f.f 6 volume := by
    change eLpNorm f.f 6 volume < ⊤
    by_contra! h
    rw [← lpSix_identity f.fL2.aestronglyMeasurable, top_unique h] at H
    exact hfin (top_unique (by simpa using H))
  have hi := integrable_pow_six_of_memLp_six hm
  refine ⟨hi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x => Even.pow_nonneg (by decide : Even 6) _)] at H
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp H

end SSZ.M1
#print axioms SSZ.M1.coord_rep
#print axioms SSZ.M1.coord_C1
#print axioms SSZ.M1.smoothAt_grad
#print axioms SSZ.M1.smoothAt_C1
#print axioms SSZ.M1.compactH_C1
#print axioms SSZ.M1.compactH_bound
#print axioms SSZ.M1.smoothAt_L2
#print axioms SSZ.M1.compactH_L6
#print axioms SSZ.M1.smoothAt_measure
#print axioms SSZ.M1.compactH_ae
#print axioms SSZ.M1.lpSix_identity
#print axioms SSZ.M1.sobBound_finite
#print axioms SSZ.M1.realProfile_six
