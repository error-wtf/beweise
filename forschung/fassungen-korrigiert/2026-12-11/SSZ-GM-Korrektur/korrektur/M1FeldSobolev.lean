import korrektur.M1Feldring
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace SSZ.M1


theorem collar_grad (R : ℝ) (hr : 0 < R) (u : Space → ℝ) (x : Space) (i : Fin 3) :
    ‖u x‖ * ‖fderiv ℝ (cut 0 R) x (Pi.single i 1)‖ ≤ 5 * collar u R x := by
  by_cases hx : x ∈ Ring R
  · rw [collar,indicator_of_mem hx]
    have H := Finset.single_le_sum (f := fun j => (gradCut 0 R x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have h := Real.sqrt_le_sqrt H
    rw [Real.sqrt_sq_eq_abs] at h
    have hh := h.trans (emag_gradCut_le 0 hr x)
    have hm : 3*Real.sqrt 2/R ≤ 5*R⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]) hr.le
    rw [Real.norm_eq_abs (fderiv ℝ (cut 0 R) x (Pi.single i 1))]
    exact (mul_le_mul_of_nonneg_left (hh.trans hm) (norm_nonneg _)).trans (le_of_eq (by ring))
  · have hh : fderiv ℝ (cut 0 R) x (Pi.single i 1) = 0 := by
      by_cases h : x ∈ EuBall 0 R
      · exact gradCut_eq_zero_of_mem 0 hr h i
      · have hk : (2*R)^2 ≤ Esq (x-0) := le_of_not_gt fun k => hx ⟨k,h⟩
        exact gradCut_eq_zero_of_two_le 0 hr (by nlinarith) i
    simp [hh,collar,hx]

theorem field_smooth_grad (f : SegmentProfile) (n : ℕ) (x : Space) (i : Fin 3) :
    fderiv ℝ (smoothAt n f.y) x (Pi.single i 1) = smoothAt n (f.grad i) x :=
  fderiv_moll_eq f n x i

theorem field_smooth_C1 (f : SegmentProfile) (n : ℕ) : ContDiff ℝ 1 (smoothAt n f.y) := by
  apply coord_C1
  · exact fun x => (hasFDerivAt_moll (kern_smooth n) (kern_compact n)
      (f.yL6.locallyIntegrable (by norm_num)) x).1.differentiableAt
  · intro i
    simp only [field_smooth_grad]
    exact continuous_moll (kern_smooth n) (kern_compact n) ((f.gradL2 i).locallyIntegrable (by norm_num))

def fieldH (f : SegmentProfile) (n : ℕ) (R : ℝ) := cut 0 R * smoothAt n f.y

theorem fieldH_C1 (f : SegmentProfile) (n : ℕ) (R : ℝ) : ContDiff ℝ 1 (fieldH f n R) :=
  (coord_C1 (differentiable_cut 0 _) (continuous_partial_cut 0 _)).mul (field_smooth_C1 f n)

theorem fieldH_bound (f : SegmentProfile) (n : ℕ) (R : ℝ) (hR : 0 < R) (x : Space) :
    ‖fderiv ℝ (fieldH f n R) x‖ ≤
      5 * (∑ i : Fin 3, (‖smoothAt n (f.grad i) x‖ + collar (smoothAt n f.y) R x)) := by

  have hcut : ‖cut 0 R x‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_of_nonneg (cut_nonneg ..)]; exact cut_le_one ..
  let L := fderiv ℝ (fieldH f n R) x
  have hco (i : Fin 3) : ‖L (Pi.single i 1)‖ ≤ 5 * (‖smoothAt n (f.grad i) x‖ + collar (smoothAt n f.y) R x) := by
    have h := (differentiable_cut 0 R x).hasFDerivAt.mul
      ((field_smooth_C1 f n).differentiable (by simp) x).hasFDerivAt
    change ‖fderiv ℝ (cut 0 R * smoothAt n f.y) x (Pi.single i 1)‖ ≤ _
    rw [h.fderiv,add_apply,smul_apply,
      smul_apply,field_smooth_grad,smul_eq_mul,smul_eq_mul]
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    have hm := collar_grad R hR (smoothAt n f.y) x i
    have hh : 0 ≤ collar (smoothAt n f.y) R x :=
      indicator_nonneg (fun _ _ => by positivity) x
    linarith only [hm,mul_le_mul_of_nonneg_right hcut (norm_nonneg (smoothAt n (f.grad i) x)),
      norm_nonneg (smoothAt n (f.grad i) x)]
  have hnon : 0 ≤ collar (smoothAt n f.y) R x := indicator_nonneg (fun _ _ => by positivity) x
  apply L.opNorm_le_bound (by positivity)
  intro v
  conv => lhs; rw [coord_rep L,clm_projSum_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul (hco i) (norm_le_pi_norm v i) (norm_nonneg _) (by positivity)


theorem fieldH_L6 (f : SegmentProfile) {B : ℝ} (hb : 0 ≤ B)
    (hb1 : 132 ≤ B) (hg : ∀ i, (∫ x, (f.grad i x)^2) ≤ B)
    (n : ℕ) (R : ℝ) (hR : 0 < R)
    (hu : eLpNorm (collar (smoothAt n f.y) R) 2 volume ≤ ENNReal.ofReal 132) :
    eLpNorm (fieldH f n R) 6 volume ≤ sobBound B := by
  have hc := fieldH_C1 f n R
  have hs : HasCompactSupport (fieldH f n R) :=
    (cut_hasCompactSupport 0 hR).mul_right
  have H := eLpNorm_le_eLpNorm_fderiv_of_eq volume hc hs (p := 2) (p' := 6)
    (by norm_num) (by rw [finrank_space]; decide) (by rw [finrank_space]; norm_num)
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat] at H
  apply H.trans
  apply mul_le_mul_right
  let A := fun i : Fin 3 => fun x => ‖smoothAt n (f.grad i) x‖
  let U := collar (smoothAt n f.y) R
  have hU (x : Space) : 0 ≤ U x := indicator_nonneg (fun _ _ => by positivity) x
  have hm := (contDiff_one_iff_fderiv.mp hc).2.aestronglyMeasurable (μ := volume)
  have he : ∀ᵐ x ∂volume, ‖fderiv ℝ (fieldH f n R) x‖ ≤ 5 * ‖(∑ i, (A i + U)) x‖ := by
    filter_upwards with x
    rw [Finset.sum_apply,Real.norm_eq_abs,abs_of_nonneg (by unfold A; simp only [Pi.add_apply]; have := hU x; positivity)]
    exact fieldH_bound f n R hR x
  apply (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm he 2).trans
  apply mul_le_mul_right
  apply (eLpNorm_sum_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
  apply Finset.sum_le_sum
  intro i _
  apply (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
  unfold A U smoothAt
  rw [eLpNorm_norm _ (memLp_two_moll n (f.gradL2 i)).aestronglyMeasurable]
  exact add_le_add (smoothAt_L2 (f.gradL2 i) hb (hg i) n)
    (hu.trans (ENNReal.ofReal_le_ofReal (by linarith)))

end SSZ.M1
#print axioms SSZ.M1.collar_grad
#print axioms SSZ.M1.field_smooth_grad
#print axioms SSZ.M1.field_smooth_C1
#print axioms SSZ.M1.fieldH_C1
#print axioms SSZ.M1.fieldH_bound
#print axioms SSZ.M1.fieldH_L6
