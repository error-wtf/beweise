import korrektur.M1Maske
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def SafeField (y : SegmentProfile) :=
  ∀ᵐ x ∂volume, 1/4 ≤ Real.exp (y.y x) ∧ Real.exp (y.y x) ≤ 4

theorem mask_safe (m : Mask) (y : SegmentProfile) (hy : SafeField y) : SafeField (maskedField m y) := by
  filter_upwards [hy] with x hx
  change 1/4 ≤ Real.exp (m.a x*y.y x) ∧ Real.exp (m.a x*y.y x) ≤ 4
  obtain ⟨ha,hb⟩ := m.bounds x
  rcases le_total 0 (y.y x) with h|h
  · exact ⟨by linarith [Real.one_le_exp_iff.mpr (mul_nonneg ha h)],
      (Real.exp_le_exp.mpr (mul_le_of_le_one_left h hb)).trans hx.2⟩
  · exact ⟨hx.1.trans (Real.exp_le_exp.mpr (by nlinarith)),
      by linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha h)]⟩

theorem mask_fourth (m : Mask) (y : SegmentProfile) (hy : SafeField y)
    (hi : Integrable (fun x => (fieldGradientSq y x)^2)) :
    Integrable (fun x => (fieldGradientSq (maskedField m y) x)^2) := by
  have H := (memLp_two_iff_integrable_sq (integrable_fieldGradientSq y).aestronglyMeasurable).mpr hi
  suffices hh : MemLp (fieldGradientSq (maskedField m y)) 2 volume from hh.integrable_sq
  unfold fieldGradientSq
  apply memLp_finsetSum
  intro i _
  have K := continuous_memLp_of_compact ((partial_cont m.smooth i).pow 2)
    (by simp only [pow_two]; exact (m.support i).mul_left) 2
  refine ((H.const_mul (2:ℝ)).add (K.const_mul (32:ℝ))).mono
    (((maskedField m y).gradL2 i).aestronglyMeasurable.pow 2) ?_
  filter_upwards [hy] with x hx
  have hu : Real.exp (-y.y x) ≤ 4 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hy2 : (y.y x)^2 ≤ 16 := by
    have a := Real.add_one_le_exp (y.y x)
    have b := Real.add_one_le_exp (-y.y x)
    nlinarith
  have h1 : (y.grad i x)^2 ≤ fieldGradientSq y x :=
    Finset.single_le_sum (f := fun j => (y.grad j x)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have he := product_square (m.bounds x).1 (m.bounds x).2 (le_refl |partialD m.a i x|)
    (y.grad i x) (y.y x)
  rw [sq_abs] at he
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),Real.norm_eq_abs]
  apply le_trans _ (le_abs_self _)
  change (m.a x*y.grad i x+partialD m.a i x*y.y x)^2 ≤
    2*fieldGradientSq y x+32*(partialD m.a i x)^2
  linarith only [h1,he,mul_le_mul_of_nonneg_left hy2 (sq_nonneg (partialD m.a i x))]

theorem safe_weight {y : SegmentProfile} (hy : SafeField y)
    {f : Space → ℝ} (hi : Integrable f) (hn : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : -4 ≤ a) (hb : a ≤ 4) :
    Integrable (fun x => Real.exp (a*y.y x)*f x) ∧
    (∫ x, Real.exp (a*y.y x)*f x) ≤ 256*∫ x, f x := by
  refine integral_le_const_mul_of_ae_le _ _ _
    ((Real.continuous_exp.comp_aestronglyMeasurable
      (y.yL6.aestronglyMeasurable.const_mul a)).mul hi.aestronglyMeasurable) hi
    (Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (hn _)) ?_
  filter_upwards [hy] with x hx
  apply mul_le_mul_of_nonneg_right _ (hn _)
  have h (z : ℝ) (hz : Real.exp z ≤ 4) : Real.exp (4*z) ≤ 256 := by
    rw [show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hz 4).trans (by norm_num)
  rcases le_total 0 (y.y x) with h0|h0
  · exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb h0)).trans (h _ hx.2)
  · apply le_trans (Real.exp_le_exp.mpr (show a*y.y x ≤ 4*(-y.y x) by nlinarith))
    apply h
    rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]
    linarith

theorem safe_admissible (p : Parameters) (f : MatterProfile) (y : SegmentProfile)
    (hy : SafeField y) (hi : Integrable (fun x => (fieldGradientSq y x)^2))
    (hj : 0 < weightedNorm f y) : QuarticAdmissible p f y := by
  have hd : Integrable (density f) := f.re.fL2.integrable_sq.add f.im.fL2.integrable_sq
  have ht : Integrable (matterGradientSq f) := integrable_finsetSum _ (fun i _ =>
    ((f.re.gradL2 i).integrable_sq.add (f.im.gradL2 i).integrable_sq))
  have hm : AEStronglyMeasurable (fun x => potential p (density f x)) volume := by
    have h := hd.aestronglyMeasurable
    unfold potential SSZPaper.saturatingPotential
    exact (h.const_mul _).add (((Real.measurable_log.comp_aemeasurable
      ((h.const_mul p.b).const_add 1).aemeasurable).aestronglyMeasurable).const_mul _)
  have hn := fun x => concrete_potential_nonnegative p _ (density_nonnegative f x)
  have hv := (hd.const_mul (p.m^2)).mono_nonneg hm (Eventually.of_forall hn)
    (Eventually.of_forall fun x => concrete_potential_upper p _ (density_nonnegative f x))
  have j := safe_weight hy hd (density_nonnegative f) (a := -4) le_rfl (by norm_num)
  have hp : 0 < normSq f := by
    change 0 < ∫ x, Real.exp (-4*y.y x)*density f x at hj
    unfold normSq
    linarith [j.2]
  exact ⟨⟨⟨hp,hd,ht,hv⟩,hj,j.1,(safe_weight hy hv hn (a := -2) (by norm_num)
    (by norm_num)).1,integrable_fieldGradientSq y⟩,
    (safe_weight hy hi (fun _ => sq_nonneg _) (a := 2) (by norm_num) (by norm_num)).1⟩

end SSZ.M1
#print axioms SSZ.M1.mask_safe
#print axioms SSZ.M1.mask_fourth
#print axioms SSZ.M1.safe_weight
#print axioms SSZ.M1.safe_admissible
