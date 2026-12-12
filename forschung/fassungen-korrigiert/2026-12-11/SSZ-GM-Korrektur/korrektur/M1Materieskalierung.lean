import korrektur.M1Defekt
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def scaleReal (a : ℝ) (f : RealProfile) : RealProfile where
  f := fun x => a * f.f x
  grad := fun i x => a * f.grad i x
  fL2 := f.fL2.const_mul a
  gradL2 i := (f.gradL2 i).const_mul a
  weak := by
    intro i φ hφ hc
    simp only [mul_assoc, integral_const_mul, f.weak i φ hφ hc, mul_neg]

def scaleMatter (t : ℝ) (f : MatterProfile) : MatterProfile :=
  ⟨scaleReal (Real.sqrt t) f.re, scaleReal (Real.sqrt t) f.im⟩

theorem scale_density {t : ℝ} (ht : 0 ≤ t) (f : MatterProfile) :
    density (scaleMatter t f) = fun x => t * density f x := by
  funext x
  simp only [density,scaleMatter,scaleReal,mul_pow,Real.sq_sqrt ht,mul_add]

theorem scale_gradient {t : ℝ} (ht : 0 ≤ t) (f : MatterProfile) :
    matterGradientSq (scaleMatter t f) = fun x => t * matterGradientSq f x := by
  funext x
  simp only [matterGradientSq,scaleMatter,scaleReal,mul_pow,Real.sq_sqrt ht,mul_add,Finset.mul_sum]

theorem potential_defect (p : Parameters) (t r : ℝ) :
    t*potential p r - potential p (t*r) = p.lam/p.b * logDefect t (p.b*r) := by
  unfold potential SSZPaper.saturatingPotential logDefect
  rw [show p.b*(t*r)=t*(p.b*r) by ring]
  ring

theorem potential_scale_le (p : Parameters) {t r : ℝ} (ht : 1 < t) (hr : 0 ≤ r) :
    potential p (t*r) ≤ t*potential p r := by
  rw [← sub_nonneg, potential_defect]
  apply mul_nonneg (div_nonneg p.lamPos.le p.bPos.le)
  rcases hr.eq_or_lt with h|h
  · simp [← h,logDefect]
  · exact (logDefect_pos ht (mul_pos p.bPos h)).le

theorem potential_meas (p : Parameters) (f : MatterProfile) :
    AEStronglyMeasurable (fun x => potential p (density f x)) volume := by
  have hd : AEMeasurable (density f) volume :=
    (f.re.fL2.aestronglyMeasurable.aemeasurable.pow_const 2).add
      (f.im.fL2.aestronglyMeasurable.aemeasurable.pow_const 2)
  have hm : Measurable (potential p) := by
    unfold potential SSZPaper.saturatingPotential
    fun_prop
  exact (hm.comp_aemeasurable hd).aestronglyMeasurable

theorem scale_weightedNorm {t : ℝ} (ht : 0 ≤ t) (f : MatterProfile) (y : SegmentProfile) :
    weightedNorm (scaleMatter t f) y = t * weightedNorm f y := by
  rw [weightedNorm,scale_density ht]
  simp only [mul_left_comm (Real.exp _) t, integral_const_mul, weightedNorm]

theorem scale_admissible (p : Parameters) {t : ℝ} (ht : 1 < t) (u : QuarticDomain p) :
    QuarticAdmissible p (scaleMatter t u.1.1) u.1.2 := by
  let f := u.1.1
  let y := u.1.2
  have ht0 : 0 < t := by linarith
  obtain ⟨⟨⟨hn,hd,hg,hp⟩,hj,hi,hv,hy⟩,hw⟩ := u.2
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,hy⟩,hw⟩
  · rw [normSq,scale_density ht0.le,integral_const_mul]; exact mul_pos ht0 hn
  · rw [scale_density ht0.le]; exact hd.const_mul _
  · rw [scale_gradient ht0.le]; exact hg.const_mul _
  · apply (hp.const_mul t).mono_nonneg (potential_meas p _)
    · exact Eventually.of_forall fun x => concrete_potential_nonnegative p _ (density_nonnegative _ x)
    · rw [scale_density ht0.le]
      exact Eventually.of_forall fun x => potential_scale_le p ht (density_nonnegative _ x)
  · rw [scale_weightedNorm ht0.le]; exact mul_pos ht0 hj
  · rw [scale_density ht0.le]
    simp only [mul_left_comm (Real.exp _) t]
    exact hi.const_mul _
  · have hm : AEStronglyMeasurable (fun x => Real.exp (-2*y.y x)) volume :=
      (Real.continuous_exp.comp_aestronglyMeasurable (y.yL6.aestronglyMeasurable.const_mul _))
    apply (hv.const_mul t).mono_nonneg (hm.mul (potential_meas p _))
    · exact Eventually.of_forall (weighted_integrand_nonnegative p _ _)
    · rw [scale_density ht0.le]
      filter_upwards with x
      rw [mul_left_comm t]
      exact mul_le_mul_of_nonneg_left (potential_scale_le p ht (density_nonnegative _ _)) (Real.exp_pos _).le

def scaled (p : Parameters) {t : ℝ} (ht : 1 < t) (u : QuarticDomain p) : QuarticDomain p :=
  ⟨(scaleMatter t u.1.1,u.1.2),scale_admissible p ht u⟩

def defectDensity (p : Parameters) (t : ℝ) (u : QuarticDomain p) (x : Space) :=
  Real.exp (-2*u.1.2.y x) * (p.lam/p.b * logDefect t (p.b*density u.1.1 x))

theorem defect_decomposition (p : Parameters) {t : ℝ} (ht : 1 < t) (u : QuarticDomain p) :
    defectDensity p t u = fun x =>
      t*(Real.exp (-2*u.1.2.y x)*potential p (density u.1.1 x)) -
      Real.exp (-2*u.1.2.y x)*potential p (density (scaleMatter t u.1.1) x) := by
  funext x
  rw [defectDensity, ← potential_defect, scale_density (by linarith : 0 ≤ t)]
  ring

theorem defect_integrable (p : Parameters) {t : ℝ} (ht : 1 < t) (u : QuarticDomain p) :
    Integrable (defectDensity p t u) := by
  rw [defect_decomposition p ht u]
  exact (u.2.1.2.2.2.1.const_mul _).sub (scale_admissible p ht u).1.2.2.2.1

theorem defect_nonneg (p : Parameters) {t : ℝ} (ht : 1 < t) (u : QuarticDomain p) (x : Space) :
    0 ≤ defectDensity p t u x := by
  rw [defectDensity, ← potential_defect]
  exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (potential_scale_le p ht (density_nonnegative _ _)))

theorem exact_scaling_gap (p : Parameters) {t : ℝ} (ht : 1 < t) (Q : ℝ) (u : QuarticDomain p) :
    t * quarticFunctional p Q u - quarticFunctional p (t*Q) (scaled p ht u) =
    (t-1)*(W2 p u.1.2 + W4 p u.1.2) + ∫ x, defectDensity p t u x := by
  have ht0 : 0 < t := by linarith
  have hJ := u.2.1.2.1
  rw [defect_decomposition p ht, integral_sub (u.2.1.2.2.2.1.const_mul t)
    (scale_admissible p ht u).1.2.2.2.1,integral_const_mul]
  have hT : matterT (scaleMatter t u.1.1) = t*matterT u.1.1 := by
    rw [matterT,scale_gradient ht0.le,integral_const_mul]; rfl
  change t*quarticEnergy p Q u.1.1 u.1.2 -
    quarticEnergy p (t*Q) (scaleMatter t u.1.1) u.1.2 = _
  unfold quarticEnergy gravityEnergy weightedV
  rw [hT,scale_weightedNorm ht0.le]
  field_simp
  ring

end SSZ.M1
#print axioms SSZ.M1.scale_density
#print axioms SSZ.M1.scale_gradient
#print axioms SSZ.M1.potential_defect
#print axioms SSZ.M1.potential_scale_le
#print axioms SSZ.M1.potential_meas
#print axioms SSZ.M1.scale_weightedNorm
#print axioms SSZ.M1.scale_admissible
#print axioms SSZ.M1.defect_decomposition
#print axioms SSZ.M1.defect_integrable
#print axioms SSZ.M1.defect_nonneg
#print axioms SSZ.M1.exact_scaling_gap
