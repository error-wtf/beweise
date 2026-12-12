import korrektur.M1FreieGrenze
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def mix {p : Parameters} (s : QuarticDomain p) (x : Space) :=
  |s.1.2.y x| * density s.1.1 x

def rho2 {p : Parameters} (s : QuarticDomain p) (x : Space) := density s.1.1 x ^ 2

theorem mix_integral {p : Parameters} (s : QuarticDomain p)
    (hi : Integrable (shellData s)) (hr : Integrable (rho2 s)) {a : ℝ} (ha : 0 < a) :
    Integrable (mix s) ∧ (∫ x, mix s x) ≤ a*(∫ x, shellData s x) + (1/a^5)*(∫ x, rho2 s x) := by
  have H := (hi.const_mul a).add (hr.const_mul (1/a^5))
  have h (x : Space) : mix s x ≤ a*shellData s x + 1/a^5*rho2 s x := by
    refine (mixed_young ha (density_nonnegative s.1.1 x) (s.1.2.y x)).trans
      (add_le_add (mul_le_mul_of_nonneg_left ?_ ha.le) le_rfl)
    have hT : 0 ≤ matterGradientSq s.1.1 x := by unfold matterGradientSq; positivity
    unfold shellData
    linarith [fieldGradient_nonnegative s.1.2 x,sq_nonneg (fieldGradientSq s.1.2 x)]
  have hm : Integrable (mix s) := H.mono_nonneg
    ((continuous_abs.comp_aestronglyMeasurable s.1.2.yL6.aestronglyMeasurable).mul s.2.1.1.2.1.aestronglyMeasurable)
    (Eventually.of_forall fun x => mul_nonneg (abs_nonneg _) (density_nonnegative _ _))
    (Eventually.of_forall h)
  refine ⟨hm,?_⟩
  rw [← integral_const_mul,← integral_const_mul (1/a^5),← integral_add (hi.const_mul _) (hr.const_mul _)]
  exact integral_mono hm H h

theorem mix_errors (p : Parameters) (s : QuarticDomain p)
    (hy : SafeField s.1.2) (hm : Integrable (mix s)) (hr : Integrable (rho2 s)) :
    |massJ s - normSq s.1.1| ≤ 1024*(∫ x, mix s x) ∧
    Integrable (gain p s) ∧ (∫ x, gain p s x) ≤ 16*p.lam*p.b*(∫ x, rho2 s x) ∧
    p.m^2*massJ s ≤ weightedV p s.1.1 s.1.2 + (∫ x, gain p s x) +
      (512*p.m^2)*(∫ x, mix s x) := by
  have hj : Integrable (jSite s) := s.2.1.2.2.1
  have hd := s.2.1.1.2.1
  constructor
  · change |(∫ x, jSite s x)-(∫ x, density s.1.1 x)| ≤ _
    rw [← integral_sub hj hd,← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono_ae (hj.sub hd).abs (hm.const_mul _) ?_)
    filter_upwards [hy] with x hx
    change |Real.exp (-4*s.1.2.y x)*density s.1.1 x-density s.1.1 x| ≤ 1024*mix s x
    rw [← sub_one_mul,abs_mul,abs_of_nonneg (density_nonnegative _ _),mix,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (exp_weight_errors hx.1).1 (density_nonnegative _ _)
  have hg : Integrable (gain p s) ∧ (∫ x, gain p s x) ≤ 16*p.lam*p.b*(∫ x, rho2 s x) := by
    refine integral_le_const_mul_of_ae_le _ _ _ ?_ hr (Eventually.of_forall (gain_nn p s)) ?_
    · unfold gain
      exact (Real.continuous_exp.comp_aestronglyMeasurable
        (s.1.2.yL6.aestronglyMeasurable.const_mul (-2 : ℝ))).mul
        ((aestronglyMeasurable_const.mul hd.aestronglyMeasurable).sub
          s.2.1.1.2.2.2.aestronglyMeasurable)
    · filter_upwards [hy] with x hx
      have hh := mul_le_mul (exp_weight_errors hx.1).2.2 (gain_quadratic p (density_nonnegative s.1.1 x))
        (sub_nonneg.mpr (concrete_potential_upper p _ (density_nonnegative _ _))) (by norm_num)
      unfold gain rho2
      linarith only [hh]
  refine ⟨hg.1,hg.2,?_⟩
  have hv := s.2.1.2.2.2.1
  change p.m^2*(∫ x, jSite s x) ≤ _
  rw [weightedV,← integral_const_mul,← integral_const_mul (512*p.m^2),← integral_add hv hg.1,
    ← integral_add (by exact hv.add hg.1) (hm.const_mul _)]
  refine integral_mono_ae (hj.const_mul _) ((hv.add hg.1).add (hm.const_mul _)) ?_
  filter_upwards [hy] with x hx
  simp only [jSite,gain,mix]
  linarith only [mul_le_mul_of_nonneg_right (exp_weight_errors hx.1).2.1
    (mul_nonneg (sq_nonneg p.m) (density_nonnegative s.1.1 x))]

end SSZ.M1
#print axioms SSZ.M1.mix_integral
#print axioms SSZ.M1.mix_errors
