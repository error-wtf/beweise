import korrektur.M1Kleinfeld
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def gain (p : Parameters) (u : QuarticDomain p) (x : Space) :=
  Real.exp (-2*u.1.2.y x)*(p.m^2*density u.1.1 x - potential p (density u.1.1 x))

def coeff (p : Parameters) (t R : ℝ) := (1+t*(p.b*R))/(t*(t-1))

theorem gain_nn (p : Parameters) (u : QuarticDomain p) (x : Space) : 0 ≤ gain p u x :=
  mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (concrete_potential_upper p _
    (density_nonnegative _ _)))

theorem gain_bound (p : Parameters) {t R : ℝ} (ht : 1 < t) (hR : 0 < R)
    (u : QuarticDomain p) (x : Space) (hy : 1/4 ≤ Real.exp (u.1.2.y x)) :
    gain p u x ≤ coeff p t R * defectDensity p t u x + 16*p.lam/R^2*density u.1.1 x^3 := by
  let r := density u.1.1 x
  have hr : 0 ≤ r := density_nonnegative _ _
  have hb := p.bPos
  have hl := p.lamPos
  have ht0 : 0 < t := by linarith
  have ht1 := sub_pos.mpr ht
  by_cases h : r ≤ R
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (pow_nonneg hr _))
    have hg : p.m^2*r - potential p r = p.lam/p.b * logGain (p.b*r) := by
      unfold potential SSZPaper.saturatingPotential logGain
      field_simp
      ring
    have hc : logGain (p.b*r) ≤ coeff p t R * logDefect t (p.b*r) := by
      rw [coeff, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
      exact logGain_le_defect ht (by positivity) (mul_le_mul_of_nonneg_left h hb.le)
    unfold gain defectDensity
    rw [hg]
    convert mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc
      (div_nonneg hl.le hb.le)) (Real.exp_pos (-2*u.1.2.y x)).le using 1
    unfold r
    ring
  · refine le_add_of_nonneg_of_le (mul_nonneg (by unfold coeff; positivity) (defect_nonneg p ht u x)) ?_
    have hw : Real.exp (-2*u.1.2.y x) ≤ 16 := by
      rw [weight_two]
      exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (1/4)^2)
        (pow_le_pow_left₀ (by norm_num) hy 2)).trans (by norm_num)
    have hp := concrete_potential_lower p r hr
    rw [mstar_square] at hp
    calc
      gain p u x ≤ Real.exp (-2*u.1.2.y x)*(p.lam*r) :=
        mul_le_mul_of_nonneg_left (by linarith only [hp] : p.m^2*r - potential p r ≤ p.lam*r)
          (Real.exp_pos _).le
      _ ≤ 16*(p.lam*r) := mul_le_mul_of_nonneg_right hw (by positivity)
      _ ≤ 16*p.lam/R^2*r^3 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le (le_of_not_ge h) 2)
          (show 0 ≤ p.lam*r by positivity)]

theorem integrated_gain (p : Parameters) {t R : ℝ} (ht : 1 < t) (hR : 0 < R)
    (u : QuarticDomain p) (hy : ∀ᵐ x ∂volume, 1/4 ≤ Real.exp (u.1.2.y x))
    (hi : Integrable (fun x => density u.1.1 x ^ 3)) :
    Integrable (gain p u) ∧ (∫ x, gain p u x) ≤ coeff p t R * (∫ x, defectDensity p t u x) +
      16*p.lam/R^2*(∫ x, density u.1.1 x^3) := by
  have a := (defect_integrable p ht u).const_mul (coeff p t R)
  have b := hi.const_mul (16*p.lam/R^2)
  have hh := hy.mono fun x hx => gain_bound p ht hR u x hx
  have hm : AEStronglyMeasurable (gain p u) volume := by
    unfold gain
    exact (Real.continuous_exp.comp_aestronglyMeasurable (u.1.2.yL6.aestronglyMeasurable.const_mul (-2 : ℝ))).mul
      ((aestronglyMeasurable_const.mul u.2.1.1.2.1.aestronglyMeasurable).sub
        u.2.1.1.2.2.2.aestronglyMeasurable)
  have h := (a.add b).mono_nonneg hm (Eventually.of_forall (gain_nn p u)) hh
  refine ⟨h,?_⟩
  rw [← integral_const_mul, ← integral_const_mul (16*p.lam/R^2), ← integral_add a b]
  exact integral_mono_ae h (a.add b) hh

theorem gain_lower (p : Parameters) (Q : ℝ) {d : ℝ} (hd : 0 < d)
    (u : QuarticDomain p) (hy : ∀ᵐ x ∂volume, d ≤ Real.exp (u.1.2.y x))
    (hi : Integrable (gain p u)) :
    p.m*d*Q ≤ quarticFunctional p Q u + ∫ x, gain p u x := by
  let f := u.1.1
  let y := u.1.2
  have h : (p.m*d)^2*weightedNorm f y ≤ weightedV p f y + ∫ x, gain p u x := by
    rw [weightedNorm,weightedV,← integral_const_mul,← integral_add u.2.1.2.2.2.1 hi]
    refine integral_mono_ae (u.2.1.2.2.1.const_mul _) (u.2.1.2.2.2.1.add hi) ?_
    filter_upwards [hy] with x hx
    have hs : d^2 ≤ Real.exp (2*y.y x) := by
      rw [two_mul,Real.exp_add,← pow_two]
      exact pow_le_pow_left₀ hd.le hx _
    calc
      _ = Real.exp (-4*y.y x)*(d^2*(p.m^2*density f x)) := by ring
      _ ≤ Real.exp (-4*y.y x)*(Real.exp (2*y.y x)*(p.m^2*density f x)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs
          (mul_nonneg (sq_nonneg _) (density_nonnegative _ _))) (Real.exp_pos _).le
      _ = _ := by
        rw [← mul_assoc,← Real.exp_add,show -4*y.y x+2*y.y x = -2*y.y x by ring]
        unfold gain f y
        ring
  have hk := SSZPaper.charge_lower_bound Q (weightedNorm f y) (p.m*d) u.2.1.2.1
  unfold SSZPaper.chargeTerm at hk
  change _ ≤ Q^2/(4*weightedNorm f y)+matterT f+weightedV p f y+W2 p y+W4 p y+_
  linarith [matterT_nonnegative f,W2_nonnegative p y,W4_nonnegative p y]

end SSZ.M1
#print axioms SSZ.M1.gain_nn
#print axioms SSZ.M1.gain_bound
#print axioms SSZ.M1.integrated_gain
#print axioms SSZ.M1.gain_lower
