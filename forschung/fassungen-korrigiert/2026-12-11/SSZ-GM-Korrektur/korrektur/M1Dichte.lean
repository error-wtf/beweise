import korrektur.M1H1
import korrektur.M1Materieskalierung
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

theorem weight_two (z : ℝ) : Real.exp (-2*z) = 1/(Real.exp z)^2 := by
  rw [neg_mul, Real.exp_neg, one_div, pow_two, ← Real.exp_add, two_mul]

theorem density_cube_bound (p : Parameters) {E : ℝ} (hE : 0 ≤ E) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Q : ℝ) (u : QuarticDomain p), quarticFunctional p Q u ≤ E →
    (∀ᵐ x ∂volume, Real.exp (u.1.2.y x) ≤ 4) →
    Integrable (fun x => density u.1.1 x ^ 3) ∧ (∫ x, density u.1.1 x ^ 3) ≤ B := by
  let c := (mstar p)^2/16
  have hc : 0 < c := by have := mstar_positive p; unfold c; positivity
  let L := E + E/c
  have hl : 0 ≤ L := by unfold L; positivity
  refine ⟨8*(sobBound L ^ 6).toReal + 1, by positivity, ?_⟩
  intro Q u he hy
  let f := u.1.1
  let y := u.1.2
  have hr : Integrable (density f) := u.2.1.1.2.1
  have hJ : 0 < weightedNorm f y := u.2.1.2.1
  have hcQ : 0 ≤ Q^2/(4*weightedNorm f y) := by positivity
  change Q^2/(4*weightedNorm f y)+matterT f+weightedV p f y+W2 p y+W4 p y ≤ E at he
  have hv : c * normSq f ≤ weightedV p f y := by
    unfold normSq weightedV
    rw [← integral_const_mul]
    refine integral_mono_ae (hr.const_mul _) u.2.1.2.2.2.1 ?_
    filter_upwards [hy] with x hx
    have hw : 1/16 ≤ Real.exp (-2*y.y x) := by
      rw [weight_two]
      exact one_div_le_one_div_of_le (by positivity)
        ((pow_le_pow_left₀ (Real.exp_pos _).le hx 2).trans (by norm_num))
    unfold c
    rw [show (mstar p)^2/16*density f x = 1/16*((mstar p)^2*density f x) by ring]
    exact mul_le_mul hw (concrete_potential_lower p _ (density_nonnegative f x))
      (mul_nonneg (sq_nonneg _) (density_nonnegative _ _)) (Real.exp_pos _).le
  have hn : normSq f ≤ L := by
    refine le_trans ((le_div_iff₀ hc).mpr ?_ : normSq f ≤ E/c) (by unfold L; linarith)
    linarith [matterT_nonnegative f, W2_nonnegative p y, W4_nonnegative p y]
  have hg : matterT f ≤ L := by
    unfold L
    linarith [weightedV_nonnegative p f y, W2_nonnegative p y, W4_nonnegative p y,
      div_nonneg hE hc.le]
  have aux (g : RealProfile) (h : ∀ x, g.f x ^ 2 ≤ density f x)
      (k : ∀ i x, g.grad i x ^ 2 ≤ (f.re.grad i x)^2 + (f.im.grad i x)^2) :=
    realProfile_six g hl ((integral_mono g.fL2.integrable_sq hr h).trans hn)
      (fun i => (integral_mono (g.gradL2 i).integrable_sq u.2.1.1.2.2.1
        (fun x => (k i x).trans (Finset.single_le_sum
          (f := fun j => (f.re.grad j x)^2 + (f.im.grad j x)^2)
          (fun _ _ => by positivity) (Finset.mem_univ i)))).trans hg)
  obtain ⟨a,ha⟩ := aux f.re (fun x => le_add_of_nonneg_right (sq_nonneg _))
    (fun i x => le_add_of_nonneg_right (sq_nonneg _))
  obtain ⟨b,hb⟩ := aux f.im (fun x => le_add_of_nonneg_left (sq_nonneg _))
    (fun i x => le_add_of_nonneg_left (sq_nonneg _))
  have hi := integral_le_const_mul_of_ae_le (fun x => density f x ^ 3)
    (fun x => f.re.f x ^ 6 + f.im.f x ^ 6) 4 (hr.aestronglyMeasurable.pow 3)
    (a.add b) (Eventually.of_forall fun x => pow_nonneg (density_nonnegative _ _) _) (by
      apply Eventually.of_forall
      intro x
      unfold density
      linarith only [mul_nonneg (show 0 ≤ (f.re.f x)^2 + (f.im.f x)^2 by positivity)
        (sq_nonneg ((f.re.f x)^2 - (f.im.f x)^2))])
  refine ⟨hi.1,hi.2.trans ?_⟩
  rw [integral_add a b]
  linarith

theorem density_tail (f : MatterProfile) {R : ℝ} (hR : 0 < R)
    (hi : Integrable (fun x => density f x ^ 3)) :
    (∫ x in {x | R < density f x}, density f x) ≤ (1/R^2)*(∫ x, density f x ^ 3) := by
  rw [← integral_const_mul]
  refine le_trans (integral_mono_of_nonneg ?_ (hi.const_mul (1/R^2)).integrableOn ?_)
    (setIntegral_le_integral (hi.const_mul _) (Eventually.of_forall fun x =>
      mul_nonneg (by positivity) (pow_nonneg (density_nonnegative _ _) _)))
  · exact Eventually.of_forall fun x => density_nonnegative _ _
  · filter_upwards [ae_restrict_mem₀ (show NullMeasurableSet {x | R < density f x} volume from
      ((f.re.fL2.aestronglyMeasurable.pow 2).add
      (f.im.fL2.aestronglyMeasurable.pow 2)).aemeasurable.nullMeasurable measurableSet_Ioi)] with x hx
    change R < density f x at hx
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    simpa [pow_succ, mul_comm] using mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hR.le hx.le 2) (density_nonnegative f x)

end SSZ.M1
#print axioms SSZ.M1.weight_two
#print axioms SSZ.M1.density_cube_bound
#print axioms SSZ.M1.density_tail
