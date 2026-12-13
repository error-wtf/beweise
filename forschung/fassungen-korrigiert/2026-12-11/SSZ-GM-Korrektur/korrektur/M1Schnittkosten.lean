import korrektur.M1Ladungsteilung
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def cTwo (p : Parameters) := 1/(8*Real.pi*p.G)
def cFour (p : Parameters) := p.ell^2/(8*Real.pi*p.G)

def site (p : Parameters) (u : QuarticDomain p) (x : Space) :=
  matterGradientSq u.1.1 x + Real.exp (-2*u.1.2.y x)*potential p (density u.1.1 x) +
  cTwo p*fieldGradientSq u.1.2 x +
  cFour p*(Real.exp (2*u.1.2.y x)*(fieldGradientSq u.1.2 x)^2)

theorem site_integral (p : Parameters) (u : QuarticDomain p) :
    Integrable (site p u) ∧ (∫ x, site p u x) = localPart p u := by
  have a := u.2.1.1.2.2.1
  have b := u.2.1.2.2.2.1
  have c := u.2.1.2.2.2.2.const_mul (cTwo p)
  have d := u.2.2.const_mul (cFour p)
  refine ⟨((a.add b).add c).add d,?_⟩
  unfold site
  rw [integral_add (by exact (a.add b).add c) d,integral_add (by exact a.add b) c,integral_add a b,
    integral_const_mul,integral_const_mul]
  unfold localPart matterT weightedV W2 W4 cTwo cFour
  ring

theorem site_nn (p : Parameters) (u : QuarticDomain p) (x : Space) : 0 ≤ site p u x := by
  have := p.GPos
  have h := fieldGradient_nonnegative u.1.2 x
  have hv := concrete_potential_nonnegative p _ (density_nonnegative u.1.1 x)
  unfold site cTwo cFour matterGradientSq
  positivity

structure CutAt (p : Parameters) (u v : QuarticDomain p) (x : Space) (r : ℝ) : Prop where
  product : ∃ (a : ℝ) (g : Fin 3 → ℝ), 0 ≤ a ∧ a ≤ 1 ∧ (∀ i, |g i| ≤ r) ∧
    density v.1.1 x = a^2*density u.1.1 x ∧ v.1.2.y x = a*u.1.2.y x ∧
    (∀ i, v.1.1.re.grad i x = a*u.1.1.re.grad i x + g i*u.1.1.re.f x) ∧
    (∀ i, v.1.1.im.grad i x = a*u.1.1.im.grad i x + g i*u.1.1.im.f x) ∧
    (∀ i, v.1.2.grad i x = a*u.1.2.grad i x + g i*u.1.2.y x)

theorem product_square {a g r : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hg : |g| ≤ r)
    (z w : ℝ) : (a*z+g*w)^2 ≤ 2*z^2+2*r^2*w^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hg 2
  rw [sq_abs] at h
  nlinarith only [sq_nonneg (a*z-g*w),mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha ha1 2) (sq_nonneg z),mul_le_mul_of_nonneg_right h (sq_nonneg w)]

def transitionCost {p : Parameters} (u : QuarticDomain p) (r : ℝ) (x : Space) :=
  matterGradientSq u.1.1 x + density u.1.1 x + fieldGradientSq u.1.2 x +
    (fieldGradientSq u.1.2 x)^2 + (r*u.1.2.y x)^2 + (r*u.1.2.y x)^4

def costFactor (p : Parameters) := 6 + 16*p.m^2 + 6*cTwo p + 1152*cFour p

theorem cut_site_bound (p : Parameters) (u v : QuarticDomain p) (x : Space) {r : ℝ}
    (hr1 : r ≤ 1) (hc : CutAt p u v x r)
    (hy : 1/4 ≤ Real.exp (u.1.2.y x) ∧ Real.exp (u.1.2.y x) ≤ 4) :
    site p v x ≤ costFactor p * transitionCost u r x := by
  obtain ⟨a,g,ha,ha1,hg,hd,he,hre,him,hf⟩ := hc.product
  have hm : matterGradientSq v.1.1 x ≤ 2*matterGradientSq u.1.1 x+6*density u.1.1 x := by
    have hh : matterGradientSq v.1.1 x ≤ ∑ i : Fin 3,
        (2*((u.1.1.re.grad i x)^2+(u.1.1.im.grad i x)^2)+2*density u.1.1 x) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hre,him,density]
      linarith only [product_square ha ha1 ((hg i).trans hr1) (u.1.1.re.grad i x) (u.1.1.re.f x),
        product_square ha ha1 ((hg i).trans hr1) (u.1.1.im.grad i x) (u.1.1.im.f x)]
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const] at hh
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    unfold matterGradientSq at *
    linarith
  have hz : fieldGradientSq v.1.2 x ≤ 2*fieldGradientSq u.1.2 x+6*(r*u.1.2.y x)^2 := by
    have hh : fieldGradientSq v.1.2 x ≤ ∑ i : Fin 3,
        (2*(u.1.2.grad i x)^2+2*r^2*(u.1.2.y x)^2) := by
      apply Finset.sum_le_sum
      intro i _
      rw [hf]
      exact product_square ha ha1 (hg i) _ _
    rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const] at hh
    simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    unfold fieldGradientSq at *
    linarith
  have hyl : 1/4 ≤ Real.exp (v.1.2.y x) ∧ Real.exp (v.1.2.y x) ≤ 4 := by
    rw [he]
    rcases le_total 0 (u.1.2.y x) with h|h
    · exact ⟨by linarith [Real.one_le_exp_iff.mpr (mul_nonneg ha h)],
        (Real.exp_le_exp.mpr (mul_le_of_le_one_left h ha1)).trans hy.2⟩
    · exact ⟨hy.1.trans (Real.exp_le_exp.mpr (by nlinarith)),
        by linarith [Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ha h)]⟩
  have hw : Real.exp (-2*v.1.2.y x) ≤ 16 := by
    rw [weight_two]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (1/4)^2)
      (pow_le_pow_left₀ (by norm_num) hyl.1 2)).trans (by norm_num)
  have h4 : Real.exp (2*v.1.2.y x) ≤ 16 := by
    rw [two_mul,Real.exp_add,← pow_two]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hyl.2 2).trans (by norm_num)
  have hρ := density_nonnegative u.1.1 x
  have hT : 0 ≤ matterGradientSq u.1.1 x := by unfold matterGradientSq; positivity
  have hF := fieldGradient_nonnegative u.1.2 x
  have hV := fieldGradient_nonnegative v.1.2 x
  have hg2 := p.GPos
  have h2 : 0 ≤ cTwo p := by unfold cTwo; positivity
  have hq : 0 ≤ cFour p := by unfold cFour; positivity
  have hρv : density v.1.1 x ≤ density u.1.1 x := by
    rw [hd]; exact mul_le_of_le_one_left hρ (by nlinarith)
  have hq4 : (fieldGradientSq v.1.2 x)^2 ≤ 72*transitionCost u r x := by
    unfold transitionCost
    nlinarith only [pow_le_pow_left₀ hV hz 2,
      sq_nonneg (2*fieldGradientSq u.1.2 x - 6*(r*u.1.2.y x)^2),hρ,hT,hF,
      sq_nonneg (fieldGradientSq u.1.2 x),sq_nonneg (r*u.1.2.y x)]
  unfold site costFactor
  rw [add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · unfold transitionCost
    linarith [sq_nonneg (fieldGradientSq u.1.2 x),sq_nonneg (r*u.1.2.y x),
      Even.pow_nonneg (by decide : Even 4) (r*u.1.2.y x)]
  · rw [mul_assoc]
    refine mul_le_mul hw ((concrete_potential_upper p _ (density_nonnegative _ _)).trans
      (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) (concrete_potential_nonnegative p _
      (density_nonnegative _ _)) (by norm_num)
    unfold transitionCost
    linarith [sq_nonneg (fieldGradientSq u.1.2 x),sq_nonneg (r*u.1.2.y x),
      Even.pow_nonneg (by decide : Even 4) (r*u.1.2.y x)]
  · rw [mul_comm 6 (cTwo p),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ h2
    unfold transitionCost
    linarith [sq_nonneg (fieldGradientSq u.1.2 x),Even.pow_nonneg (by decide : Even 4) (r*u.1.2.y x)]
  · rw [mul_comm 1152 (cFour p),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hq
    linarith only [mul_le_mul_of_nonneg_right h4 (sq_nonneg (fieldGradientSq v.1.2 x)),hq4]

end SSZ.M1
#print axioms SSZ.M1.site_integral
#print axioms SSZ.M1.site_nn
#print axioms SSZ.M1.product_square
#print axioms SSZ.M1.cut_site_bound
