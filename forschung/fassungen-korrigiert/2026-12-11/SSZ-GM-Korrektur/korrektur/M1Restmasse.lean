import korrektur.M1Feldnorm
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def restK (p : Parameters) := 1 + 256 + 1/cTwo p + 16/cFour p

theorem site_dominates (p : Parameters) (s : QuarticDomain p) (x : Space)
    (hy : 1/4 ≤ Real.exp (s.1.2.y x) ∧ Real.exp (s.1.2.y x) ≤ 4) :
    shellData s x ≤ restK p * (site p s x + jSite s x) + (s.1.2.y x)^6 := by
  let y := s.1.2
  let f := s.1.1
  let F := fieldGradientSq y x
  let A := site p s x+jSite s x
  have ht : 0 ≤ matterGradientSq f x := by unfold matterGradientSq; positivity
  have hd := density_nonnegative f x
  have hf : 0 ≤ F := fieldGradient_nonnegative y x
  have hV := mul_nonneg (Real.exp_pos (-2*y.y x)).le (concrete_potential_nonnegative p _ hd)
  have he : 1 ≤ 16*Real.exp (2*y.y x) := by
    rw [two_mul,Real.exp_add]; nlinarith [hy.1]
  have hw : 1/256 ≤ Real.exp (-4*y.y x) := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, show (4:ℝ)*y.y x = ↑(4:ℕ)*y.y x by norm_num,
      Real.exp_nat_mul]
    exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_left₀ (Real.exp_pos _).le hy.2 4).trans (by norm_num))
  have hg := p.GPos
  have hl := p.ellPos
  have hc : 0 < cTwo p := by unfold cTwo; positivity
  have hq : 0 < cFour p := by unfold cFour; positivity
  have hn := mul_nonneg hc.le hf
  have hm := mul_nonneg hq.le (mul_nonneg (Real.exp_pos (2*y.y x)).le (sq_nonneg F))
  have hj : 0 ≤ jSite s x := mul_nonneg (Real.exp_pos _).le hd
  have hA : A = matterGradientSq f x + Real.exp (-2*y.y x)*potential p (density f x) +
      cTwo p*F + cFour p*(Real.exp (2*y.y x)*F^2)+jSite s x := rfl
  have h1 : matterGradientSq f x ≤ A := by linarith
  have h2 : density f x ≤ 256*A := by
    have hh : 1/256*density f x ≤ jSite s x := mul_le_mul_of_nonneg_right hw hd
    linarith
  have h3 : F ≤ (1/cTwo p)*A := by rw [one_div,inv_mul_eq_div,le_div_iff₀ hc]; linarith
  have h4 : F^2 ≤ (16/cFour p)*A := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hq]
    linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right he (sq_nonneg F)) hq.le]
  change matterGradientSq f x + density f x + F + F^2 + _ ≤ restK p * A + _
  unfold restK
  linarith only [h1,h2,h3,h4]

theorem rest_gradient (p : Parameters) (s : QuarticDomain p) (m : Mask)
    {D S : Set Space} {r : ℝ} (h : ∀ᵐ x ∂volume,
      (x ∉ D → FlatMask m x 0) ∧ (x ∈ D → x ∉ S → FlatMask m x 1) ∧
      (x ∈ S → ∀ i, |partialD m.a i x| ≤ r)) :
    ∀ᵐ x ∂volume, fieldGradientSq (maskedField m s.1.2) x ≤
      D.indicator (fieldGradientSq s.1.2) x + 6*shellError s S r x ∧
      D.indicator (fun z => s.1.2.y z ^ 6) x ≤
        (maskedField m s.1.2).y x ^ 6 + shellError s S r x := by
  filter_upwards [h] with x hx
  have hn : 0 ≤ shellError s S r x :=
    indicator_nonneg (fun z _ => add_nonneg (shell_positive s z).1 (by positivity)) x
  by_cases hD : x ∈ D
  · rw [indicator_of_mem hD,indicator_of_mem hD]
    by_cases hS : x ∈ S
    · have hG := fieldGradient_nonnegative s.1.2 x
      have h1 : (s.1.2.y x)^6 ≤ shellError s S r x := by
        rw [shellError, indicator_of_mem hS]
        exact (shell_positive s x).2.trans (le_add_of_nonneg_right (by positivity))
      refine ⟨?_,h1.trans (le_add_of_nonneg_left (by positivity))⟩
      have hh : fieldGradientSq (maskedField m s.1.2) x ≤ ∑ i : Fin 3,
          (2*(s.1.2.grad i x)^2+2*r^2*(s.1.2.y x)^2) := by
        apply Finset.sum_le_sum
        intro i _
        exact product_square (m.bounds x).1 (m.bounds x).2 (hx.2.2 hS i) _ _
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const] at hh
      simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
      have ht : 0 ≤ matterGradientSq s.1.1 x := by unfold matterGradientSq; positivity
      have hd := density_nonnegative s.1.1 x
      rw [shellError,indicator_of_mem hS]
      unfold shellData
      have hf := sq_nonneg (fieldGradientSq s.1.2 x)
      unfold fieldGradientSq at hh hG hf ⊢
      linarith only [hh,hG,ht,hd,hf,Even.pow_nonneg (by decide : Even 6) (s.1.2.y x),
        Even.pow_nonneg (by decide : Even 4) (r*s.1.2.y x)]
    · obtain ⟨a,b⟩ := hx.2.1 hD hS
      simp [maskedField,fieldGradientSq,a,b,shellError,hS]
  · obtain ⟨a,b⟩ := hx.1 hD
    simp [maskedField,fieldGradientSq,a,b,hD,hn]

end SSZ.M1
#print axioms SSZ.M1.site_dominates
#print axioms SSZ.M1.rest_gradient
