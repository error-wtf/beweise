import korrektur.M1Kompaktheit

open SSZPaper.Korrektur.Analytic
namespace SSZ.M1

/-- Variationskriterium. Die Existenz der Profilfamilie mit der angegebenen
    Abschätzung ist hier eine explizite Voraussetzung. -/
theorem binding_of_trial_family (p : Parameters) {Q A B D : ℝ} (hQ : 0 < Q)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (family : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ u : QuarticDomain p,
      quarticFunctional p Q u ≤ p.m*Q*Real.exp (-(t^4)) + A*t^6 + B*t^5 + D*t^19) :
    ∃ e, SSZPaper.InfimumWitness (quarticFunctional p Q) e ∧ 0 < e ∧ e < p.m*Q := by
  let M := p.m*Q
  let K := A+B+D
  have hm : 0 < M := mul_pos p.mPos hQ
  have hk : 0 ≤ K := by unfold K; positivity
  let t := min 1 (M/(4*(K+1)))
  have ht : 0 < t := by unfold t; positivity
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t*(4*(K+1)) ≤ M := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hc : K*t < M/2 := by nlinarith
  have h4 : t^4 ≤ 1 := pow_le_one₀ ht.le ht1
  have hex : Real.exp (-(t^4)) ≤ 1-t^4/2 := by
    rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
    have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (t^4))
      (show 0 ≤ 1-t^4/2 by linarith)
    nlinarith [mul_nonneg (show 0 ≤ t^4 by positivity) (sub_nonneg.mpr h4)]
  have ha := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (show 5 ≤ 6 by decide)) hA
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht.le ht1 (show 5 ≤ 19 by decide)) hD
  obtain ⟨u,hu⟩ := family t ht ht1
  obtain ⟨e,he,hi⟩ := quartic_positive_infimum p Q hQ
  refine ⟨e,hi,he, (hi.1 u).trans_lt (hu.trans_lt ?_)⟩
  have hcost := mul_lt_mul_of_pos_right hc (show 0 < t^4 by positivity)
  have hx := mul_le_mul_of_nonneg_left hex hm.le
  unfold K M at *
  linarith only [ha,hd,hcost,hx]

open MeasureTheory
open scoped ContDiff
noncomputable section

theorem fourth_scaling (D : KollapsDaten) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    let y := kollapsSegment D R hR a
    Integrable (fun x => (fieldGradientSq y x)^2) ∧
    (∫ x, (fieldGradientSq y x)^2) = a^4/R * ∫ x, (gradSq D.Θ x)^2 := by
  let f := fun x => a * D.Θ (R⁻¹ • x)
  have hc : ContDiff ℝ ∞ f := contDiff_const.mul (contDiff_comp_smul D.ΘSmooth R⁻¹)
  have hs : HasCompactSupport f :=
    hasCompactSupport_const_mul (hasCompactSupport_comp_smul D.ΘSupp (inv_ne_zero hR.ne')) a
  constructor
  · apply integrable_sq_of_compact (f := gradSq f)
    · unfold gradSq
      exact continuous_finsetSum _ fun i _ => (partial_cont hc i).pow 2
    · refine HasCompactSupport.intro' (K := tsupport f) hs.isCompact (isClosed_tsupport _) ?_
      intro x hx
      have hz : ∀ i, partialD f i x = 0 := by
        intro i
        simp [partialD, fderiv_of_notMem_tsupport ℝ hx]
      simp [gradSq,hz]
  · rw [kollapsSegment_fieldGradientSq]
    simp only [gradSq_const_mul (contDiff_comp_smul D.ΘSmooth R⁻¹) a,
      gradSq_comp_smul (c := R⁻¹) D.ΘSmooth, mul_pow]
    rw [integral_const_mul, integral_const_mul, integral_scale hR (fun x => (gradSq D.Θ x)^2)]
    field_simp

theorem trial_W4 (p : Parameters) (D : KollapsDaten) (hD : ∀ x, 0 ≤ D.Θ x)
    {R a : ℝ} (hR : 0 < R) (ha : a ≤ 0) :
    let y := kollapsSegment D R hR a
    Integrable (fun x => Real.exp (2*y.y x)*(fieldGradientSq y x)^2) ∧
    W4 p y ≤ p.ell^2/(8*Real.pi*p.G)*(a^4/R * ∫ x, (gradSq D.Θ x)^2) := by
  let y := kollapsSegment D R hR a
  have H := fourth_scaling D hR a
  have hc : Continuous y.y := continuous_const.mul
    (contDiff_comp_smul D.ΘSmooth R⁻¹).continuous
  have he (x : Space) : Real.exp (2*y.y x) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonpos_of_nonneg ha (hD _))
  have hi := integral_le_const_mul_of_ae_le
    (fun x => Real.exp (2*y.y x)*(fieldGradientSq y x)^2) _ 1
    ((Real.continuous_exp.comp (continuous_const.mul hc)).aestronglyMeasurable.mul
      H.1.aestronglyMeasurable) H.1 (Filter.Eventually.of_forall fun x => by positivity)
      (Filter.Eventually.of_forall fun x => mul_le_mul_of_nonneg_right (he x) (sq_nonneg _))
  have hG := p.GPos
  refine ⟨hi.1, mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  exact hi.2.trans_eq (by rw [one_mul]; exact H.2)

theorem trial_profile (p : Parameters) (D : KollapsDaten) (hD : ∀ x, 0 ≤ D.Θ x)
    {R a c : ℝ} (hR : 0 < R) (ha : a ≤ 0) (hc : 0 < c) (Q : ℝ) :
    let N := c^2 * (R^3 * ∫ x, D.h x ^ 2)
    ∃ u : QuarticDomain p, quarticFunctional p Q u ≤
      Q^2/(4*(Real.exp (-4*a)*N)) + Real.exp (-2*a)*(p.m^2*N) +
      c^2*(R*∫ x, gradSq D.h x) +
      (a^2*R*∫ x, gradSq D.Θ x)/(8*Real.pi*p.G) +
      p.ell^2/(8*Real.pi*p.G)*(a^4/R * ∫ x, (gradSq D.Θ x)^2) := by
  intro N
  let b := fun x => c * D.h (R⁻¹ • x)
  have hb : ContDiff ℝ ∞ b := contDiff_const.mul (contDiff_comp_smul D.hSmooth R⁻¹)
  have hs : HasCompactSupport b :=
    hasCompactSupport_const_mul (hasCompactSupport_comp_smul D.hSupp (inv_ne_zero hR.ne')) c
  have hn : (∫ x, b x ^ 2) = N := by
    simp only [b, mul_pow]
    rw [integral_const_mul, integral_sq_comp_smul hR]
  have hp : 0 < N := by
    have := integral_square_pos D.hSmooth.continuous D.hSupp D.hEins
    unfold N
    positivity
  let f := bumpMatter b hb hs
  let y := kollapsSegment D R hR a
  have hf : FlatAdmissible p f := flatAdmissible_bump p b hb hs (hn.symm ▸ hp)
  have hd : density f = fun x => b x ^ 2 := bumpMatter_density b hb hs
  have hnorm : normSq f = N := by rw [normSq, hd]; exact hn
  have hT : matterT f = c^2*(R*∫ x, gradSq D.h x) := by
    unfold matterT f
    rw [bumpMatter_gradientSq]
    change (∫ x, gradSq b x) = _
    simp only [b, gradSq_const_mul (contDiff_comp_smul D.hSmooth R⁻¹)]
    rw [integral_const_mul, integral_gradSq_comp_smul D.hSmooth hR]
  have hy (x) (hx : D.h (R⁻¹ • x) ≠ 0) : y.y x = a := by
    change a * D.Θ (R⁻¹ • x) = a
    rw [D.ΘEins _ hx, mul_one]
  have hI : (fun x => Real.exp (-4*y.y x)*density f x) =
      fun x => Real.exp (-4*a)*density f x := by
    funext x
    by_cases h : D.h (R⁻¹ • x) = 0
    · simp [hd,b,h]
    · rw [hy x h]
  have hV : (fun x => Real.exp (-2*y.y x)*potential p (density f x)) =
      fun x => Real.exp (-2*a)*potential p (density f x) := by
    funext x
    by_cases h : D.h (R⁻¹ • x) = 0
    · simp [hd,b,h,potential_zero]
    · rw [hy x h]
  have hJ : weightedNorm f y = Real.exp (-4*a)*N := by
    rw [weightedNorm, hI, integral_const_mul, ← hnorm]
    rfl
  have hU : weightedV p f y ≤ Real.exp (-2*a)*(p.m^2*N) := by
    rw [weightedV, hV, integral_const_mul, ← hnorm, normSq]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rw [← integral_const_mul]
    apply integral_mono hf.2.2.2 (hf.2.1.const_mul _)
    intro x
    have h := SSZPaper.potential_upper (p.m^2-p.lam) p.lam p.b
      (density f x) p.lamPos.le p.bPos (density_nonnegative f x)
    exact h.trans_eq (by ring)
  have h4 := trial_W4 p D hD hR ha
  have hg : GravityAdmissible p f y := by
    refine ⟨hf, by rw [hJ]; positivity, ?_, ?_, integrable_fieldGradientSq y⟩
    · rw [hI]; exact hf.2.1.const_mul _
    · rw [hV]; exact hf.2.2.2.const_mul _
  refine ⟨⟨(f,y), hg,h4.1⟩, ?_⟩
  change quarticEnergy p Q f y ≤ _
  unfold quarticEnergy gravityEnergy
  rw [hJ,hT,show W2 p y = _ from kollaps_W2 p D hR a]
  apply add_le_add _ h4.2
  linarith only [hU]

theorem balanced_terms (m Q z : ℝ) (hm : 0 < m) (hQ : 0 < Q) :
    let N := Q/(2*m)*Real.exp (-3*z)
    Q^2/(4*(Real.exp (-4*(-z))*N)) + Real.exp (-2*(-z))*(m^2*N) =
      m*Q*Real.exp (-z) := by
  intro N
  have H (a : ℝ) : Real.exp a * N = Q/(2*m)*Real.exp (a + -3*z) := by
    unfold N
    rw [Real.exp_add]
    ring
  rw [H, show Real.exp (-2*(-z))*(m^2*N) = m^2*(Real.exp (-2*(-z))*N) by ring,
      H, show -4*(-z)+ -3*z = z by ring, show -2*(-z)+ -3*z = -z by ring, Real.exp_neg]
  field_simp
  ring

theorem quartic_strict_binding (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    ∃ e, SSZPaper.InfimumWitness (quarticFunctional p Q) e ∧ 0 < e ∧ e < p.m*Q := by
  let D := kollapsDaten
  let I := ∫ x, D.h x ^ 2
  let T := ∫ x, gradSq D.h x
  let U := ∫ x, gradSq D.Θ x
  let V := ∫ x, (gradSq D.Θ x)^2
  have hI : 0 < I := integral_square_pos D.hSmooth.continuous D.hSupp D.hEins
  have hT : 0 ≤ T := integral_nonneg (gradSq_nonneg _)
  have hU : 0 ≤ U := integral_nonneg (gradSq_nonneg _)
  have hV : 0 ≤ V := integral_nonneg fun x => sq_nonneg _
  have hm := p.mPos
  have hG := p.GPos
  apply binding_of_trial_family p hQ
    (A := Q/(2*p.m)/I*T) (B := U/(8*Real.pi*p.G)) (D := p.ell^2/(8*Real.pi*p.G)*V)
    (by positivity) (by positivity) (by positivity)
  intro t ht _
  let R := (t^3)⁻¹
  let N := Q/(2*p.m)*Real.exp (-3*t^4)
  let c := Real.sqrt (N/(R^3*I))
  have hR : 0 < R := by unfold R; positivity
  have hN : 0 < N := by unfold N; positivity
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = N/(R^3*I) := Real.sq_sqrt (by positivity)
  have heq : c^2*(R^3*I) = N := by rw [hc2]; field_simp
  obtain ⟨u,hu⟩ := trial_profile p D (fun _ => ΘBump.nonneg) hR
    (show -(t^4) ≤ 0 from neg_nonpos.mpr (by positivity)) hc Q
  rw [heq, balanced_terms p.m Q (t^4) hm hQ] at hu
  refine ⟨u,hu.trans ?_⟩
  apply add_le_add
  · apply add_le_add
    · apply add_le_add le_rfl
      change c^2*(R*T) ≤ _
      rw [hc2, show N/(R^3*I)*(R*T) = N/I*T*t^6 by unfold R; field_simp]
      have hN' : N ≤ Q/(2*p.m) :=
        mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ t^4 by positivity]))
      gcongr
    · change (-(t^4))^2*R*U/(8*Real.pi*p.G) ≤ _
      apply le_of_eq
      unfold R
      field_simp
  · change p.ell^2/(8*Real.pi*p.G)*((-(t^4))^4/R*V) ≤ _
    apply le_of_eq
    unfold R
    field_simp

end
end SSZ.M1

#print axioms SSZ.M1.binding_of_trial_family
#print axioms SSZ.M1.fourth_scaling
#print axioms SSZ.M1.trial_W4
#print axioms SSZ.M1.trial_profile
#print axioms SSZ.M1.balanced_terms
#print axioms SSZ.M1.quartic_strict_binding

namespace SSZ.M1
open Filter
open scoped Topology

theorem quartic_minimizing_sequence (p : Parameters) {Q e : ℝ}
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e) :
    ∃ seq : ℕ → QuarticDomain p, MinimizingSequence (quarticFunctional p Q) e seq := by
  choose seq hseq using fun n : ℕ => hi.2 (1/((n:ℝ)+1)) (by positivity)
  refine ⟨seq, hi, ?_⟩
  have ht : Tendsto (fun n : ℕ => e+1/((n:ℝ)+1)) atTop (𝓝 e) := by
    simpa using (tendsto_const_nhds (x := e)).add tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => hi.1 (seq n)) (fun n => (hseq n).le)

theorem quartic_small_charge_of_compactness (p : Parameters) (hc : QuarticCompactnessTarget p) :
    QuarticSmallChargeTarget p := by
  obtain ⟨q,hq,H⟩ := hc
  refine ⟨q,hq,fun Q hQ hQq => ?_⟩
  obtain ⟨e,hi,he,hb⟩ := quartic_strict_binding p hQ
  obtain ⟨seq,hs⟩ := quartic_minimizing_sequence p hi
  obtain ⟨u,_,_,_,hu,_⟩ := H Q hQ hQq e seq hs
  exact ⟨e,hi,he,hb,u,hu⟩

end SSZ.M1
#print axioms SSZ.M1.quartic_minimizing_sequence
#print axioms SSZ.M1.quartic_small_charge_of_compactness
