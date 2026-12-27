import V29Bridge
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau SSZ.M1
namespace SSZ.V30
noncomputable section
variable (p : Parameters)
def L (c : ℝ) := 4 * Real.exp (4*c) * p.m^2
def K (c a : ℝ) := L p c / a^5 + Real.exp (2*c)*p.lam*p.b

theorem pointwise {c y r a : ℝ} (hy : -c ≤ y) (hr : 0 ≤ r) (ha : 0 < a) :
    p.m^2*(Real.exp (-4*y)*r) - Real.exp (-2*y)*potential p r ≤
      L p c*a*(r+y^6) + K p c a*r^2 := by
  have he : Real.exp (-4*y) - Real.exp (-2*y) ≤ 4 * Real.exp (4*c)*|y| := by
    rcases le_total 0 y with h|h
    · exact (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))).trans (by positivity)
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (4*y)) (Real.exp_pos (-4*y)).le
    rw [← Real.exp_add,show -4*y+4*y=0 by ring,Real.exp_zero] at h1
    have h2 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show -4*y ≤ 4*c by linarith)) (neg_nonneg.mpr h)
    rw [abs_of_nonpos h]
    nlinarith [Real.one_le_exp (show 0 ≤ -2*y by linarith)]
  have h1 := mul_le_mul_of_nonneg_left he (mul_nonneg (sq_nonneg p.m) hr)
  have h2 := mul_le_mul_of_nonneg_left (gain_quadratic p hr) (Real.exp_pos (-2*y)).le
  have hl := p.lamPos
  have hb := p.bPos
  have h3 := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (show -2*y ≤ 2*c by linarith))
    (show 0 ≤ p.lam*p.b*r^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left (mixed_young ha hr y) (show 0 ≤ L p c by unfold L; positivity)
  unfold K
  rw [div_eq_mul_one_div]
  unfold L at *
  linarith only [h1,h2,h3,h4]

theorem integrated (u : QuarticDomain p) {c a : ℝ}
    (hy : ∀ᵐ x, -c ≤ u.1.2.y x) (ha : 0 < a) :
    p.m^2*J4 p u - weightedV p u.1.1 u.1.2 ≤
      L p c*a*(normSq u.1.1 + ∫ x, u.1.2.y x ^ 6) + K p c a*(∫ x, rho2 u x) := by
  have hJ := u.2.1.2.2.1
  have hU := u.2.1.2.2.2.1
  have hN := u.2.1.1.2.1
  have hY := integrable_pow_six_of_memLp_six u.1.2.yL6
  have hR : Integrable (rho2 u) := flat_density_sq_integrable p ⟨_,u.2.1.1⟩
  have h := integral_mono_ae (((hJ.const_mul (p.m^2)).sub hU))
    (((hN.add hY).const_mul (L p c*a)).add (hR.const_mul (K p c a)))
    (hy.mono fun x hx => pointwise p hx (density_nonnegative _ x) ha)
  simp only [Pi.sub_apply, Pi.add_apply] at h
  have hNY : Integrable (fun x => density u.1.1 x + u.1.2.y x ^ 6) := hN.add hY
  rw [integral_sub (hJ.const_mul _) hU, integral_add (hNY.const_mul _) (hR.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_add hN hY] at h
  exact h

theorem budget (u : QuarticDomain p) {Q E c : ℝ} (he : quarticFunctional p Q u ≤ E)
    (hE : 0 < E) (hy : ∀ᵐ x, u.1.2.y x ≤ c) :
    matterT u.1.1 ≤ E ∧ normSq u.1.1 ≤ Real.exp (4*c)*J4 p u ∧
    (∫ x, u.1.2.y x ^ 6) ≤ fieldK * (8*Real.pi*p.G*E)^3 := by
  rw [concrete_energy_identity] at he
  unfold energy H4 at he
  have hj := concrete_J_positive p u
  have hn : 0 ≤ Q^2/(4*J4 p u) := by positivity
  have ht := matterT_nonnegative u.1.1
  have hv := weightedV_nonnegative p u.1.1 u.1.2
  have hw := W2_nonnegative p u.1.2
  have hw' := W4_nonnegative p u.1.2
  refine ⟨by linarith,?_,?_⟩
  · unfold normSq J4 weightedNorm
    rw [← integral_const_mul]
    apply integral_mono_ae u.2.1.1.2.1 (u.2.1.2.2.1.const_mul _)
    filter_upwards [hy] with x hx
    rw [← mul_assoc,← Real.exp_add]
    exact le_mul_of_one_le_left (density_nonnegative _ _) (Real.one_le_exp (by linarith))
  · have hg := p.GPos
    apply homogeneous_field_aux _ (by positivity)
    have h : W2 p u.1.2 ≤ E := by linarith
    unfold W2 at h
    rw [div_le_iff₀ (by positivity)] at h
    linarith

theorem binding_loss (u : QuarticDomain p) {Q E : ℝ} (he : quarticFunctional p Q u ≤ E) :
    p.m*Q - E ≤ p.m^2*J4 p u - weightedV p u.1.1 u.1.2 := by
  rw [concrete_energy_identity] at he
  unfold energy H4 at he
  have hj := concrete_J_positive p u
  have h : p.m*Q ≤ Q^2/(4*J4 p u) + p.m^2*J4 p u := by
    field_simp
    nlinarith [sq_nonneg (Q - 2*p.m*J4 p u)]
  linarith [matterT_nonnegative u.1.1,W2_nonnegative p u.1.2,W4_nonnegative p u.1.2]

def tailSite (c : ℝ) (u : QuarticDomain p) (x : Space) :=
  if u.1.2.y x < -c then Real.exp (-4*u.1.2.y x)*density u.1.1 x else 0

def tailJ (c : ℝ) (u : QuarticDomain p) := ∫ x, tailSite p c u x

theorem tail_integrable (c : ℝ) (u : QuarticDomain p) : Integrable (tailSite p c u) := by
  obtain ⟨f,hf,h⟩ := u.1.2.yL6.aestronglyMeasurable.aemeasurable
  have hi := u.2.1.2.2.1.indicator (measurableSet_lt hf (measurable_const (a := -c)))
  apply hi.congr
  filter_upwards [h] with x hx
  simp [Set.indicator,tailSite,hx]

theorem tail_loss (u : QuarticDomain p) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    p.m^2*J4 p u - weightedV p u.1.1 u.1.2 ≤ p.m^2*tailJ p c u +
      (L p c*a*(normSq u.1.1 + ∫ x, u.1.2.y x ^ 6) + K p c a*(∫ x, rho2 u x)) := by
  have hJ := u.2.1.2.2.1
  have hU := u.2.1.2.2.2.1
  have hN := u.2.1.1.2.1
  have hY := integrable_pow_six_of_memLp_six u.1.2.yL6
  have hR : Integrable (rho2 u) := flat_density_sq_integrable p ⟨_,u.2.1.1⟩
  have hNY : Integrable (fun x => density u.1.1 x + u.1.2.y x ^ 6) := hN.add hY
  have ht := tail_integrable p c u
  unfold J4 weightedNorm weightedV tailJ normSq
  rw [← integral_const_mul, ← integral_sub (hJ.const_mul _) hU, ← integral_const_mul,
    ← integral_add hN hY, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hNY.const_mul _) (hR.const_mul _)]
  have hs : Integrable (fun x => L p c*a*(density u.1.1 x + u.1.2.y x ^ 6) +
      K p c a*rho2 u x) := (hNY.const_mul _).add (hR.const_mul _)
  rw [← integral_add (ht.const_mul _) hs]
  apply integral_mono ((hJ.const_mul _).sub hU) ((ht.const_mul _).add hs)
  intro x
  simp only [Pi.sub_apply,Pi.add_apply,tailSite,rho2]
  split
  · have hr := density_nonnegative u.1.1 x
    have hu := concrete_potential_nonnegative p _ hr
    have hl := p.lamPos
    have hb := p.bPos
    unfold K L
    exact (sub_le_self _ (mul_nonneg (Real.exp_pos _).le hu)).trans (le_add_of_nonneg_right (by positivity))
  · rename_i h
    simpa using pointwise p (le_of_not_gt h) (density_nonnegative u.1.1 x) ha
theorem tail_local_mass {Q E c R : ℝ} (hE : 0 < E) (hb : E + p.m^2*R < p.m*Q)
    (hs : E < asymptoticPlateau p) :
    ∃ b > 0, ∀ u : QuarticDomain p, quarticFunctional p Q u ≤ E →
    tailJ p c u ≤ R → ∃ z : Space, b ≤ ∫ x in EuBall z 2, density u.1.1 x := by
  obtain ⟨J,hJ⟩ := SSZ.V28.sublevel_bound p hs
  let U := 2*Real.log (2+Real.sqrt (2*directC p*E))
  let N := Real.exp (4*U)*J
  let Y := fieldK * (8*Real.pi*p.G*E)^3
  let D := p.m*Q - (E+p.m^2*R)
  let S := |N+Y|+1
  have hD : 0 < D := sub_pos.mpr hb
  have hS : 0 < S := by unfold S; positivity
  have hm := p.mPos
  have hL : 0 < L p c := by unfold L; positivity
  let a := D/(2*L p c*S)
  have ha : 0 < a := by unfold a; positivity
  have hl := p.lamPos
  have hb' := p.bPos
  have hk : 0 < K p c a := by unfold K; positivity
  obtain ⟨b,hb0,hb1⟩ := local_mass_of_density_gap p (N+E)
    (show 0 < D/2/K p c a by positivity)
  refine ⟨b,hb0,fun u he hy => ?_⟩
  obtain ⟨ht,hn,hy6⟩ := budget p u he hE (global_field_upper p Q E u he)
  have hn' : normSq u.1.1 ≤ N := hn.trans
    (mul_le_mul_of_nonneg_left (hJ Q u he) (Real.exp_pos _).le)
  let f : FlatDomain p := ⟨_,u.2.1.1⟩
  have hr : D/2/K p c a ≤ ∫ x, rho2 u x := by
    have h := (binding_loss p u he).trans (tail_loss p u c ha)
    have htR := mul_le_mul_of_nonneg_left hy (sq_nonneg p.m)
    have h1 : normSq u.1.1 + (∫ x, u.1.2.y x ^ 6) ≤ S :=
      (add_le_add hn' hy6).trans ((le_abs_self (N+Y)).trans (by unfold S; linarith))
    have h2 : L p c*a*S = D/2 := by unfold a; field_simp
    rw [div_le_iff₀ hk]
    unfold D at *
    linarith [mul_le_mul_of_nonneg_left h1 (mul_pos hL ha).le]
  exact hb1 (flatToQuartic p f) (flat_shell_integrable p f)
    (by rw [flat_shell_integral]; exact add_le_add hn' ht) (flat_density_sq_integrable p f) hr

open Filter Topology

theorem vanishing_forces_tail {Q : ℝ} (hQ : 0 < Q) (u : ℕ → QuarticDomain p)
    (hu : Tendsto (fun n => quarticFunctional p Q (u n)) atTop (𝓝 (quarticInfimum p Q)))
    (hs : quarticInfimum p Q < asymptoticPlateau p)
    (hv : ∀ b > 0, ∀ᶠ n in atTop, ∀ z : Space, (∫ x in EuBall z 2, density (u n).1.1 x) < b)
    (c R : ℝ) (hr : R < (p.m*Q-quarticInfimum p Q)/p.m^2) :
    ∀ᶠ n in atTop, R < tailJ p c (u n) := by
  have hm := p.mPos
  rw [lt_div_iff₀ (by positivity)] at hr
  obtain ⟨E,h1,h2⟩ := exists_between (lt_min hs (show quarticInfimum p Q < p.m*Q-p.m^2*R by linarith))
  obtain ⟨b,hb,h⟩ := tail_local_mass p (c:=c) ((quarticInfimum_pos p hQ).trans h1)
    (show E+p.m^2*R < p.m*Q by linarith [(lt_min_iff.mp h2).2]) (lt_min_iff.mp h2).1
  filter_upwards [hu.eventually (gt_mem_nhds h1),hv b hb] with n he hn
  by_contra! hle
  obtain ⟨z,hz⟩ := h (u n) (le_of_lt he) hle
  exact (not_lt.mpr hz) (hn z)

theorem sublevel_local_mass {Q E c : ℝ} (hE : 0 < E) (hb : E < p.m*Q)
    (hs : E < asymptoticPlateau p) :
    ∃ b > 0, ∀ u : QuarticDomain p, quarticFunctional p Q u ≤ E →
    (∀ᵐ x, -c ≤ u.1.2.y x) → ∃ z : Space, b ≤ ∫ x in EuBall z 2, density u.1.1 x := by
  obtain ⟨b,hb0,h⟩ := tail_local_mass p (c:=c) (R:=0) hE (by simpa) hs
  refine ⟨b,hb0,fun u he hy => h u he ?_⟩
  apply le_of_eq
  unfold tailJ
  apply integral_eq_zero_of_ae
  filter_upwards [hy] with x hx
  simp [tailSite,not_lt.mpr hx]
theorem small_tail_mass {E : ℝ} (hs : E < asymptoticPlateau p) :
    ∃ B > 0, ∀ (Q c : ℝ) (u : QuarticDomain p), quarticFunctional p Q u ≤ E →
      (∫ x in {x | u.1.2.y x < -c}, density u.1.1 x) ≤ Real.exp (-4*c)*B := by
  obtain ⟨B,hB⟩ := SSZ.V28.sublevel_bound p hs
  refine ⟨|B|+1,by positivity,fun Q c u he => ?_⟩
  have hj : J4 p u ≤ |B|+1 := (hB Q u he).trans (by linarith [le_abs_self B])
  apply le_trans _ (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le)
  unfold J4 weightedNorm
  rw [← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s:={x | u.1.2.y x < -c}) (u.2.1.2.2.1.const_mul (Real.exp (-4*c)))
    (Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (Real.exp_pos _).le (density_nonnegative _ _))))
  apply integral_mono_ae u.2.1.1.2.1.integrableOn (u.2.1.2.2.1.const_mul _).integrableOn
  have hm : NullMeasurableSet {x | u.1.2.y x < -c} volume :=
    nullMeasurableSet_lt u.1.2.yL6.aestronglyMeasurable.aemeasurable aemeasurable_const
  filter_upwards [ae_restrict_mem₀ hm] with x hx
  change u.1.2.y x < -c at hx
  rw [← mul_assoc,← Real.exp_add]
  exact le_mul_of_one_le_left (density_nonnegative _ _) (Real.one_le_exp (by linarith))
end
end SSZ.V30
