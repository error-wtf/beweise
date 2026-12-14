import korrektur.SSZAnalyticTargets
import SSZMatterEnergy
import SSZRegularization

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SSZPaper.Korrektur.Analytic

/-! Concrete bridges from pointwise bounds to the actual profile integrals.
    No compactness, dilation or Sobolev theorem is assumed as a global axiom. -/

theorem mstar_positive (p : Parameters) : 0 < mstar p := by
  unfold mstar
  exact Real.sqrt_pos.2 (sub_pos.mpr p.lamLt)

theorem mstar_square (p : Parameters) : (mstar p)^2 = p.m^2-p.lam := by
  unfold mstar
  exact Real.sq_sqrt (sub_nonneg.mpr p.lamLt.le)

theorem density_nonnegative (f : MatterProfile) (x : Space) :
    0 ≤ density f x := by
  unfold density
  positivity

theorem concrete_potential_lower (p : Parameters) (u : ℝ) (hu : 0 ≤ u) :
    (mstar p)^2*u ≤ potential p u := by
  rw [mstar_square]
  exact SSZPaper.potential_lower _ _ _ _ p.lamPos.le p.bPos hu

theorem concrete_potential_upper (p : Parameters) (u : ℝ) (hu : 0 ≤ u) :
    potential p u ≤ p.m^2*u := by
  have h := SSZPaper.potential_upper (p.m^2-p.lam) p.lam p.b u
    p.lamPos.le p.bPos hu
  unfold potential
  simpa only [sub_add_cancel] using h

theorem concrete_potential_nonnegative (p : Parameters) (u : ℝ) (hu : 0 ≤ u) :
    0 ≤ potential p u := by
  exact le_trans (mul_nonneg (sq_nonneg _) hu) (concrete_potential_lower p u hu)

theorem matterT_nonnegative (f : MatterProfile) : 0 ≤ matterT f := by
  unfold matterT
  apply integral_nonneg
  intro x
  unfold matterGradientSq
  exact Finset.sum_nonneg (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem fieldGradient_nonnegative (y : SegmentProfile) (x : Space) :
    0 ≤ fieldGradientSq y x := by
  unfold fieldGradientSq
  exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem W2_nonnegative (p : Parameters) (y : SegmentProfile) : 0 ≤ W2 p y := by
  unfold W2
  exact div_nonneg (integral_nonneg (fieldGradient_nonnegative y))
    (by have := p.GPos; positivity)

theorem W4_nonnegative (p : Parameters) (y : SegmentProfile) : 0 ≤ W4 p y := by
  unfold W4
  have h : 0 ≤ (∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2) := by
    apply integral_nonneg
    intro x
    positivity
  exact mul_nonneg (by have := p.GPos; positivity) h

theorem flat_integrated_lower (p : Parameters) (f : MatterProfile)
    (hf : FlatAdmissible p f) : (mstar p)^2*normSq f ≤ matterV p f := by
  rcases hf with ⟨_, hI, _, hV⟩
  have h := integral_mono_ae (hI.const_mul ((mstar p)^2)) hV
    (Filter.Eventually.of_forall (fun x =>
      concrete_potential_lower p (density f x) (density_nonnegative f x)))
  simpa only [normSq, matterV, integral_const_mul] using h

theorem flat_integrated_upper (p : Parameters) (f : MatterProfile)
    (hf : FlatAdmissible p f) : matterV p f ≤ p.m^2*normSq f := by
  rcases hf with ⟨_, hI, _, hV⟩
  have h := integral_mono_ae hV (hI.const_mul (p.m^2))
    (Filter.Eventually.of_forall (fun x =>
      concrete_potential_upper p (density f x) (density_nonnegative f x)))
  simpa only [normSq, matterV, integral_const_mul] using h

theorem flat_functional_coercive (p : Parameters) (Q : ℝ) (f : FlatDomain p) :
    mstar p*Q + matterT f.1 ≤ flatFunctional p Q f := by
  have hK := SSZPaper.charge_lower_bound Q (normSq f.1) (mstar p) f.2.1
  have hV := flat_integrated_lower p f.1 f.2
  unfold flatFunctional flatEnergy
  unfold SSZPaper.chargeTerm at hK
  linarith

theorem weighted_integrand_nonnegative (p : Parameters) (f : MatterProfile)
    (y : SegmentProfile) (x : Space) :
    0 ≤ Real.exp (-2*y.y x)*potential p (density f x) := by
  exact mul_nonneg (Real.exp_pos _).le
    (concrete_potential_nonnegative p _ (density_nonnegative f x))

theorem weightedV_nonnegative (p : Parameters) (f : MatterProfile)
    (y : SegmentProfile) : 0 ≤ weightedV p f y := by
  unfold weightedV
  exact integral_nonneg (weighted_integrand_nonnegative p f y)

theorem weighted_integrand_lower (p : Parameters) (d : ℝ)
    (f : MatterProfile) (y : SegmentProfile) (x : Space)
    (hd : 0 < d) (hl : d ≤ Real.exp (y.y x)) :
    (mstar p*d)^2*(Real.exp (-4*y.y x)*density f x) ≤
      Real.exp (-2*y.y x)*potential p (density f x) := by
  have he : 0 < Real.exp (y.y x) := Real.exp_pos _
  have hds : d^2 ≤ (Real.exp (y.y x))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ Real.exp (y.y x)+d by linarith)]
  have he2 : (Real.exp (y.y x))^2 = Real.exp (2*y.y x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he2] at hds
  have hmu : 0 ≤ (mstar p)^2*density f x :=
    mul_nonneg (sq_nonneg _) (density_nonnegative f x)
  have hp := concrete_potential_lower p _ (density_nonnegative f x)
  calc
    (mstar p*d)^2*(Real.exp (-4*y.y x)*density f x) =
        Real.exp (-4*y.y x)*(d^2*((mstar p)^2*density f x)) := by ring
    _ ≤ Real.exp (-4*y.y x)*
          (Real.exp (2*y.y x)*((mstar p)^2*density f x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hds hmu)
        (Real.exp_pos _).le
    _ = Real.exp (-2*y.y x)*((mstar p)^2*density f x) := by
      rw [← mul_assoc, ← Real.exp_add]
      congr 1
      ring
    _ ≤ Real.exp (-2*y.y x)*potential p (density f x) :=
      mul_le_mul_of_nonneg_left hp (Real.exp_pos _).le

theorem weighted_integrated_lower (p : Parameters) (d : ℝ)
    (f : MatterProfile) (y : SegmentProfile)
    (h : GravityAdmissible p f y) (hd : 0 < d)
    (hl : ∀ᵐ x ∂volume, d ≤ Real.exp (y.y x)) :
    (mstar p*d)^2*weightedNorm f y ≤ weightedV p f y := by
  rcases h with ⟨_, _, hJ, hV, _⟩
  have ha : ∀ᵐ x ∂volume,
      (mstar p*d)^2*(Real.exp (-4*y.y x)*density f x) ≤
        Real.exp (-2*y.y x)*potential p (density f x) := by
    filter_upwards [hl] with x hx
    exact weighted_integrand_lower p d f y x hd hx
  have hi := integral_mono_ae (hJ.const_mul ((mstar p*d)^2)) hV ha
  simpa only [weightedNorm, weightedV, integral_const_mul] using hi

theorem gravity_energy_lower_of_lapse (p : Parameters) (d Q : ℝ)
    (f : MatterProfile) (y : SegmentProfile)
    (h : GravityAdmissible p f y) (hd : 0 < d)
    (hl : ∀ᵐ x ∂volume, d ≤ Real.exp (y.y x)) :
    mstar p*d*Q + matterT f + W2 p y ≤ gravityEnergy p Q f y := by
  have hK := SSZPaper.charge_lower_bound Q (weightedNorm f y)
    (mstar p*d) h.2.1
  have hV := weighted_integrated_lower p d f y h hd hl
  unfold SSZPaper.chargeTerm at hK
  unfold gravityEnergy
  linarith

theorem capped_functional_lower (p : Parameters) (cap Q : ℝ)
    (u : CapDomain p cap) :
    mstar p*Real.exp (-cap)*Q + matterT u.1.1 + W2 p u.1.2 ≤
      capFunctional p cap Q u := by
  have hl : ∀ᵐ x ∂volume, Real.exp (-cap) ≤ Real.exp (u.1.2.y x) := by
    filter_upwards [u.2.2] with x hx
    exact Real.exp_le_exp.mpr hx.1
  change mstar p*Real.exp (-cap)*Q + matterT u.1.1 + W2 p u.1.2 ≤
    gravityEnergy p Q u.1.1 u.1.2
  exact gravity_energy_lower_of_lapse p _ Q _ _ u.2.1 (Real.exp_pos _) hl

theorem capped_functional_positive (p : Parameters) (cap Q : ℝ) (hQ : 0 < Q)
    (u : CapDomain p cap) : 0 < capFunctional p cap Q u := by
  have hp : 0 < mstar p*Real.exp (-cap)*Q :=
    mul_pos (mul_pos (mstar_positive p) (Real.exp_pos _)) hQ
  linarith [capped_functional_lower p cap Q u, matterT_nonnegative u.1.1,
    W2_nonnegative p u.1.2]

theorem gravity_energy_strict_positive (p : Parameters) (Q : ℝ) (hQ : 0 < Q)
    (f : MatterProfile) (y : SegmentProfile) (h : GravityAdmissible p f y) :
    0 < gravityEnergy p Q f y := by
  have hJ := h.2.1
  have hK : 0 < Q^2/(4*weightedNorm f y) := by positivity
  unfold gravityEnergy
  linarith [matterT_nonnegative f, weightedV_nonnegative p f y, W2_nonnegative p y]

/-- The nonexistence conclusion reduces to constructing genuine profiles of
    arbitrarily small energy. No dilation lemma is assumed globally. -/
theorem collapse_target_from_profiles (p : Parameters)
    (hsmall : ∀ Q > 0, ∀ eps > 0, ∃ u : GravityDomain p,
      gravityFunctional p Q u < eps) : UnboundedGravityCollapseTarget p := by
  intro Q hQ
  apply SSZPaper.collapse_no_global_minimum
  · intro u
    exact gravity_energy_strict_positive p Q hQ _ _ u.2
  · exact hsmall Q hQ

/-- This is the remaining *analytic input* from the paper's Morrey estimate,
    stated only for actual admissible profiles and low energy. -/
def LowEnergyLapse (p : Parameters) (Q E0 : ℝ) : Prop :=
  ∀ u : QuarticDomain p, quarticFunctional p Q u ≤ E0 →
    ∀ᵐ x ∂volume, (1/4 : ℝ) ≤ Real.exp (u.1.2.y x)

theorem quartic_functional_gap (p : Parameters) (Q E0 : ℝ)
    (hL : LowEnergyLapse p Q E0) (u : QuarticDomain p) :
    min E0 (mstar p*Q/4) ≤ quarticFunctional p Q u := by
  apply SSZPaper.quartic_gap_from_small_energy
  intro he
  have hl := hL u he
  have hg := gravity_energy_lower_of_lapse p (1/4) Q _ _ u.2.1 (by norm_num) hl
  have ht := matterT_nonnegative u.1.1
  have hw := W2_nonnegative p u.1.2
  have hw4 := W4_nonnegative p u.1.2
  unfold quarticFunctional quarticEnergy
  linarith

/-- The actual functional is bounded below, even without compactness, once
    the low-energy estimate is proved. -/
theorem quartic_functional_positive_bound (p : Parameters) (Q E0 : ℝ)
    (hQ : 0 < Q) (hE0 : 0 < E0) (hL : LowEnergyLapse p Q E0) :
    ∃ a > 0, ∀ u : QuarticDomain p, a ≤ quarticFunctional p Q u := by
  have hp : 0 < mstar p*Q/4 := div_pos (mul_pos (mstar_positive p) hQ) (by norm_num)
  exact ⟨min E0 (mstar p*Q/4), lt_min hE0 hp, quartic_functional_gap p Q E0 hL⟩


/-- Real completeness, not a minimizer-existence assumption. -/
theorem infimum_witness_from_lower_bound {X : Type*} (E : X → ℝ)
    (hne : Nonempty X) (a : ℝ) (ha : ∀ x, a ≤ E x) :
    ∃ e ≥ a, SSZPaper.InfimumWitness E e := by
  let S : Set ℝ := Set.range E
  obtain ⟨x⟩ := hne
  have hs : S.Nonempty := ⟨E x, ⟨x, rfl⟩⟩
  have hlow : a ∈ lowerBounds S := by
    rintro z ⟨v, rfl⟩
    exact ha v
  have hb : BddBelow S := ⟨a, hlow⟩
  have hg : IsGLB S (sInf S) := isGLB_csInf hs hb
  refine ⟨sInf S, hg.2 hlow, ⟨?_, ?_⟩⟩
  · intro v
    exact hg.1 ⟨v, rfl⟩
  · intro eps heps
    by_contra hn
    have hh : sInf S + eps ∈ lowerBounds S := by
      rintro z ⟨v, rfl⟩
      exact le_of_not_gt (fun h => hn ⟨v, h⟩)
    linarith [hg.2 hh]

theorem flat_infimum_lower (p : Parameters) (Q : ℝ)
    (hne : Nonempty (FlatDomain p)) :
    ∃ e ≥ mstar p*Q, SSZPaper.InfimumWitness (flatFunctional p Q) e := by
  apply infimum_witness_from_lower_bound _ hne (mstar p*Q)
  intro f
  linarith [flat_functional_coercive p Q f, matterT_nonnegative f.1]

theorem capped_infimum_lower (p : Parameters) (cap Q : ℝ)
    (hne : Nonempty (CapDomain p cap)) :
    ∃ e ≥ mstar p*Real.exp (-cap)*Q,
      SSZPaper.InfimumWitness (capFunctional p cap Q) e := by
  apply infimum_witness_from_lower_bound _ hne (mstar p*Real.exp (-cap)*Q)
  intro u
  linarith [capped_functional_lower p cap Q u, matterT_nonnegative u.1.1,
    W2_nonnegative p u.1.2]

theorem quartic_positive_infimum_from_lapse (p : Parameters)
    (hne : Nonempty (QuarticDomain p))
    (hL : ∀ Q > 0, ∃ E0 > 0, LowEnergyLapse p Q E0) :
    QuarticPositiveInfimumTarget p := by
  intro Q hQ
  obtain ⟨E0, he, hl⟩ := hL Q hQ
  obtain ⟨a, ha, hb⟩ := quartic_functional_positive_bound p Q E0 hQ he hl
  obtain ⟨e, hea, hi⟩ := infimum_witness_from_lower_bound _ hne a hb
  exact ⟨e, lt_of_lt_of_le ha hea, hi⟩

/-- Zero exterior field is a legitimate profile (not a new physical axiom). -/
def vacuum : SegmentProfile where
  y := fun _ => 0
  grad := fun _ _ => 0
  yL6 := by simp
  gradL2 := by intro i; simp
  weak := by intro i test _ _; simp

theorem vacuum_weighted_norm (f : MatterProfile) :
    weightedNorm f vacuum = normSq f := by
  simp [weightedNorm, vacuum, normSq]

theorem vacuum_weighted_potential (p : Parameters) (f : MatterProfile) :
    weightedV p f vacuum = matterV p f := by
  simp [weightedV, vacuum, matterV]

theorem vacuum_field_energy (p : Parameters) :
    W2 p vacuum = 0 ∧ W4 p vacuum = 0 := by
  simp [W2, W4, fieldGradientSq, vacuum]

theorem vacuum_gravity_admissible (p : Parameters) (f : FlatDomain p) :
    GravityAdmissible p f.1 vacuum := by
  refine ⟨f.2, ?_, ?_, ?_, ?_⟩
  · simpa only [vacuum_weighted_norm] using f.2.1
  · simpa [vacuum] using f.2.2.1
  · simpa [vacuum] using f.2.2.2.2
  · have h0 : fieldGradientSq vacuum = fun _ => (0 : ℝ) := by
      funext x
      simp [fieldGradientSq, vacuum]
    rw [h0]
    exact MeasureTheory.integrable_zero _ ℝ volume

def flatToCap (p : Parameters) (cap : ℝ) (hc : 0 ≤ cap)
    (f : FlatDomain p) : CapDomain p cap :=
  ⟨(f.1, vacuum), ⟨vacuum_gravity_admissible p f, by
    apply Filter.Eventually.of_forall
    intro x
    simp [vacuum, hc]⟩⟩

def flatToQuartic (p : Parameters) (f : FlatDomain p) : QuarticDomain p :=
  ⟨(f.1, vacuum), ⟨vacuum_gravity_admissible p f, by
    simp [fieldGradientSq, vacuum]⟩⟩

theorem flatToCap_energy (p : Parameters) (cap Q : ℝ) (hc : 0 ≤ cap)
    (f : FlatDomain p) :
    capFunctional p cap Q (flatToCap p cap hc f) = flatFunctional p Q f := by
  change gravityEnergy p Q f.1 vacuum = flatEnergy p Q f.1
  simp [gravityEnergy, flatEnergy, vacuum_weighted_norm, vacuum_weighted_potential,
    (vacuum_field_energy p).1]

theorem flatToQuartic_energy (p : Parameters) (Q : ℝ) (f : FlatDomain p) :
    quarticFunctional p Q (flatToQuartic p f) = flatFunctional p Q f := by
  change quarticEnergy p Q f.1 vacuum = flatEnergy p Q f.1
  simp [quarticEnergy, gravityEnergy, flatEnergy, vacuum_weighted_norm,
    vacuum_weighted_potential, (vacuum_field_energy p).1, (vacuum_field_energy p).2]

theorem capped_infimum_le_flat (p : Parameters) (cap Q eC eF : ℝ)
    (hc : 0 ≤ cap)
    (hC : SSZPaper.InfimumWitness (capFunctional p cap Q) eC)
    (hF : SSZPaper.InfimumWitness (flatFunctional p Q) eF) :
    eC ≤ eF := by
  by_contra hn
  have he : 0 < (eC-eF)/2 := by linarith
  obtain ⟨f, hf⟩ := hF.2 ((eC-eF)/2) he
  have h := hC.1 (flatToCap p cap hc f)
  rw [flatToCap_energy] at h
  linarith

theorem quartic_infimum_le_flat (p : Parameters) (Q eR eF : ℝ)
    (hR : SSZPaper.InfimumWitness (quarticFunctional p Q) eR)
    (hF : SSZPaper.InfimumWitness (flatFunctional p Q) eF) :
    eR ≤ eF := by
  by_contra hn
  have he : 0 < (eR-eF)/2 := by linarith
  obtain ⟨f, hf⟩ := hF.2 ((eR-eF)/2) he
  have h := hR.1 (flatToQuartic p f)
  rw [flatToQuartic_energy] at h
  linarith


/-- The difficult Sobolev--Morrey estimate is isolated as an explicit
    cube bound on actual profiles. Its elementary consequences follow below. -/
def MorreyCubeBound (p : Parameters) (Q C : ℝ) : Prop :=
  ∀ u : QuarticDomain p, ∀ᵐ x ∂volume,
    (max 0 (1-Real.exp (u.1.2.y x/2)))^3 ≤ C*quarticFunctional p Q u

theorem lapse_from_cube_bound (y : ℝ)
    (h : (max 0 (1-Real.exp (y/2)))^3 ≤ (1/8 : ℝ)) :
    (1/4 : ℝ) ≤ Real.exp y := by
  let z : ℝ := max 0 (1-Real.exp (y/2))
  have hz : 0 ≤ z := le_max_left _ _
  have hz3 : z^3 ≤ (1/8 : ℝ) := h
  have hzle : z ≤ 1/2 := by
    by_contra hn
    have hg : 1/2 < z := lt_of_not_ge hn
    have hpos : 0 < (z-1/2)*(z^2+z/2+1/4) :=
      mul_pos (sub_pos.mpr hg) (by nlinarith [sq_nonneg z])
    nlinarith only [hz3, hpos]
  have h1 : 1-Real.exp (y/2) ≤ z := le_max_right _ _
  have he : 1/2 ≤ Real.exp (y/2) := by linarith
  have hs : (1/4 : ℝ) ≤ (Real.exp (y/2))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ Real.exp (y/2)+1/2 by linarith)]
  have heq : (Real.exp (y/2))^2 = Real.exp y := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rwa [heq] at hs

theorem morrey_cube_yields_lapse (p : Parameters) (Q C : ℝ)
    (hC : 0 < C) (hM : MorreyCubeBound p Q C) :
    LowEnergyLapse p Q (1/(8*C)) := by
  intro u hu
  have hmul := mul_le_mul_of_nonneg_left hu hC.le
  have heq : C*(1/(8*C)) = (1/8 : ℝ) := by
      field_simp [ne_of_gt hC]
  rw [heq] at hmul
  filter_upwards [hM u] with x hx
  exact lapse_from_cube_bound _ (hx.trans hmul)

theorem quartic_positive_infimum_from_morrey (p : Parameters)
    (hne : Nonempty (QuarticDomain p))
    (hM : ∀ Q > 0, ∃ C > 0, MorreyCubeBound p Q C) :
    QuarticPositiveInfimumTarget p := by
  apply quartic_positive_infimum_from_lapse p hne
  intro Q hQ
  obtain ⟨C, hC, h⟩ := hM Q hQ
  exact ⟨1/(8*C), by positivity, morrey_cube_yields_lapse p Q C hC h⟩

theorem collapse_target_from_sequence (p : Parameters)
    (seq : ℝ → ℕ → GravityDomain p)
    (hlim : ∀ Q > 0, Filter.Tendsto
      (fun n => gravityFunctional p Q (seq Q n)) Filter.atTop (nhds 0)) :
    UnboundedGravityCollapseTarget p := by
  apply collapse_target_from_profiles p
  intro Q hQ eps heps
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hlim Q hQ) eps heps
  have h := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_lt] at h
  exact ⟨seq Q N, h.2⟩

end SSZPaper.Korrektur.Analytic

#print axioms SSZPaper.Korrektur.Analytic.mstar_positive
#print axioms SSZPaper.Korrektur.Analytic.mstar_square
#print axioms SSZPaper.Korrektur.Analytic.density_nonnegative
#print axioms SSZPaper.Korrektur.Analytic.concrete_potential_lower
#print axioms SSZPaper.Korrektur.Analytic.concrete_potential_upper
#print axioms SSZPaper.Korrektur.Analytic.concrete_potential_nonnegative
#print axioms SSZPaper.Korrektur.Analytic.matterT_nonnegative
#print axioms SSZPaper.Korrektur.Analytic.fieldGradient_nonnegative
#print axioms SSZPaper.Korrektur.Analytic.W2_nonnegative
#print axioms SSZPaper.Korrektur.Analytic.W4_nonnegative
#print axioms SSZPaper.Korrektur.Analytic.flat_integrated_lower
#print axioms SSZPaper.Korrektur.Analytic.flat_integrated_upper
#print axioms SSZPaper.Korrektur.Analytic.flat_functional_coercive
#print axioms SSZPaper.Korrektur.Analytic.weighted_integrand_nonnegative
#print axioms SSZPaper.Korrektur.Analytic.weightedV_nonnegative
#print axioms SSZPaper.Korrektur.Analytic.weighted_integrand_lower
#print axioms SSZPaper.Korrektur.Analytic.weighted_integrated_lower
#print axioms SSZPaper.Korrektur.Analytic.gravity_energy_lower_of_lapse
#print axioms SSZPaper.Korrektur.Analytic.capped_functional_lower
#print axioms SSZPaper.Korrektur.Analytic.capped_functional_positive
#print axioms SSZPaper.Korrektur.Analytic.gravity_energy_strict_positive
#print axioms SSZPaper.Korrektur.Analytic.collapse_target_from_profiles
#print axioms SSZPaper.Korrektur.Analytic.quartic_functional_gap
#print axioms SSZPaper.Korrektur.Analytic.quartic_functional_positive_bound
#print axioms SSZPaper.Korrektur.Analytic.infimum_witness_from_lower_bound
#print axioms SSZPaper.Korrektur.Analytic.flat_infimum_lower
#print axioms SSZPaper.Korrektur.Analytic.capped_infimum_lower
#print axioms SSZPaper.Korrektur.Analytic.quartic_positive_infimum_from_lapse
#print axioms SSZPaper.Korrektur.Analytic.vacuum_weighted_norm
#print axioms SSZPaper.Korrektur.Analytic.vacuum_weighted_potential
#print axioms SSZPaper.Korrektur.Analytic.vacuum_field_energy
#print axioms SSZPaper.Korrektur.Analytic.vacuum_gravity_admissible
#print axioms SSZPaper.Korrektur.Analytic.flatToCap_energy
#print axioms SSZPaper.Korrektur.Analytic.flatToQuartic_energy
#print axioms SSZPaper.Korrektur.Analytic.capped_infimum_le_flat
#print axioms SSZPaper.Korrektur.Analytic.quartic_infimum_le_flat
#print axioms SSZPaper.Korrektur.Analytic.lapse_from_cube_bound
#print axioms SSZPaper.Korrektur.Analytic.morrey_cube_yields_lapse
#print axioms SSZPaper.Korrektur.Analytic.quartic_positive_infimum_from_morrey
#print axioms SSZPaper.Korrektur.Analytic.collapse_target_from_sequence
