import korrektur.SSZEnergyBridges

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace SSZPaper.Korrektur

/-- Approximating sequences follow from the exact infimum-witness definition,
    without assuming an attained minimum. -/
theorem minimizing_sequence_from_witness {X : Type*} (E : X → ℝ) (e : ℝ)
    (he : InfimumWitness E e) :
    ∃ seq : ℕ → X, Analytic.MinimizingSequence E e seq := by
  classical
  have hex : ∀ n : ℕ, ∃ x : X, E x < e + 1 / ((n : ℝ) + 1) := by
    intro n
    exact he.2 _ (by positivity)
  choose seq hseq using hex
  refine ⟨seq, he, ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro eps heps
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / eps)
  refine ⟨N, ?_⟩
  intro n hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) + 1 := by positivity
  have hsmall : 1 / ((n : ℝ) + 1) < eps := by
    apply (div_lt_iff₀ hden).2
    have hh := (div_lt_iff₀ heps).1 hN
    calc
      (1 : ℝ) < (N : ℝ) * eps := hh
      _ ≤ ((n : ℝ) + 1) * eps :=
        mul_le_mul_of_nonneg_right (by linarith) heps.le
      _ = eps * ((n : ℝ) + 1) := mul_comm _ _
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (he.1 (seq n)))]
  linarith [hseq n]

/-- A strictly smaller energy/charge quotient at the total charge
    rules out splitting into two nonzero charges. -/
theorem strict_subadditive_of_ratio (e : ℝ → ℝ) (q r : ℝ)
    (hq : 0 < q) (hr : 0 < r)
    (h1 : e (q+r)/(q+r) < e q/q)
    (h2 : e (q+r)/(q+r) < e r/r) :
    e (q+r) < e q+e r := by
  have h1' := (lt_div_iff₀ hq).1 h1
  have h2' := (lt_div_iff₀ hr).1 h2
  have hh : e (q+r)/(q+r)*(q+r) < e q+e r := by linarith
  rw [div_mul_cancel₀ _ (ne_of_gt (add_pos hq hr))] at hh
  exact hh

/-- Pure order-theoretic phase boundary. The local left extension premise
    is supplied by continuity of the actual variational infimum. -/
theorem positive_binding_phase_boundary (e : ℝ → ℝ) (m qmin : ℝ)
    (hmin : 0 < qmin)
    (hfree : ∀ q > 0, e q ≤ m*q)
    (hsmall : ∀ q, 0 < q → q ≤ qmin → m*q ≤ e q)
    (hlarge : ∃ q > 0, e q < m*q)
    (hup : ∀ q r, 0 < q → q ≤ r → e q < m*q → e r < m*r)
    (hleft : ∀ q, 0 < q → e q < m*q →
      ∃ r, 0 < r ∧ r < q ∧ e r < m*r) :
    ∃ qc ≥ qmin,
      (∀ q, 0 < q → q ≤ qc → e q = m*q) ∧
      (∀ q, qc < q → e q < m*q) := by
  have _hmin := hmin
  let S : Set ℝ := {q | 0 < q ∧ e q < m*q}
  obtain ⟨w, hw, hw'⟩ := hlarge
  have hne : S.Nonempty := ⟨w, hw, hw'⟩
  have hlo : qmin ∈ lowerBounds S := by
    intro q hq
    change 0 < q ∧ e q < m*q at hq
    by_contra hn
    exact (not_lt_of_ge (hsmall q hq.1 (le_of_lt (lt_of_not_ge hn)))) hq.2
  have hb : BddBelow S := ⟨qmin, hlo⟩
  have hg : IsGLB S (sInf S) := isGLB_csInf hne hb
  have hqc : qmin ≤ sInf S := hg.2 hlo
  refine ⟨sInf S, hqc, ?_, ?_⟩
  · intro q hq hle
    apply le_antisymm (hfree q hq)
    by_contra hn
    have hbind : e q < m*q := lt_of_not_ge hn
    obtain ⟨r, hr, hrq, hrb⟩ := hleft q hq hbind
    have hrs : r ∈ S := ⟨hr, hrb⟩
    have hh := hg.1 hrs
    linarith
  · intro q hq
    have hex : ∃ r ∈ S, r < q := by
      by_contra hn
      have hh : q ∈ lowerBounds S := by
        intro r hr
        exact le_of_not_gt (fun h => hn ⟨r, hr, h⟩)
      exact (not_le_of_gt hq) (hg.2 hh)
    obtain ⟨r, hr, hrq⟩ := hex
    change 0 < r ∧ e r < m*r at hr
    exact hup r q hr.1 hrq.le hr.2

/-- Explicit algebraic binding certificate, using the remainder estimate
    proved for the C1 profiles in the analytic dossier. -/
theorem negative_linear_dominates (base a B R E : ℝ)
    (hR : 0 < R)
    (hsize : B < a*R)
    (hE : E ≤ base-a/R+B/R^2) :
    E < base := by
  have hR2 : 0 < R^2 := by positivity
  have hdiff : B/R^2 < a/R := by
    apply (div_lt_iff₀ hR2).2
    have heq : a/R*R^2 = a*R := by
        field_simp [ne_of_gt hR]
    rwa [heq]
  linarith

/-- The upper clipping is inactive under a two-sided small-amplitude bound. -/
theorem clipped_exp_lapse_bounds (y : ℝ)
    (h : |min 1 (Real.exp (y/2)-1)| ≤ (1/2 : ℝ)) :
    (1/4 : ℝ) ≤ Real.exp y ∧ Real.exp y ≤ (9/4 : ℝ) := by
  have hclip : Real.exp (y/2)-1 ≤ 1 := by
    by_contra hn
    have hm : min 1 (Real.exp (y/2)-1) = 1 :=
      min_eq_left (le_of_lt (lt_of_not_ge hn))
    rw [hm, abs_one] at h
    norm_num at h
  rw [min_eq_right hclip, abs_le] at h
  have hl : (1/2 : ℝ) ≤ Real.exp (y/2) := by linarith [h.1]
  have hu : Real.exp (y/2) ≤ (3/2 : ℝ) := by linarith [h.2]
  have hpos := (Real.exp_pos (y/2)).le
  have h1 : (1/4 : ℝ) ≤ (Real.exp (y/2))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl)
      (show 0 ≤ Real.exp (y/2)+1/2 by linarith)]
  have h2 : (Real.exp (y/2))^2 ≤ (9/4 : ℝ) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hu)
      (show 0 ≤ Real.exp (y/2)+3/2 by linarith)]
  have heq : (Real.exp (y/2))^2 = Real.exp y := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [heq] at h1 h2
  exact ⟨h1, h2⟩

theorem clipped_cube_implies_two_sided_lapse (y : ℝ)
    (h : |min 1 (Real.exp (y/2)-1)|^3 ≤ (1/8 : ℝ)) :
    (1/4 : ℝ) ≤ Real.exp y ∧ Real.exp y ≤ (9/4 : ℝ) := by
  apply clipped_exp_lapse_bounds
  by_contra hn
  let z : ℝ := |min 1 (Real.exp (y/2)-1)|
  have hz : (1/2 : ℝ) < z := lt_of_not_ge hn
  have hp : 0 < (z-1/2)*(z^2+z/2+1/4) :=
    mul_pos (sub_pos.mpr hz) (by nlinarith [sq_nonneg z])
  have hc : z^3 ≤ (1/8 : ℝ) := h
  nlinarith only [hp, hc]

namespace Analytic

/-- Exact, two-sided profile-level input. This is a proposition, not an axiom.
    Its analytic proof is given in section 8 of the V3 dossier. -/
def TwoSidedMorreyCubeBound (p : Parameters) (Q C : ℝ) : Prop :=
  ∀ u : QuarticDomain p, ∀ᵐ x ∂volume,
    |min 1 (Real.exp (u.1.2.y x/2)-1)|^3 ≤ C*quarticFunctional p Q u

theorem two_sided_lapse_from_morrey (p : Parameters) (Q C : ℝ)
    (hC : 0 < C) (hM : TwoSidedMorreyCubeBound p Q C)
    (u : QuarticDomain p) (hE : quarticFunctional p Q u ≤ 1/(8*C)) :
    ∀ᵐ x ∂volume, (1/4 : ℝ) ≤ Real.exp (u.1.2.y x) ∧
      Real.exp (u.1.2.y x) ≤ (9/4 : ℝ) := by
  have hh := mul_le_mul_of_nonneg_left hE hC.le
  have heq : C*(1/(8*C)) = (1/8 : ℝ) := by
      field_simp [ne_of_gt hC]
  rw [heq] at hh
  filter_upwards [hM u] with x hx
  exact clipped_cube_implies_two_sided_lapse _ (hx.trans hh)

/-- The compactness target implies existence at each strictly bound flat
    charge. It does not assert compactness at the threshold. -/
theorem flat_minimum_from_compactness (p : Parameters) (Q e : ℝ)
    (hQ : 0 < Q) (hb : e < p.m*Q)
    (hi : InfimumWitness (flatFunctional p Q) e)
    (hc : FlatCompactnessTarget p) :
    ∃ f, GlobalMinimum (flatFunctional p Q) f := by
  obtain ⟨seq, hs⟩ := minimizing_sequence_from_witness _ _ hi
  obtain ⟨f, _, _, _, hm, _⟩ := hc Q hQ e hb seq hs
  exact ⟨f, hm⟩

/-- The full cap-existence target follows from profile nonemptiness,
    an actual binding test profile, and the separately stated compactness
    target. Neither compactness nor the test profile is assumed globally. -/
theorem cap_existence_from_compactness (p : Parameters)
    (hne : ∀ cap > 0, Nonempty (CapDomain p cap))
    (hbind : ∀ cap > 0, ∀ Q > 0, ∃ u : CapDomain p cap,
      capFunctional p cap Q u < p.m*Q)
    (hc : CapCompactnessTarget p) :
    CappedGravityExistenceTarget p := by
  intro cap hcap Q hQ
  obtain ⟨e, he, hi⟩ := capped_infimum_lower p cap Q (hne cap hcap)
  obtain ⟨u, hu⟩ := hbind cap hcap Q hQ
  have hb := lt_of_le_of_lt (hi.1 u) hu
  obtain ⟨seq, hs⟩ := minimizing_sequence_from_witness _ _ hi
  obtain ⟨v, _, _, _, hm, _⟩ := hc cap hcap Q hQ e seq hs
  exact ⟨e, hi, he, hb, v, hm⟩

/-- Both quartic existence and compactness must still be established by
    the profile-level analytic arguments, rather than encoded as axioms. -/
theorem quartic_existence_from_compactness (p : Parameters)
    (hp : QuarticPositiveInfimumTarget p)
    (hbind : ∀ Q > 0, ∃ u : QuarticDomain p,
      quarticFunctional p Q u < p.m*Q)
    (hc : QuarticCompactnessTarget p) :
    QuarticSmallChargeTarget p := by
  obtain ⟨Q0, hQ0, hc'⟩ := hc
  refine ⟨Q0, hQ0, ?_⟩
  intro Q hQ hsmall
  obtain ⟨e, he, hi⟩ := hp Q hQ
  obtain ⟨u, hu⟩ := hbind Q hQ
  have hb := lt_of_le_of_lt (hi.1 u) hu
  obtain ⟨seq, hs⟩ := minimizing_sequence_from_witness _ _ hi
  obtain ⟨v, _, _, _, hm, _, _⟩ :=
    hc' Q hQ hsmall e seq hs
  exact ⟨e, hi, he, hb, v, hm⟩

end Analytic
end SSZPaper.Korrektur

#print axioms SSZPaper.Korrektur.minimizing_sequence_from_witness
#print axioms SSZPaper.Korrektur.strict_subadditive_of_ratio
#print axioms SSZPaper.Korrektur.positive_binding_phase_boundary
#print axioms SSZPaper.Korrektur.negative_linear_dominates
#print axioms SSZPaper.Korrektur.clipped_exp_lapse_bounds
#print axioms SSZPaper.Korrektur.clipped_cube_implies_two_sided_lapse
#print axioms SSZPaper.Korrektur.Analytic.two_sided_lapse_from_morrey
#print axioms SSZPaper.Korrektur.Analytic.flat_minimum_from_compactness
#print axioms SSZPaper.Korrektur.Analytic.cap_existence_from_compactness
#print axioms SSZPaper.Korrektur.Analytic.quartic_existence_from_compactness
