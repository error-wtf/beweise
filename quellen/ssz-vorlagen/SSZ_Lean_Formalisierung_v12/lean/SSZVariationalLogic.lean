import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Order-theoretic consequences of variational bounds.
    All analytic premises remain explicit and are NOT postulated. -/

def GlobalMinimum {X : Type*} (E : X → ℝ) (x : X) : Prop :=
  ∀ z, E x ≤ E z

def InfimumWitness {X : Type*} (E : X → ℝ) (e : ℝ) : Prop :=
  (∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e+eps)

theorem infimum_witness_unique {X : Type*} (E : X → ℝ) (e d : ℝ)
    (he : InfimumWitness E e) (hd : InfimumWitness E d) :
    e=d := by
  apply le_antisymm
  · by_contra hn
    have hh : 0 < (e-d)/2 := by linarith
    obtain ⟨x,hx⟩ := hd.2 ((e-d)/2) hh
    linarith [he.1 x]
  · by_contra hn
    have hh : 0 < (d-e)/2 := by linarith
    obtain ⟨x,hx⟩ := he.2 ((d-e)/2) hh
    linarith [hd.1 x]

theorem minimizer_attains_infimum {X : Type*} (E : X → ℝ)
    (e : ℝ) (x : X) (he : InfimumWitness E e)
    (hm : GlobalMinimum E x) : E x=e := by
  have hl := he.1 x
  refine le_antisymm ?_ hl
  by_contra hn
  have hp : 0 < (E x-e)/2 := by linarith
  obtain ⟨z,hz⟩ := he.2 ((E x-e)/2) hp
  linarith [hm z]

theorem collapse_no_global_minimum {X : Type*} (E : X → ℝ)
    (hp : ∀ x, 0 < E x)
    (hc : ∀ eps > 0, ∃ x, E x < eps) :
    InfimumWitness E 0 ∧ ¬ ∃ x, GlobalMinimum E x := by
  constructor
  · constructor
    · intro x
      exact (hp x).le
    · intro eps he
      simpa using hc eps he
  · rintro ⟨x,hx⟩
    obtain ⟨z,hz⟩ := hc (E x) (hp x)
    exact (not_lt_of_ge (hx z)) hz

theorem lower_bound_excludes_zero_infimum {X : Type*} (E : X → ℝ)
    (a : ℝ) (ha : 0 < a) (h : ∀ x, a ≤ E x) :
    ¬ InfimumWitness E 0 := by
  intro hi
  obtain ⟨x,hx⟩ := hi.2 (a/2) (by linarith)
  linarith [h x]

theorem binding_is_upward_closed (e : ℝ → ℝ) (m q Q : ℝ)
    (hq : 0 < q) (hQ : q ≤ Q)
    (hmon : ∀ x y, 0 < x → x ≤ y → e y/y ≤ e x/x)
    (hb : e q < m*q) :
    e Q < m*Q := by
  have hp : 0 < Q := lt_of_lt_of_le hq hQ
  have h1 : e q/q < m := (div_lt_iff₀ hq).2 hb
  have h2 : e Q/Q < m := lt_of_le_of_lt (hmon q Q hq hQ) h1
  exact (div_lt_iff₀ hp).1 h2

theorem no_minimizer_below_threshold {X : Type*}
    (E : ℝ → X → ℝ) (m Q Qc : ℝ) (hQ : Q < Qc)
    (hfree : ∀ q, Q ≤ q → q < Qc → ∀ f, m*q ≤ E q f)
    (hscale : ∀ f q, Q < q → q < Qc → E Q f = m*Q →
      ∃ g, E q g < m*q) :
    ¬ ∃ f, E Q f = m*Q := by
  rintro ⟨f,hf⟩
  let q := (Q+Qc)/2
  have hq : Q < q := by dsimp [q]; linarith
  have hqc : q < Qc := by dsimp [q]; linarith
  obtain ⟨g,hg⟩ := hscale f q hq hqc hf
  exact (not_lt_of_ge (hfree q hq.le hqc g)) hg

theorem exact_threshold_mass_remainder (Q m E q e : ℝ)
    (hE : E=m*Q) (hrem : e+m*(Q-q)≤E)
    (hbound : m*q≤e) :
    e=m*q := by linarith

theorem strict_subadditivity_excludes_split (e : ℝ → ℝ) (Q q : ℝ)
    (hs : e Q < e q+e (Q-q))
    (hrem : e q+e (Q-q)≤e Q) : False := by linarith

theorem charge_sequence_transfer (I Q Qn : ℝ) (hI : I ≠ 0) :
    Qn^2/(4*I)-Q^2/(4*I)=(Qn-Q)*(Qn+Q)/(4*I) := by
  field_simp [hI] <;> ring


/-- Abstract Lyapunov argument. `hcompact` must be established for the
    actual PDE (e.g. by concentration compactness); it is not an axiom. -/
theorem conservation_stability {X : Type*} [MetricSpace X]
    (M : Set X) (E Q : X → ℝ) (flow : ℝ → X → X) (e q : ℝ)
    (hE : ∀ t x, E (flow t x)=E x)
    (hQ : ∀ t x, Q (flow t x)=Q x)
    (hnear : ∀ eta > 0, ∃ delta > 0, ∀ x,
      (∃ u ∈ M, dist x u < delta) →
      |E x-e| < eta ∧ |Q x-q| < eta)
    (hcompact : ∀ eps > 0, ∃ eta > 0, ∀ x,
      |E x-e| < eta → |Q x-q| < eta →
        ∃ u ∈ M, dist x u < eps) :
    ∀ eps > 0, ∃ delta > 0, ∀ x,
      (∃ u ∈ M, dist x u < delta) →
      ∀ t, ∃ u ∈ M, dist (flow t x) u < eps := by
  intro eps heps
  obtain ⟨eta,heta,hc⟩ := hcompact eps heps
  obtain ⟨delta,hdelta,hn⟩ := hnear eta heta
  refine ⟨delta,hdelta,?_⟩
  intro x hx t
  obtain ⟨h1,h2⟩ := hn x hx
  apply hc (flow t x)
  · rw [hE]; exact h1
  · rw [hQ]; exact h2

end SSZPaper

#print axioms SSZPaper.infimum_witness_unique
#print axioms SSZPaper.minimizer_attains_infimum
#print axioms SSZPaper.collapse_no_global_minimum
#print axioms SSZPaper.lower_bound_excludes_zero_infimum
#print axioms SSZPaper.binding_is_upward_closed
#print axioms SSZPaper.no_minimizer_below_threshold
#print axioms SSZPaper.exact_threshold_mass_remainder
#print axioms SSZPaper.strict_subadditivity_excludes_split
#print axioms SSZPaper.charge_sequence_transfer
#print axioms SSZPaper.conservation_stability
