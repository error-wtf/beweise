import korrektur.SSZQuarticGlobal
import SSZVariationalLogic

set_option autoImplicit false
noncomputable section

namespace SSZPaper.Korrektur.Plateau

/-- Energy as a function of squared charge. -/
def energy {X : Type*} (J H : X → ℝ) (s : ℝ) (x : X) : ℝ :=
  s / (4 * J x) + H x

theorem affine_energy {X : Type*} (J H : X → ℝ) (s t a : ℝ) (x : X)
    (hJ : J x ≠ 0) :
    energy J H (a*s+(1-a)*t) x =
      a*energy J H s x+(1-a)*energy J H t x := by
  unfold energy
  field_simp [hJ]; ring

theorem infimum_monotone {X : Type*} (J H : X → ℝ) (s t e d : ℝ)
    (hJ : ∀ x, 0 < J x) (hst : s ≤ t)
    (he : InfimumWitness (energy J H s) e)
    (hd : InfimumWitness (energy J H t) d) : e ≤ d := by
  by_contra hn
  obtain ⟨x,hx⟩ := hd.2 ((e-d)/2) (by linarith)
  have h := div_le_div_of_nonneg_right hst (show 0 ≤ 4*J x by nlinarith [hJ x])
  have hl := he.1 x
  unfold energy at hx hl
  linarith

theorem infimum_concave {X : Type*} (J H : X → ℝ) (s t a e d k : ℝ)
    (hJ : ∀ x, 0 < J x) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (he : InfimumWitness (energy J H s) e)
    (hd : InfimumWitness (energy J H t) d)
    (hk : InfimumWitness (energy J H (a*s+(1-a)*t)) k) :
    a*e+(1-a)*d ≤ k := by
  by_contra hn
  obtain ⟨x,hx⟩ := hk.2 ((a*e+(1-a)*d-k)/2) (by linarith)
  rw [affine_energy J H s t a x (hJ x).ne'] at hx
  have h1 := mul_le_mul_of_nonneg_left (he.1 x) ha
  have h2 := mul_le_mul_of_nonneg_left (hd.1 x) (sub_nonneg.mpr ha1)
  linarith

theorem secant_controls_charge_term {X : Type*} (J H : X → ℝ)
    (s t e : ℝ) (x : X)
    (he : InfimumWitness (energy J H t) e) :
    (s-t)/(4*J x) ≤ energy J H s x-e := by
  have hh := he.1 x
  unfold energy at *
  have heq : (s-t)/(4*J x) = s/(4*J x)-t/(4*J x) := by
    rw [sub_div]
  rw [heq]
  linarith

theorem plateau_excludes_attainment {X : Type*} (J H : X → ℝ)
    (s t E : ℝ) (hJ : ∀ x, 0 < J x) (hst : t < s)
    (ht : InfimumWitness (energy J H t) E)
    (hs : InfimumWitness (energy J H s) E) :
    ¬ ∃ x, GlobalMinimum (energy J H s) x := by
  rintro ⟨x,hx⟩
  have hval := minimizer_attains_infimum (energy J H s) E x hs hx
  have hh := secant_controls_charge_term J H s t E x ht
  have hp : 0 < (s-t)/(4*J x) := by
    have h1 : 0 < s - t := by linarith
    have h2 : 0 < 4*J x := by nlinarith [hJ x]
    exact div_pos h1 h2
  linarith

/-- Core replacement estimate, on the inner range r ≤ Δ/(2A). -/
theorem core_gap_inner (A B Δ r z : ℝ)
    (hr : 0 < r)
    (hrange : 2*A*r ≤ Δ) (hcore : Δ ≤ A*r+B*z/r) :
    Δ*r ≤ 2*B*z := by
  have h := (le_div_iff₀ hr).mp (show Δ-A*r ≤ B*z/r by linarith)
  have h' := mul_le_mul_of_nonneg_right hrange hr.le
  nlinarith

theorem core_gap_outer (A B Δ z : ℝ)
    (hA : 0 < A)
    (h : Δ*(Δ/(2*A)) ≤ 2*B*z) :
    Δ^2 ≤ 4*A*B*z := by
  have hden : 0 < 2*A := by positivity
  have heq : Δ*(Δ/(2*A)) = Δ^2/(2*A) := by ring
  rw [heq] at h
  have hh := (div_le_iff₀ hden).mp h
  nlinarith

/-- Combines the two independently bounded pieces of J. -/
theorem hardy_gap_combination (Δ J Js Jw T V A B μ C : ℝ)
    (hμ : 0 < μ) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hJ : J = Js+Jw)
    (hs : Δ^2*Js ≤ 16*B^2*T)
    (hw : μ^2*Δ^2*Jw ≤ 4*A*B*V)
    (hC1 : 16*B^2 ≤ C^2)
    (hC2 : 4*A*B ≤ μ^2*C^2) :
    Δ^2*J ≤ C^2*(T+V) := by
  have h1 := mul_le_mul_of_nonneg_right hC1 hT
  have h2 := mul_le_mul_of_nonneg_right hC2 hV
  have h3 : μ^2*(Δ^2*Jw) ≤ μ^2*(C^2*V) := by
    calc
      _ = μ^2*Δ^2*Jw := by ring
      _ ≤ 4*A*B*V := hw
      _ ≤ (μ^2*C^2)*V := h2
      _ = _ := by ring
  have h4 : Δ^2*Jw ≤ C^2*V :=
    le_of_mul_le_mul_left h3 (by positivity)
  rw [hJ]
  nlinarith

/-- AM-GM in polynomial form, avoiding square roots. -/
theorem matter_energy_gap (Q C Δ J L : ℝ)
    (hQ : 0 ≤ Q) (hC : 0 < C) (hΔ : 0 ≤ Δ)
    (hJ : 0 < J) (hL : 0 ≤ L)
    (hgap : Δ^2*J ≤ C^2*L) :
    Q*Δ ≤ C*(Q^2/(4*J)+L) := by
  have _hQ := hQ
  have _hΔ := hΔ
  have he : 0 ≤ Q^2/(4*J)+L := by positivity
  have hK : 4*J*(Q^2/(4*J)) = Q^2 := by field_simp [hJ.ne']
  have hsq : Q^2*L ≤ J*(Q^2/(4*J)+L)^2 := by
    calc
      _ = 4*J*(Q^2/(4*J))*L := by rw [hK]
      _ ≤ _ := by
        nlinarith [mul_nonneg hJ.le (sq_nonneg (Q^2/(4*J)-L))]
  have hmul := mul_le_mul_of_nonneg_left hgap (sq_nonneg Q)
  have hmul2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg C)
  have hs : J*(Q*Δ)^2 ≤ J*(C*(Q^2/(4*J)+L))^2 := by
    calc
      _ = Q^2*(Δ^2*J) := by ring
      _ ≤ Q^2*(C^2*L) := hmul
      _ = C^2*(Q^2*L) := by ring
      _ ≤ C^2*(J*(Q^2/(4*J)+L)^2) := hmul2
      _ = _ := by ring
  have hs' := le_of_mul_le_mul_left hs hJ
  by_contra hn
  have hlt : C*(Q^2/(4*J)+L) < Q*Δ := lt_of_not_ge hn
  have hpos : 0 < Q*Δ+C*(Q^2/(4*J)+L) := by
    linarith [mul_nonneg hC.le he, mul_nonneg hQ hΔ]
  have hbad := mul_pos (sub_pos.mpr hlt) hpos
  nlinarith

theorem plateau_lower_bound (Q C E W M : ℝ)
    (hC : 0 < C) (hQ : C ≤ Q) (hW : W < E)
    (hM : Q*(E-W) ≤ C*M) : E ≤ W+M := by
  have h := mul_le_mul_of_nonneg_right hQ (show 0 ≤ E-W by linarith)
  have hh : C*(E-W) ≤ C*M := h.trans hM
  have := le_of_mul_le_mul_left hh hC
  linarith

theorem plateau_strict_bound (Q C E W M : ℝ)
    (hC : 0 < C) (hQ : C < Q) (hW : W < E)
    (hM : Q*(E-W) ≤ C*M) : E < W+M := by
  have h := mul_lt_mul_of_pos_right hQ (show 0 < E-W by linarith)
  have hh : C*(E-W) < C*M := h.trans_le hM
  have := lt_of_mul_lt_mul_left hh hC.le
  linarith

theorem plateau_from_upper_and_lower {X : Type*} (E : X → ℝ)
    (e C : ℝ) (he : InfimumWitness E e)
    (hl : ∀ x, C ≤ E x) (hu : e ≤ C) : e = C := by
  apply le_antisymm hu
  by_contra hn
  obtain ⟨x,hx⟩ := he.2 ((C-e)/2) (by linarith)
  linarith [hl x]


open SSZPaper.Korrektur.Analytic

def J4 (p : Parameters) (u : QuarticDomain p) : ℝ :=
  weightedNorm u.1.1 u.1.2

def H4 (p : Parameters) (u : QuarticDomain p) : ℝ :=
  matterT u.1.1 + weightedV p u.1.1 u.1.2 + W2 p u.1.2 + W4 p u.1.2

theorem concrete_J_positive (p : Parameters) (u : QuarticDomain p) :
    0 < J4 p u := u.2.1.2.1

theorem concrete_energy_identity (p : Parameters) (Q : ℝ) (u : QuarticDomain p) :
    quarticFunctional p Q u = energy (J4 p) (H4 p) (Q^2) u := by
  unfold quarticFunctional quarticEnergy gravityEnergy energy J4 H4
  ring

theorem concrete_plateau_no_minimum (p : Parameters) (q Q E : ℝ)
    (hq : 0 < q) (hQ : q < Q)
    (heq : InfimumWitness (quarticFunctional p q) E)
    (heQ : InfimumWitness (quarticFunctional p Q) E) :
    ¬ ∃ u, GlobalMinimum (quarticFunctional p Q) u := by
  have ht : InfimumWitness (energy (J4 p) (H4 p) (q^2)) E := by
    have h : quarticFunctional p q = energy (J4 p) (H4 p) (q^2) :=
      funext (concrete_energy_identity p q)
    rw [← h]
    exact heq
  have hs : InfimumWitness (energy (J4 p) (H4 p) (Q^2)) E := by
    have h : quarticFunctional p Q = energy (J4 p) (H4 p) (Q^2) :=
      funext (concrete_energy_identity p Q)
    rw [← h]
    exact heQ
  have hsq : q^2 < Q^2 := by
    have h := mul_pos (sub_pos.mpr hQ) (show 0 < Q+q by linarith)
    nlinarith
  have h := plateau_excludes_attainment (J4 p) (H4 p) (Q^2) (q^2) E
    (concrete_J_positive p) hsq ht hs
  have he : quarticFunctional p Q = energy (J4 p) (H4 p) (Q^2) :=
    funext (concrete_energy_identity p Q)
  rw [← he] at h
  exact h

/-- Additional target, not a proof or an axiom. Does not replace the original
    eight analytic targets. The identification with point capacity is separate. -/
def FinitePlateauTarget (p : Parameters) : Prop :=
  ∃ EStar > 0, ∃ QStar > 0, ∃ e : ℝ → ℝ,
    (∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q)) ∧
    (EStar / p.m < QStar) ∧
    (∀ Q, 0 < Q → Q < QStar →
      e Q < EStar ∧ ∃ u, GlobalMinimum (quarticFunctional p Q) u) ∧
    (∀ Q, QStar ≤ Q → e Q = EStar) ∧
    (∀ Q, QStar < Q → ¬ ∃ u, GlobalMinimum (quarticFunctional p Q) u)

end SSZPaper.Korrektur.Plateau

#print axioms SSZPaper.Korrektur.Plateau.affine_energy
#print axioms SSZPaper.Korrektur.Plateau.infimum_monotone
#print axioms SSZPaper.Korrektur.Plateau.infimum_concave
#print axioms SSZPaper.Korrektur.Plateau.secant_controls_charge_term
#print axioms SSZPaper.Korrektur.Plateau.plateau_excludes_attainment
#print axioms SSZPaper.Korrektur.Plateau.core_gap_inner
#print axioms SSZPaper.Korrektur.Plateau.core_gap_outer
#print axioms SSZPaper.Korrektur.Plateau.hardy_gap_combination
#print axioms SSZPaper.Korrektur.Plateau.matter_energy_gap
#print axioms SSZPaper.Korrektur.Plateau.plateau_lower_bound
#print axioms SSZPaper.Korrektur.Plateau.plateau_strict_bound
#print axioms SSZPaper.Korrektur.Plateau.plateau_from_upper_and_lower
#print axioms SSZPaper.Korrektur.Plateau.concrete_J_positive
#print axioms SSZPaper.Korrektur.Plateau.concrete_energy_identity
#print axioms SSZPaper.Korrektur.Plateau.concrete_plateau_no_minimum
