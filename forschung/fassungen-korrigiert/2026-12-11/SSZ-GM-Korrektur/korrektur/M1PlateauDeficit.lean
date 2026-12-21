import korrektur.M1PlateauAsymptotic

/-! T09: Endliches Plateau genau bei beschränktem Defizit und Existenz
von Minimierern unterhalb der asymptotischen Energie. Beide Bedingungen
bleiben analytische Beweisziele. -/

set_option autoImplicit false

namespace PlateauCriterion
variable {X : Type*} (J H : X → ℝ) (hJ : ∀ x, 0 < J x)
include hJ in
theorem threshold (E Q e : ℝ)
    (inf : ∀ b : ℝ, b ≤ e ↔ ∀ x, b ≤ Q^2 / (4 * J x) + H x)
    (upper : e ≤ E) :
    e = E ↔ ∀ x, 4 * J x * (E - H x) ≤ Q^2 := by
  rw [le_antisymm_iff, and_iff_right upper, inf]
  apply forall_congr'
  intro x
  rw [← sub_le_iff_le_add, le_div_iff₀ (mul_pos (by norm_num) (hJ x)), mul_comm]
include hJ in
theorem finite (E : ℝ) (e : ℝ → ℝ)
    (inf : ∀ Q > 0, ∀ b : ℝ, b ≤ e Q ↔ ∀ x, b ≤ Q^2 / (4 * J x) + H x)
    (upper : ∀ Q > 0, e Q ≤ E) :
    (∃ Q > 0, e Q = E) ↔ ∃ B : ℝ, ∀ x, 4 * J x * (E - H x) ≤ B := by
  constructor
  · rintro ⟨Q,hQ,h⟩
    exact ⟨Q^2, (threshold J H hJ E Q _ (inf Q hQ) (upper Q hQ)).mp h⟩
  · rintro ⟨B,h⟩
    have hp : 0 < |B| + 1 := by positivity
    refine ⟨_, hp, (threshold J H hJ E _ _ (inf _ hp) (upper _ hp)).mpr fun x => ?_⟩
    exact (h x).trans (by nlinarith [le_abs_self B, abs_nonneg B, sq_nonneg |B|])

end PlateauCriterion

open SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau
namespace SSZ.M1

/-- Endliche Sättigung ohne Annahme der Existenz von Minimierern. -/
theorem saturation_iff_deficit (p : Parameters) :
    (∃ Q > 0, quarticInfimum p Q = asymptoticPlateau p) ↔
      ∃ B : ℝ, ∀ u, 4 * J4 p u * (asymptoticPlateau p - H4 p u) ≤ B := by
  have inf : ∀ Q > 0, ∀ b : ℝ, b ≤ quarticInfimum p Q ↔
      ∀ u, b ≤ Q^2 / (4 * J4 p u) + H4 p u := by
    intro Q hQ b
    have hw := quarticInfimum_witness p hQ
    have iden : ∀ u, quarticFunctional p Q u = Q^2 / (4 * J4 p u) + H4 p u :=
      concrete_energy_identity p Q
    constructor
    · exact fun hb u => (hb.trans (hw.1 u)).trans_eq (iden u)
    · intro h
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨u,hu⟩ := hw.2 ε hε
      have hb := (h u).trans_eq (iden u).symm
      linarith
  exact PlateauCriterion.finite _ _ (concrete_J_positive p)
    (asymptoticPlateau p) (quarticInfimum p) inf
    (fun _ h => quarticInfimum_le_asymptoticPlateau p h)

/-- Exakte Zerlegung des unveränderten Zieltyps, einschließlich der Rückrichtung. -/
theorem finitePlateauTarget_iff (p : Parameters) :
    FinitePlateauTarget p ↔
    (∃ B : ℝ, ∀ u, 4 * J4 p u * (asymptoticPlateau p - H4 p u) ≤ B) ∧
    (∀ Q > 0, quarticInfimum p Q < asymptoticPlateau p →
      ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u) := by
  rw [← saturation_iff_deficit]
  constructor
  · rintro ⟨E, _, q, hq, e, hw, _, below, above, _⟩
    have eq (Q : ℝ) (hQ : 0 < Q) : quarticInfimum p Q = e Q :=
      quarticInfimum_eq_of_witness p hQ (hw Q hQ)
    have cap : asymptoticPlateau p ≤ E := by
      unfold asymptoticPlateau
      apply csSup_le
      · exact ⟨quarticInfimum p q, q, hq, rfl⟩
      · rintro _ ⟨Q, hQ, rfl⟩
        rw [eq Q hQ]
        rcases lt_or_ge Q q with h | h
        · exact (below Q hQ h).1.le
        · exact (above Q h).le
    refine ⟨⟨q, hq, le_antisymm (quarticInfimum_le_asymptoticPlateau p hq) ?_⟩, ?_⟩
    · rwa [eq q hq, above q le_rfl]
    · intro Q hQ h
      apply (below Q hQ ?_).2
      by_contra! hge
      rw [eq Q hQ, above Q hge] at h
      exact (not_lt_of_ge cap) h
  · rintro ⟨⟨Q,hQ,he⟩, submin⟩
    exact finite_plateau_target_of_Qbar_and_submin p hQ he.ge submin

/-- Quadratische Abschätzung für den Materieterm T und den Abstand d = E* - W. -/
theorem deficit_of_weighted_bound {J T d B : ℝ} (hj : 0 < J) (ht : 0 < T)
    (h : J * d^2 ≤ B * T) : 4 * J * (d - T) ≤ B := by
  apply le_of_mul_le_mul_right _ ht
  nlinarith [mul_nonneg hj.le (sq_nonneg (d - 2*T))]

end SSZ.M1

#print axioms SSZ.M1.saturation_iff_deficit
#print axioms SSZ.M1.finitePlateauTarget_iff
#print axioms SSZ.M1.deficit_of_weighted_bound
