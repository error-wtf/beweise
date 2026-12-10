import SSZClosureLogic

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SSZPaper.Analytic

/-! T01 FlatThresholdTarget – Beweisversuch "UntereSchranke".
    Eigenschaften des Infimumswerts der freien Energie:
    (1) untere Schranke mstar*Q fuer jeden Infimumszeugen, ohne
        Nichtleerheitsannahme;
    (2) strenge Positivitaet des Infimumswerts bei positiver Ladung;
    (3) obere Schranke m*Q aus einem konkreten Profil mit Energie hoechstens m*Q;
    (4) die erste Zielklausel erzwingt eine nichtleere zulaessige Klasse.
    Keiner dieser Saetze ist in den Typlisten enthalten (geprueft am
    10.12.2026 gegen SSZ-GM.txt; `flat_infimum_lower` liefert nur die
    Existenz eines Zeugen >= mstar*Q unter der Annahme Nonempty). -/

theorem t01_flat_infimum_at_least_mstar (p : Parameters) (Q e : ℝ)
    (hi : SSZPaper.InfimumWitness (flatFunctional p Q) e) :
    mstar p * Q ≤ e := by
  by_contra hn
  have hgap : 0 < (mstar p * Q - e) / 2 := by linarith
  obtain ⟨x, hx⟩ := hi.2 ((mstar p * Q - e) / 2) hgap
  have hlow : mstar p * Q ≤ flatFunctional p Q x := by
    linarith [flat_functional_coercive p Q x, matterT_nonnegative x.1]
  linarith

theorem t01_flat_infimum_positive (p : Parameters) (Q e : ℝ) (hQ : 0 < Q)
    (hi : SSZPaper.InfimumWitness (flatFunctional p Q) e) :
    0 < e := by
  have h1 := t01_flat_infimum_at_least_mstar p Q e hi
  have h2 := mstar_positive p
  have h3 : 0 < mstar p * Q := mul_pos h2 hQ
  linarith

theorem t01_flat_infimum_le_of_profile (p : Parameters) (Q e : ℝ)
    (hi : SSZPaper.InfimumWitness (flatFunctional p Q) e) (f : FlatDomain p)
    (hf : flatFunctional p Q f ≤ p.m * Q) :
    e ≤ p.m * Q :=
  le_trans (hi.1 f) hf

theorem t01_witness_implies_nonempty (p : Parameters) (e : ℝ → ℝ)
    (h : ∀ Q > 0, SSZPaper.InfimumWitness (flatFunctional p Q) (e Q)) :
    Nonempty (FlatDomain p) := by
  obtain ⟨x, -⟩ := (h 1 one_pos).2 1 one_pos
  exact ⟨x⟩

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.t01_flat_infimum_at_least_mstar
#print axioms SSZPaper.Analytic.t01_flat_infimum_positive
#print axioms SSZPaper.Analytic.t01_flat_infimum_le_of_profile
#print axioms SSZPaper.Analytic.t01_witness_implies_nonempty
