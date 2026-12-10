import SSZPaperAll

set_option autoImplicit false

/-! T09 Beweisversuch V04 (Reproduktionen, Kategorie (b)):
    Die sechs abstrakten Plateau-Saetze aus SSZQuarticPlateau.lean
    (affine_energy, infimum_monotone, infimum_concave,
    secant_controls_charge_term, plateau_excludes_attainment,
    plateau_from_upper_and_lower) werden mit Aussagen-identischen
    Kopien (eigene Definition `energyX` statt `SSZPaper.Plateau.energy`)
    und neu geschriebenen Beweisen reproduziert. Zweck: bestaetigen,
    dass diese Saetze in der Bauumgebung elaborieren, kernelgeprueft
    sind und nur die Standardaxiome benutzen. Keine neuen Aussagen. -/

namespace T09V04

open SSZPaper

/-- Energie als Funktion des quadrierten Wertes s (eigene Kopie von
    `SSZPaper.Plateau.energy`, um Reproduktion von Quelltext zu trennen). -/
noncomputable def energyX {X : Type*} (J H : X → ℝ) (s : ℝ) (x : X) : ℝ :=
  s / (4 * J x) + H x

theorem affine_energy {X : Type*} (J H : X → ℝ) (s t a : ℝ) (x : X)
    (hJ : J x ≠ 0) :
    energyX J H (a*s+(1-a)*t) x =
      a*energyX J H s x+(1-a)*energyX J H t x := by
  unfold energyX
  field_simp [hJ]
  ring

theorem infimum_monotone {X : Type*} (J H : X → ℝ) (s t e d : ℝ)
    (hJ : ∀ x, 0 < J x) (hst : s ≤ t)
    (he : SSZPaper.InfimumWitness (energyX J H s) e)
    (hd : SSZPaper.InfimumWitness (energyX J H t) d) : e ≤ d := by
  by_contra hn
  obtain ⟨x, hx⟩ := hd.2 ((e-d)/2) (by linarith)
  have hJx : 0 < 4 * J x := by nlinarith [hJ x]
  have h1 := he.1 x
  have h2 := hd.1 x
  unfold energyX at h1 h2 hx
  have hdiv : s/(4*J x) ≤ t/(4*J x) :=
    div_le_div_of_nonneg_right hst hJx.le
  linarith

theorem infimum_concave {X : Type*} (J H : X → ℝ) (s t a e d k : ℝ)
    (hJ : ∀ x, 0 < J x) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (he : SSZPaper.InfimumWitness (energyX J H s) e)
    (hd : SSZPaper.InfimumWitness (energyX J H t) d)
    (hk : SSZPaper.InfimumWitness (energyX J H (a*s+(1-a)*t)) k) :
    a*e+(1-a)*d ≤ k := by
  by_contra hn
  obtain ⟨x, hx⟩ := hk.2 ((a*e+(1-a)*d-k)/2) (by linarith)
  rw [affine_energy J H s t a x (hJ x).ne'] at hx
  have h1 := mul_le_mul_of_nonneg_left (he.1 x) ha
  have h2 := mul_le_mul_of_nonneg_left (hd.1 x) (sub_nonneg.mpr ha1)
  unfold energyX at h1 h2 hx
  linarith

theorem secant_controls_charge_term {X : Type*} (J H : X → ℝ)
    (s t e : ℝ) (x : X)
    (he : SSZPaper.InfimumWitness (energyX J H t) e) :
    (s-t)/(4*J x) ≤ energyX J H s x - e := by
  have hh := he.1 x
  unfold energyX at hh
  unfold energyX
  have heq : (s-t)/(4*J x) = s/(4*J x) - t/(4*J x) := by
    rw [sub_div]
  rw [heq]
  linarith

theorem plateau_excludes_attainment {X : Type*} (J H : X → ℝ)
    (s t E : ℝ) (hJ : ∀ x, 0 < J x) (hst : t < s)
    (ht : SSZPaper.InfimumWitness (energyX J H t) E)
    (hs : SSZPaper.InfimumWitness (energyX J H s) E) :
    ¬ ∃ x, GlobalMinimum (energyX J H s) x := by
  rintro ⟨x, hx⟩
  have hval := minimizer_attains_infimum (energyX J H s) E x hs hx
  have hh := secant_controls_charge_term J H s t E x ht
  have hp : 0 < (s-t)/(4*J x) := by
    have h1 : 0 < s - t := by linarith
    have h2 : 0 < 4 * J x := by nlinarith [hJ x]
    exact div_pos h1 h2
  linarith

theorem plateau_from_upper_and_lower {X : Type*} (E : X → ℝ)
    (e C : ℝ) (he : SSZPaper.InfimumWitness E e)
    (hl : ∀ x, C ≤ E x) (hu : e ≤ C) : e = C := by
  apply le_antisymm hu
  by_contra hn
  obtain ⟨x, hx⟩ := he.2 ((C-e)/2) (by linarith)
  have h1 := hl x
  linarith

end T09V04

#print axioms T09V04.affine_energy
#print axioms T09V04.infimum_monotone
#print axioms T09V04.infimum_concave
#print axioms T09V04.secant_controls_charge_term
#print axioms T09V04.plateau_excludes_attainment
#print axioms T09V04.plateau_from_upper_and_lower
