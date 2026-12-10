import SSZPaperAll

set_option autoImplicit false

/-! T09 Beweisversuch V01 (Teilbeweise, Kategorie (a)):
    Die erste Konjunktion von `FinitePlateauTarget` – eine Funktion
    `e : ℝ → ℝ` mit `∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q)` –
    verhaelt sich zum Ziel T06 (`QuarticPositiveInfimumTarget`) wie folgt:
      1. T06 + klassische Wahl liefert eine totale Zeugfunktion
         mit `0 < e Q` (Aequivalenzrichtung 1).
      2. Umgekehrt liefert eine totale positive Zeugfunktion T06
         (Aequivalenzrichtung 2, unmittelbar).
      3. Bedingte Variante (Hilfslemma mit offenen analytischen
         Hypothesen): `Nonempty (QuarticDomain p)` und eine
         LowEnergyLapse-Schranke fuer jedes Q > 0 reichen aus –
         beides ist in der gebauten Umgebung nicht bewiesen
         (`Nonempty (FlatDomain p)` taucht nur als Hypothese auf).
    Alle drei Saetze uebersetzen; Axiombasen via #print axioms. -/

namespace T09V01

open SSZPaper SSZPaper.Analytic SSZPaper.Plateau

/-- 1. T06-Form + Auswahl erzeugt eine totale positive Zeugfunktion. -/
theorem zeugfunktion_von_t06 (p : Parameters)
    (hT06 : QuarticPositiveInfimumTarget p) :
    ∃ e : ℝ → ℝ, ∀ Q > 0, 0 < e Q ∧ InfimumWitness (quarticFunctional p Q) (e Q) := by
  unfold QuarticPositiveInfimumTarget at hT06
  refine ⟨fun Q => Classical.epsilon
      (fun w : ℝ => 0 < Q → 0 < w ∧ InfimumWitness (quarticFunctional p Q) w), ?_⟩
  intro Q hQ
  have hspec := Classical.choose_spec (hT06 Q hQ)
  have hw : ∃ w : ℝ, 0 < Q → 0 < w ∧ InfimumWitness (quarticFunctional p Q) w :=
    ⟨Classical.choose (hT06 Q hQ), fun _ => hspec⟩
  show 0 < Classical.epsilon
      (fun w : ℝ => 0 < Q → 0 < w ∧ InfimumWitness (quarticFunctional p Q) w) ∧
    InfimumWitness (quarticFunctional p Q)
      (Classical.epsilon (fun w : ℝ => 0 < Q → 0 < w ∧ InfimumWitness (quarticFunctional p Q) w))
  exact Classical.epsilon_spec hw hQ

/-- 2. Umkehrung: totale positive Zeugfunktion ergibt die T06-Form. -/
theorem t06_von_zeugfunktion (p : Parameters)
    (e : ℝ → ℝ) (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q))
    (hpos : ∀ Q > 0, 0 < e Q) :
    QuarticPositiveInfimumTarget p :=
  fun Q hQ => ⟨e Q, hpos Q hQ, hA Q hQ⟩

/-- 3. Hilfslemma (offene analytische Hypothesen, nicht beweisbar hier):
    Die Zeugfunktion existiert bereits unter den T06-Bausteinen aus
    SSZEnergyBridges. Nonempty (QuarticDomain p) ist im Repo nicht bewiesen
    (kein konkretes Testprofil), und `∀ Q > 0, ∃ E0 > 0, LowEnergyLapse p Q E0`
    ist der offene Morrey-Analyseeingang. -/
theorem zeugfunktion_von_lapse (p : Parameters)
    (hne : Nonempty (QuarticDomain p))
    (hL : ∀ Q > 0, ∃ E0 > 0, LowEnergyLapse p Q E0) :
    ∃ e : ℝ → ℝ, ∀ Q > 0, 0 < e Q ∧ InfimumWitness (quarticFunctional p Q) (e Q) :=
  zeugfunktion_von_t06 p (quartic_positive_infimum_from_lapse p hne hL)

end T09V01

#print axioms T09V01.zeugfunktion_von_t06
#print axioms T09V01.t06_von_zeugfunktion
#print axioms T09V01.zeugfunktion_von_lapse
