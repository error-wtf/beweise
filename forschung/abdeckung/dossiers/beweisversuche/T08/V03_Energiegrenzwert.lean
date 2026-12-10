import SSZPaperAll

/-! T08 Beweisversuch V03: Von Energiekonvergenz entlang der Teilfolge zum
    GlobalMinimum. Das Kern-Hilfslemma macht präzise sichtbar, was der
    analytische Rest von T08 leisten muss:Energykonvergenz
    `E (seq (index n)) → E u` genügt, um die GlobalMinimum-Konjunktion zu
    bekommen; die hergeleiteten Konjunktionen (drei Distanzen, uniforme
    Feldkonvergenz) sind dort Eingaben, nicht Folgerungen.
    Kategorie (a) für die Beweisteile; das Trägerlemma ist als Hilfslemma
    mit Zusatzvoraussetzungen gekennzeichnet. -/

noncomputable section
open Filter Real

namespace T08.V03

open SSZPaper

/-- HILFSLEMMA (Zusatzvoraussetzung: Energiekonvergenz entlang der
    Teilfolge). Diese Konvergenz ist der offene analytische Kern von T08
    (schwache Unterhalbstetigkeit plus starke Gradientenkompaktheit);
    hier wird nur deren Schlusskraft formalisiert. -/
theorem global_minimum_of_energy_limit {X : Type*} (E : X → ℝ) (e : ℝ)
    (seq : ℕ → X) (u : X) (index : ℕ → ℕ) (hmono : StrictMono index)
    (hin : SSZPaper.InfimumWitness E e)
    (hseq : Filter.Tendsto (fun n => E (seq n)) Filter.atTop (nhds e))
    (hsub : Filter.Tendsto (fun n => E (seq (index n))) Filter.atTop (nhds (E u))) :
    SSZPaper.GlobalMinimum E u := by
  have hcomp : Filter.Tendsto (fun n => E (seq (index n))) Filter.atTop (nhds e) :=
    hseq.comp hmono.tendsto_atTop
  have heq : E u = e := tendsto_nhds_unique hsub hcomp
  intro z
  rw [heq]
  exact hin.1 z

/-- Zielform des Hilfslemma-Aufbaus: die gesamte T08-Konklusion für
    `(u, index, shift)` folgt, sobald (i) Energiekonvergenz entlang der
    Teilfolge und (ii) die Distanzkonvergenz hergeleitet sind; die uniforme
    Feldkonvergenz wird durchgereicht.  Die Voraussetzungen (i) sind
    Zusatzvoraussetzungen - dieses Ergebnis ist daher ein Hilfslemma,
    kein Teilbeweis des Ziels selbst. -/
theorem t08_conclusion_of_inputs (p : SSZPaper.Analytic.Parameters) (Q e : ℝ)
    (seq : ℕ → SSZPaper.Analytic.QuarticDomain p)
    (hin : SSZPaper.InfimumWitness (SSZPaper.Analytic.quarticFunctional p Q) e)
    (hseq : Filter.Tendsto
      (fun n => SSZPaper.Analytic.quarticFunctional p Q (seq n))
      Filter.atTop (nhds e))
    (u : SSZPaper.Analytic.QuarticDomain p) (index : ℕ → ℕ) (hmono : StrictMono index)
    (shift : ℕ → SSZPaper.Analytic.Space)
    (hE : Filter.Tendsto
      (fun n => SSZPaper.Analytic.quarticFunctional p Q (seq (index n)))
      Filter.atTop (nhds (SSZPaper.Analytic.quarticFunctional p Q u)))
    (hd : Filter.Tendsto (fun n =>
        SSZPaper.Analytic.matterDistanceSq (seq (index n)).1.1 u.1.1 (shift n) +
        SSZPaper.Analytic.fieldDistanceSq (seq (index n)).1.2 u.1.2 (shift n) +
        SSZPaper.Analytic.fieldDistanceFourth (seq (index n)).1.2 u.1.2 (shift n))
        Filter.atTop (nhds 0))
    (hu : SSZPaper.Analytic.FieldUniformConvergence
      (fun n => (seq (index n)).1.2) u.1.2 shift) :
    StrictMono index ∧
    SSZPaper.GlobalMinimum (SSZPaper.Analytic.quarticFunctional p Q) u ∧
    Filter.Tendsto (fun n =>
        SSZPaper.Analytic.matterDistanceSq (seq (index n)).1.1 u.1.1 (shift n) +
        SSZPaper.Analytic.fieldDistanceSq (seq (index n)).1.2 u.1.2 (shift n) +
        SSZPaper.Analytic.fieldDistanceFourth (seq (index n)).1.2 u.1.2 (shift n))
        Filter.atTop (nhds 0) ∧
    SSZPaper.Analytic.FieldUniformConvergence
      (fun n => (seq (index n)).1.2) u.1.2 shift := by
  refine ⟨hmono, ?_, hd, hu⟩
  exact global_minimum_of_energy_limit
    (SSZPaper.Analytic.quarticFunctional p Q) e seq u index hmono hin hseq hE

/-- Umkehrung in der einzigen Richtung, die ohne Analysis gilt: ein
    Minimierer u liefert mit der Konstantenfolge eine zulässige Wahl von
    `(u, index, shift)` in der T08-Konklusion abgesehen von den
    Distanzkonvergenzen (der Verschiebungsterm ist bei konstanter
    Verschiebung a durch die Energiekonvergenz-Eingabe zu ersetzen).
    Hier: mit Zusatzvoraussetzung der Distanzkonvergenz bei shift ≡ a. -/
theorem t08_conclusion_from_minimizer (p : SSZPaper.Analytic.Parameters) (Q : ℝ)
    (seq : ℕ → SSZPaper.Analytic.QuarticDomain p)
    (u : SSZPaper.Analytic.QuarticDomain p)
    (hmin : SSZPaper.GlobalMinimum (SSZPaper.Analytic.quarticFunctional p Q) u)
    (a : SSZPaper.Analytic.Space)
    (hd : Filter.Tendsto (fun n =>
        SSZPaper.Analytic.matterDistanceSq (seq n).1.1 u.1.1 a +
        SSZPaper.Analytic.fieldDistanceSq (seq n).1.2 u.1.2 a +
        SSZPaper.Analytic.fieldDistanceFourth (seq n).1.2 u.1.2 a)
        Filter.atTop (nhds 0))
    (hu : SSZPaper.Analytic.FieldUniformConvergence
      (fun n => (seq n).1.2) u.1.2 (fun _ => a)) :
    ∃ (v : SSZPaper.Analytic.QuarticDomain p) (index : ℕ → ℕ)
      (shift : ℕ → SSZPaper.Analytic.Space),
      StrictMono index ∧
      SSZPaper.GlobalMinimum (SSZPaper.Analytic.quarticFunctional p Q) v ∧
      Filter.Tendsto (fun n =>
        SSZPaper.Analytic.matterDistanceSq (seq (index n)).1.1 v.1.1 (shift n) +
        SSZPaper.Analytic.fieldDistanceSq (seq (index n)).1.2 v.1.2 (shift n) +
        SSZPaper.Analytic.fieldDistanceFourth (seq (index n)).1.2 v.1.2 (shift n))
        Filter.atTop (nhds 0) ∧
      SSZPaper.Analytic.FieldUniformConvergence
        (fun n => (seq (index n)).1.2) v.1.2 shift := by
  refine ⟨u, id, fun _ => a, strictMono_id, hmin, ?_, hu⟩
  simpa only [id_eq] using hd

end T08.V03

#print axioms T08.V03.global_minimum_of_energy_limit
#print axioms T08.V03.t08_conclusion_of_inputs
#print axioms T08.V03.t08_conclusion_from_minimizer
