import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch c (neuer Teilbeweis):
    Ein Infimumzeuge erzwingt Nichtleere des Definitionsbereichs (der zweite
    Konjunkt von `InfimumWitness` verlangt existierende Konfigurationen).
    Damit impliziert T07 speziell `Nonempty (QuarticDomain p)` - eine
    Wahrheitspruefung an einem Randfall: Waere der zulässige Bereich leer,
    so waere T07 unmoeglich, nicht trivial. -/

namespace SSZPaper.Analytic

theorem infimum_witness_nonempty {X : Type*} (E : X → ℝ) (e : ℝ)
    (h : SSZPaper.InfimumWitness E e) : Nonempty X := by
  obtain ⟨x, _⟩ := h.2 1 one_pos
  exact ⟨x⟩

theorem quartic_small_charge_forces_nonempty (p : Parameters)
    (h : QuarticSmallChargeTarget p) : Nonempty (QuarticDomain p) := by
  obtain ⟨Q0, hQ0, hrest⟩ := h
  have hQ : (0:ℝ) < Q0 / 2 := by linarith
  have hs : Q0 / 2 < Q0 := by linarith
  obtain ⟨e, hi, _, _, _⟩ := hrest (Q0 / 2) hQ hs
  exact infimum_witness_nonempty _ _ hi

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.infimum_witness_nonempty
#print axioms SSZPaper.Analytic.quartic_small_charge_forces_nonempty
