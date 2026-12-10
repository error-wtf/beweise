import SSZPaperAll

set_option autoImplicit false

/-! Negativkontrolle der Tore (10.12.2026): Ein Zertifikat MIT ZUSÄTZLICHER PRÄMISSE ist kein Zertifikat.
    Die Datei selbst kompiliert ihre Deklaration; die danach stehende Anforderung in der Form des Tors
    muss an ihr scheitern. Erwartet: Fehler „type mismatch“ bei beiden `#check`, Ende ≠ 0. -/

namespace SSZPaper.Analytic

theorem flat_threshold_closed (h : False) : ∀ p : Parameters, FlatThresholdTarget p := h.elim

#check (flat_threshold_closed : ∀ p : Parameters, FlatThresholdTarget p)

end SSZPaper.Analytic

namespace SSZPaper.Plateau
open SSZPaper.Analytic

theorem finite_plateau_closed (h : False) : ∀ p : Parameters, FinitePlateauTarget p := h.elim

#check (finite_plateau_closed : ∀ p : Parameters, FinitePlateauTarget p)

end SSZPaper.Plateau
