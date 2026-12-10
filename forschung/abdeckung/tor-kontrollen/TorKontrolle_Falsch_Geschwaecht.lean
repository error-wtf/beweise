import SSZPaperAll

set_option autoImplicit false

/-! Negativkontrolle der Tore (10.12.2026): EINE ABGESCHWÄCHTE AUSSAGE ist kein Zertifikat.
    Statt `FlatThresholdTarget p` wird die Disjunction mit True bewiesen (trivial). Die Anforderung in
    der Form des Tors muss scheitern. Erwartet: Fehler „type mismatch“, Ende ≠ 0. -/

namespace SSZPaper.Analytic

theorem flat_threshold_closed : ∀ p : Parameters, FlatThresholdTarget p ∨ True := by
  intro p
  right
  trivial

#check (flat_threshold_closed : ∀ p : Parameters, FlatThresholdTarget p)

end SSZPaper.Analytic
