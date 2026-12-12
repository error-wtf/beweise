import SSZPaperAll

/-! T03 Umgebungskontrolle (kein Beweisversuch): Positivkontrolle
    (Bestandssaetze elaborieren) und Negativkontrolle des Tors. -/

set_option autoImplicit false

open SSZPaper.Analytic

/-- Positivkontrolle: ein Bestandssatz ueber die Zielformulierung hinweg. -/
theorem mstar_pos_control (p : Parameters) : 0 < mstar p :=
  mstar_positive p

-- Negativkontrolle des Tors: der Zertifikatname existiert im Bau nicht
-- (erwarteter Fehler, ENDE 1).
#check (capped_gravity_existence_closed : ∀ p : Parameters,
  CappedGravityExistenceTarget p)
