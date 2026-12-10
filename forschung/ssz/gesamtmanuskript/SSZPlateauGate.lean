import SSZPaperAll

set_option autoImplicit false

/-! Zusatztor der Prüfung vom 10. Dezember 2026; nicht Teil des ursprünglichen Entwurfs.
    Carmens Tor `SSZExactClosureGate.lean` verlangt acht Zertifikate. Seit V5 führt das
    Manuskript eine neunte Zielproposition `FinitePlateauTarget` („additional target, not a
    proof or an axiom"), die bisher in keinem Tor stand. Dieses Modul verlangt das passende
    Zertifikat mit dem ursprünglichen Zieltyp und ohne zusätzliche Prämissen. Es legt die
    Zielproposition nicht als Axiom fest und erzeugt kein Zertifikat. Es kann erst
    elaborieren, wenn ein Beweismodul die Konstante bereitstellt. -/

namespace SSZPaper.Plateau

open SSZPaper.Analytic -- wie in SSZQuarticPlateau.lean: `Parameters` ist SSZPaper.Analytic.Parameters

#check (finite_plateau_closed : ∀ p : Parameters, FinitePlateauTarget p)

end SSZPaper.Plateau

#print axioms SSZPaper.Plateau.finite_plateau_closed
