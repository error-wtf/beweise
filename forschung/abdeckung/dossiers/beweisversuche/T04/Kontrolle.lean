import SSZPaperAll

set_option autoImplicit false

/-! Positiv- und Negativkontrolle der Dossier-Bauumgebung für T04
    (kein Beweisfortschritt). Positivkontrolle: Zugriffe auf Parameters.
    Negativkontrolle: #check der unbewiesenen Torzeile
    `flat_compactness_closed` (erwartet: unknownIdentifier, ENDE 1). -/

namespace T04Kontrolle

theorem parameter_felder (p : SSZPaper.Analytic.Parameters) :
    0 < p.m ∧ 0 < p.lam ∧ p.lam < p.m ^ 2 ∧ 0 < p.b ∧ 0 < p.G ∧ 0 < p.ell :=
  ⟨p.mPos, p.lamPos, p.lamLt, p.bPos, p.GPos, p.ellPos⟩

end T04Kontrolle

#print axioms T04Kontrolle.parameter_felder

#check (SSZPaper.Analytic.flat_compactness_closed :
  ∀ p : SSZPaper.Analytic.Parameters, SSZPaper.Analytic.FlatCompactnessTarget p)
