import SSZPaperAll

set_option autoImplicit false

/-! Positiv- und Negativkontrolle der Dossier-Bauumgebung (kein Beweisfortschritt). -/

namespace DossierKontrolle

theorem parameter_sind_positiv (p : SSZPaper.Analytic.Parameters) : 0 < p.m := p.mPos

end DossierKontrolle

#print axioms DossierKontrolle.parameter_sind_positiv

#check (SSZPaper.Analytic.flat_threshold_closed : ∀ p : SSZPaper.Analytic.Parameters, SSZPaper.Analytic.FlatThresholdTarget p)
