import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch e (neuer Teilbeweis, Zusammensetzung):
    Gesamtkette zu T07 aus den drei analytischen Eingaben, die im Kern
    tatsaechlich noch fehlen:
      1. Nichtleere des quartischen Bereichs (konkretes Profil),
      2. die Sobolev-Morrey-Wuerfelschranke fuer jede Ladung,
      3. das strikte Bindungstestprofil fuer jede Ladung,
      4. das Kompaktheitsziel T08.
    Diese Komposition ist als solche nicht in den Typlisten; sie zeigt,
    dass T07 exakt an diesen vier Eingaben haengt. -/

namespace SSZPaper.Analytic

theorem quartic_small_charge_from_morrey (p : Parameters)
    (hne : Nonempty (QuarticDomain p))
    (hM : ∀ Q > 0, ∃ C > 0, MorreyCubeBound p Q C)
    (hbind : ∀ Q > 0, ∃ u : QuarticDomain p,
      quarticFunctional p Q u < p.m * Q)
    (hc : QuarticCompactnessTarget p) :
    QuarticSmallChargeTarget p :=
  quartic_existence_from_compactness p
    (quartic_positive_infimum_from_morrey p hne hM) hbind hc

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.quartic_small_charge_from_morrey
