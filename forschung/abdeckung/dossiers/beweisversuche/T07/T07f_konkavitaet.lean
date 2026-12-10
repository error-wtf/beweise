import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch f (neuer Teilbeweis):
    Konkavitaet des quartischen Infimums in der Ladung: Nach
    `concrete_energy_identity` ist das quartische Funktional affin in
    s = Q^2 mit Steiger 1/(4*J4); mit `SSZPaper.Plateau.infimum_concave`
    folgt fuer Zeugen e = e(q), d = e(Q), k = e(sqrt(a*q^2+(1-a)*Q^2)):
      a*e + (1-a)*d <= k.
    Relevanz fuer T07: e als Funktion von s = Q^2 ist konkav; zusammen mit
    Monotonie schraenkt das das Skalierungsverhalten e(Q) < m*Q ein. -/

namespace SSZPaper.Analytic

theorem quartic_infimum_concave (p : Parameters) (q Q e d k a : ℝ)
    (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (he : SSZPaper.InfimumWitness (quarticFunctional p q) e)
    (hd : SSZPaper.InfimumWitness (quarticFunctional p Q) d)
    (hk : SSZPaper.InfimumWitness
      (quarticFunctional p (Real.sqrt (a * q^2 + (1 - a) * Q^2))) k) :
    a * e + (1 - a) * d ≤ k := by
  have hj : ∀ u : QuarticDomain p, 0 < SSZPaper.Plateau.J4 p u :=
    fun u => SSZPaper.Plateau.concrete_J_positive p u
  have hs : 0 ≤ a * q^2 + (1 - a) * Q^2 := by nlinarith
  have tr : ∀ (r s : ℝ), SSZPaper.InfimumWitness (quarticFunctional p r) s →
      SSZPaper.InfimumWitness
        (SSZPaper.Plateau.energy (SSZPaper.Plateau.J4 p) (SSZPaper.Plateau.H4 p) (r^2)) s := by
    intro r s hrs
    have h : quarticFunctional p r =
        SSZPaper.Plateau.energy (SSZPaper.Plateau.J4 p) (SSZPaper.Plateau.H4 p) (r^2) :=
      funext (SSZPaper.Plateau.concrete_energy_identity p r)
    rw [← h]
    exact hrs
  have hmid : quarticFunctional p (Real.sqrt (a * q^2 + (1 - a) * Q^2)) =
      SSZPaper.Plateau.energy (SSZPaper.Plateau.J4 p) (SSZPaper.Plateau.H4 p)
        ((Real.sqrt (a * q^2 + (1 - a) * Q^2))^2) :=
    funext (SSZPaper.Plateau.concrete_energy_identity p _)
  rw [Real.sq_sqrt hs] at hmid
  rw [hmid] at hk
  exact SSZPaper.Plateau.infimum_concave _ _ _ _ _ _ _ _ hj ha ha1
    (tr q e he) (tr Q d hd) hk

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.quartic_infimum_concave
