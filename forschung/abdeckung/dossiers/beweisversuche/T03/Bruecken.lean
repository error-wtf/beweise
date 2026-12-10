import SSZPaperAll

/-! T03 Beweisversuch 2 (Kategorie a, neue Teilbeweise - mikroskopisch,
    aber in den Typlisten nicht enthalten):
    Zwei fehlende Bruecken der Zielkonjunktion:

      1. Nichtleerheit der Cap-Domaene aus Nichtleerheit der flachen
         Domäne (Einbettung mit dem Vakuumfeld via `flatToCap`);
      2. Strenge Obergrenze `e < m*Q` fuer den Infimumszeugen, sobald
         ein Profil mit echt kleinerer Energie existiert; komponiert
         zu den "weichen" drei Konjunktionsgliedern des Ziels.

    Keine Zusatzvoraussetzungen in den Aussagen selbst; die Hypothesen
    sind genau die bekannten offenen Luecken. Kein axiom, kein sorry. -/

set_option autoImplicit false

noncomputable section

namespace T03Bruecken

open SSZPaper.Analytic MeasureTheory

/-- Brücke 1: Aus Nichtleerheit der flachen Domäne folgt Nichtleerheit
    jeder Cap-Domäne (Vakuumfeld `y = 0` erfuellt jede Kappe). -/
theorem capDomain_nonempty_of_flatDomain (p : Parameters) (cap : ℝ)
    (hc : 0 ≤ cap) (hne : Nonempty (FlatDomain p)) :
    Nonempty (CapDomain p cap) :=
  match hne with
  | ⟨f⟩ => ⟨SSZPaper.Analytic.flatToCap p cap hc f⟩

/-- Brücke 2 (allgemein): das Infimum liegt unter jedem gefundenen
    Funktionswert. -/
theorem infimum_lt_of_exists_lt {X : Type*} (E : X → ℝ) (e b : ℝ)
    (hi : SSZPaper.InfimumWitness E e) (hu : ∃ u, E u < b) : e < b := by
  obtain ⟨u, hu⟩ := hu
  exact lt_of_le_of_lt (hi.1 u) hu

/-- Anwendung der Brücke 2 auf das Cap-Funktional: existiert ein
    strikt bindendes Profil, so unterschreitet jeder Infimumszeuge
    `p.m * Q`. -/
theorem cap_infimum_lt_mQ_of_binding (p : Parameters) (cap Q : ℝ) (e : ℝ)
    (hi : SSZPaper.InfimumWitness (capFunctional p cap Q) e)
    (hu : ∃ u : CapDomain p cap, capFunctional p cap Q u < p.m * Q) :
    e < p.m * Q :=
  infimum_lt_of_exists_lt _ _ _ hi hu

/-- Komposition der "weichen" drei Konjunktionsglieder des Ziels:
    Aus Nichtleerheit der flachen Domäne und einem strikt bindenden
    Cap-Profil folgen Infimumszeuge, untere Schranke und strenge
    Obergrenze. (Das vierte Glied - GlobalMinimum - bleibt offen und
    wird von `CapCompactnessTarget` via `cap_existence_from_compactness`
    geliefert.) -/
theorem cap_soft_parts_of_nonempty_binding (p : Parameters) (cap Q : ℝ)
    (hcap : 0 < cap) (hne : Nonempty (FlatDomain p))
    (hu : ∃ u : CapDomain p cap, capFunctional p cap Q u < p.m * Q) :
    ∃ e, SSZPaper.InfimumWitness (capFunctional p cap Q) e ∧
      mstar p * Real.exp (-cap) * Q ≤ e ∧ e < p.m * Q := by
  obtain ⟨e, hle, hi⟩ := SSZPaper.Analytic.capped_infimum_lower p cap Q
    (capDomain_nonempty_of_flatDomain p cap hcap.le hne)
  exact ⟨e, hi, hle, cap_infimum_lt_mQ_of_binding p cap Q e hi hu⟩

end T03Bruecken

#print axioms T03Bruecken.capDomain_nonempty_of_flatDomain
#print axioms T03Bruecken.infimum_lt_of_exists_lt
#print axioms T03Bruecken.cap_infimum_lt_mQ_of_binding
#print axioms T03Bruecken.cap_soft_parts_of_nonempty_binding
