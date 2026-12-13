import SSZPaperAll
import Bruecken
import T03ProfilBasis
import T03Bindung
import T03Zeugen

/-! T03 Beweisversuch 9 (Kategorie a, neue Teilbeweise / Reduktion):
    Zusammensetzung. Bewiesen:

      1. `soft_parts_unconditional` : die weichen drei Konjunktionsglieder
         des Ziels (Infimumszeugen existiert, untere Schranke
         mstar*exp(-cap)*Q <= e, strenge Obergrenze e < m*Q) gelten
         UNBEDINGT fuer jede Kappe und jede Ladung - ohne jede
         Zusatzvoraussetzung;
      2. `capped_infimum_positive_unconditional`: der Infimumszeugen ist
         stets positiv (K1-artiges Detail);
      3. `capped_target_of_capCompactness`: DIE REDUKTION - T03 folgt
         formal aus T05 (CapCompactnessTarget) allein. Von den drei
         Hypothesen der Bestandsbruecke `cap_existence_from_compactness`
         sind jetzt zwei kernel-verifiziert; nur T05 bleibt offen.

    Das Tor bleibt geschlossen: T05 ist nicht bewiesen. Kein axiom,
    kein sorry, keine Zusatzvoraussetzungen. -/

set_option autoImplicit false

noncomputable section

namespace T03Kombination

open MeasureTheory
open SSZPaper.Analytic

/-- K1, K2 und K3 des Ziels gelten unbedingt: fuer jede Kappe cap > 0 und
    jede Ladung Q > 0 existiert ein Infimumszeugen e mit
    mstar p * exp(-cap) * Q <= e < p.m * Q. -/
theorem soft_parts_unconditional (p : Parameters) (cap Q : ℝ)
    (hcap : 0 < cap) (hQ : 0 < Q) :
    ∃ e, SSZPaper.InfimumWitness (capFunctional p cap Q) e
      ∧ mstar p * Real.exp (-cap) * Q ≤ e ∧ e < p.m * Q := by
  obtain ⟨e, hle, hi⟩ := capped_infimum_lower p cap Q
    (T03ProfilBasis.nonempty_cap p cap hcap.le)
  have hlt := T03Bruecken.cap_infimum_lt_mQ_of_binding p cap Q e hi
    (T03Bindung.cap_binding p cap Q hcap.le hQ)
  exact ⟨e, hi, hle, hlt⟩

/-- Der Infimumszeugen ist fuer cap > 0, Q > 0 stets strikt positiv. -/
theorem capped_infimum_positive_unconditional (p : Parameters) (cap Q : ℝ)
    (hcap : 0 < cap) (hQ : 0 < Q) :
    ∃ e, 0 < e ∧ SSZPaper.InfimumWitness (capFunctional p cap Q) e := by
  obtain ⟨e, hle, hi⟩ := capped_infimum_lower p cap Q
    (T03ProfilBasis.nonempty_cap p cap hcap.le)
  exact ⟨e, T03Zeugen.cap_infimum_pos p cap Q e hQ hi, hi⟩

/-- REDUKTION: T03 folgt formal aus T05 (CapCompactnessTarget) allein.
    Die beiden anderen Hypothesen von `cap_existence_from_compactness`
    (Nichtleerheit, strenge Bindung) sind in T03ProfilBasis/T03Bindung
    kernel-verifiziert. -/
theorem capped_target_of_capCompactness (p : Parameters)
    (hc : CapCompactnessTarget p) : CappedGravityExistenceTarget p :=
  SSZPaper.Analytic.cap_existence_from_compactness p
    (fun cap hcap => T03ProfilBasis.nonempty_cap p cap hcap.le)
    (fun cap hcap Q hQ => T03Bindung.cap_binding p cap Q hcap.le hQ)
    hc

end T03Kombination

#print axioms T03Kombination.soft_parts_unconditional
#print axioms T03Kombination.capped_infimum_positive_unconditional
#print axioms T03Kombination.capped_target_of_capCompactness
