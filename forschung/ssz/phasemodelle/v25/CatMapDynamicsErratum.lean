import CatMapDynamics
import FivePhaseTorusConjugacyErratum

/-!
# Erratum zu `CatMapDynamics`: drei gesperrte Aussagen waren falsch

(1) **Formal widerlegt (dieses Modul).** Die ursprünglich eingefrorene Iterierten-Konjugation
`(torusMap catM4)^[k] (U x) = U ((torusMap (B_H²))^[k] x)` ist falsch; sie widerspricht `conjugation_catM`
(`U⁻¹ B_H² U = M ⊕ M`). Für `k = 1` ist sie genau die in `FivePhaseTorusConjugacyErratum` widerlegte Richtung
(Gegenbeispiel: Lift `(0, 1/8, 0, 0)`, Koordinate `1`: links `1/8`, rechts `0`). Richtig ist die umgekehrte Richtung
(`torus_iterate_conjugacy` in `CatMapDynamics`).

(2) `CatMapDynamicsErgodicErratum` widerlegt die beiden ursprünglichen Sätze über Ergodizität und
Mischung. Die Scherung `P = !![1, 1; 0, 1]` hat Determinante 1 und keine positive Potenz ist die
Identität. Trotzdem bleibt die zweite Koordinate fest. Für sie liefert ein Fourier-Charakter mit
Mittelwert null eine konstante Korrelation von 1 mit seinem konjugierten Charakter.

`CatMapErgodicity` beweist die korrigierten Fassungen unter der Bedingung `det((A^k)ᵀ − I) ≠ 0`
für alle `k ≥ 1` und der bereits vorhandenen Unimodularität von `A`.

HERMES CROSS AGENT AUDIT, 19.12.2026. Änderungsprotokoll Nr. 15, 29 und 31.
-/

open Matrix Real

namespace CarmenCore.V25.CatMapDynamicsErratum

open CarmenCore.V25

/-- Die ursprünglich eingefrorene Richtung der Iterierten-Konjugation ist falsch. -/
theorem torus_iterate_conjugacy_original_false :
    ¬ (∀ (k : ℕ) (x : UnitAddTorus (Fin 4)),
        (torusMap catM4)^[k] (intAction conjU x) = intAction conjU ((torusMap (goldBH * goldBH))^[k] x)) := by
  intro h
  have hk1 := h 1
  have h3 : ∀ x : Fin 4 → UnitAddCircle,
      intAction catM4 (intAction conjU x) = intAction conjU (intAction goldBH (intAction goldBH x)) := by
    intro x
    have hx : intAction catM4 (intAction conjU x) = intAction conjU (intAction (goldBH * goldBH) x) := hk1 x
    rw [intAction_mul, ← intAction_mul] at hx
    rw [← intAction_mul]
    exact hx
  exact CarmenCore.V25.FivePhaseTorusConjugacyErratum.torus_conjugacy_catM_original_false h3

end CarmenCore.V25.CatMapDynamicsErratum
