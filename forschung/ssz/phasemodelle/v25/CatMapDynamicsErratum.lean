import CatMapDynamics
import FivePhaseTorusConjugacyErratum

/-!
# Erratum zu `CatMapDynamics`: drei gesperrte Aussagen waren falsch

(1) **Formal widerlegt (dieses Modul).** Die ursprünglich eingefrorene Iterierten-Konjugation
`(torusMap catM4)^[k] (U x) = U ((torusMap (B_H²))^[k] x)` ist falsch; sie widerspricht `conjugation_catM`
(`U⁻¹ B_H² U = M ⊕ M`). Für `k = 1` ist sie genau die in `FivePhaseTorusConjugacyErratum` widerlegte Richtung
(Gegenbeispiel: Lift `(0, 1/8, 0, 0)`, Koordinate `1`: links `1/8`, rechts `0`). Richtig ist die umgekehrte Richtung
(`torus_iterate_conjugacy` in `CatMapDynamics`).

(2) **Mathematisch widerlegt, formal noch nicht (kein Lean-Satz).** Die ursprünglichen Aussagen `torusMap_ergodic`
und `torusMap_mixing` hatten nur die Hypothese `∀ k ≥ 1, (A^k)ᵀ ≠ 1`. Sie reicht nicht: Für die parabolische Matrix
`P = !![1, 1; 0, 1]` ist `P^k = !![1, k; 0, 1] ≠ 1` für alle `k ≥ 1` (Determinante `1`), aber `P` lässt die zweite
Koordinate jedes Punktes unverändert; die Menge der Punkte mit zweiter Koordinate in `[0, 1/2)` ist invariant und hat
Haar-Maß `1/2`. Also ist die Wirkung von `P` weder ergodisch noch mischend. Die formalen Widerlegungen dieser beiden
Aussagen sind *offen*; die korrigierten Aussagen verlangen `((A ^ k)ᵀ - 1).det ≠ 0` für alle `k ≥ 1` und stehen
ebenfalls offen (Tor `OFFEN_CatMapDynamics`).

Änderungsprotokoll Nr. 15. HERMES CROSS AGENT AUDIT, 19.12.2026, ZCode (Orchestrator). -/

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
