import SpiralScalingBounds

/-!
# Erratum: `paper_cutoff_insoluble` war in der eingefrorenen Fassung falsch

Die am 18.12.2026 eingefrorene Aussage (Skelett `SpiralScalingBounds.lean` des Audits)

    ¬ s₀ · φⁿ ≤ ℓ      für alle `s₀ ℓ : ℝ` mit `ℓ < s₀` und alle `n : ℕ`

ist falsch: Für negatives `s₀` kehrt die Richtung um, wenn man mit `φⁿ ≥ 1` multipliziert. Gegenbeispiel
`s₀ = −1`, `ℓ = −2`, `n = 2`: `−φ² = −(φ + 1) ≈ −2,618 ≤ −2`. Die korrigierte Aussage trägt genau die Hypothese
`0 < s₀` (eine Länge) und ist im Hauptmodul bewiesen (Änderungsprotokoll Nr. 27). Dieses Modul importiert das
Hauptmodul; die übrigen 30 Aussagen sind gegenüber dem Skelett unverändert.

HERMES CROSS AGENT AUDIT, 19.12.2026, ZCode (Orchestrator). -/

open Filter Real
open scoped Topology
open scoped goldenRatio

namespace CarmenCore.V25.BoundsErratum

/-- Die eingefrorene Aussage ist falsch (Gegenbeispiel `s₀ = −1`, `ℓ = −2`, `n = 2`). -/
theorem paper_cutoff_insoluble_original_false :
    ¬ (∀ (s0 ℓ : ℝ), ℓ < s0 → ∀ n : ℕ, ¬ s0 * φ ^ (n : ℝ) ≤ ℓ) := by
  intro h
  have h1 := h (-1) (-2) (by norm_num) 2
  have h2 : φ ^ ((2 : ℕ) : ℝ) = φ + 1 := by
    rw [Real.rpow_natCast, Real.goldenRatio_sq]
  apply h1
  rw [h2]
  linarith [Real.one_lt_goldenRatio]

end CarmenCore.V25.BoundsErratum
