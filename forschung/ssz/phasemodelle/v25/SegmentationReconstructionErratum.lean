import SegmentationReconstruction

/-!
# Erratum: `arcChord_eq` war in der eingefrorenen Fassung falsch

Die am 18.12.2026 eingefrorene Aussage (Skelett `SegmentationReconstruction.lean` des Audits)

    arcChord R k = 2 * √(1 + k²) / k · tanh(π k / 2)      für alle `R`, `k` mit `k ≠ 0`

ist falsch: Für `R = 0` sind Bogenlänge und Sehne beide `0`, also `arcChord 0 k = 2·0/0 = 0` (in Lean ist `0/0 = 0`),
während die rechte Seite für `k ≠ 0` nicht verschwindet (z. B. `k = 1`: `2·√2·tanh(π/2) ≈ 2,594`). Gegenbeispiel
`R = 0`, `k = 1`. Die korrigierte Aussage trägt genau die Hypothese `R ≠ 0` und ist im Hauptmodul bewiesen
(Änderungsprotokoll Nr. 20). Die Definitionen von `arcHalf`, `chordHalf`, `arcChord` sind gegenüber dem Skelett
unverändert; dieses Modul importiert sie.

HERMES CROSS AGENT AUDIT, 19.12.2026, ZCode (Orchestrator). -/

open Filter Real
open scoped Topology
open scoped goldenRatio

namespace CarmenCore.V25.ReconstructionErratum

open CarmenCore.V25.Reconstruction

/-- Die eingefrorene Aussage ist falsch (Gegenbeispiel `R = 0`, `k = 1`). -/
theorem arcChord_eq_original_false :
    ¬ (∀ (R k : ℝ), k ≠ 0 → arcChord R k = 2 * Real.sqrt (1 + k ^ 2) / k * Real.tanh (Real.pi * k / 2)) := by
  intro h
  have h01 := h 0 1 (by norm_num)
  have hz : arcChord 0 1 = 0 := by
    simp only [arcChord, ite_eq_right (by norm_num : ¬ (1 : ℝ) = 0), arcHalf, chordHalf]
    ring
  have hnz : (2 * Real.sqrt (1 + 1 ^ 2) / 1 * Real.tanh (Real.pi * 1 / 2) : ℝ) ≠ 0 := by
    rw [Real.tanh_eq]
    have h1 : (1 : ℝ) < Real.exp (Real.pi * 1 / 2) := Real.one_lt_exp_iff.mpr (by positivity)
    have h2 : Real.exp (-(Real.pi * 1 / 2)) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
    have h3 : (0 : ℝ) < Real.exp (Real.pi * 1 / 2) - Real.exp (-(Real.pi * 1 / 2)) := by linarith
    positivity
  rw [hz] at h01
  exact hnz h01.symm

end CarmenCore.V25.ReconstructionErratum
