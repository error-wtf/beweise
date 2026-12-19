import Mathlib

/-!
# Geometrische Rekonstruktion der logarithmischen Spirale

Teil 1 definiert Kurve, Bogen, Sehne und Quotient aus „Segmented Spacetime – π and φ as Structural Constants“.
Für `R ≠ 0` und `k ≠ 0` liefert `arcChord_eq` die geschlossene Formel. Für `R = 0` ist sie falsch,
wie `SegmentationReconstructionErratum` zeigt. Bei `k = 0` ist `arcChord` durch Definition gleich π.
Den einseitigen Grenzwert für `R = 1` beweist erst `arcChord_limit_pi` in `SegmentationReconstruction2`.

Teil 2 beweist außerdem die Ableitungen, die Integral- und Abstandsdarstellung, die Skaleninvarianz,
den Grenzwert 2, die Fehlerentwicklungen und die Aussagen zur inversen Segmentierung.
Bei `R > 0` und `k ≠ 0` sind `arcHalf` und `chordHalf` geometrische Längen. Außerhalb dieses Bereichs
gelten jeweils nur die Aussagen mit ihren angegebenen Voraussetzungen.

HERMES CROSS AGENT AUDIT, 19.12.2026. Grundlagen von C3, Korrektur und Beweise von ZCode.
-/

open Filter Real
open scoped Topology
-- Notation `φ` = `Real.goldenRatio` (Mathlib-Scope `goldenRatio`; `open Real` allein aktiviert sie nicht).
open scoped goldenRatio
set_option autoImplicit false

namespace CarmenCore.V25.Reconstruction

/-- Logarithmische Spirale `r(θ) = R·e^{kθ}` als ebene Kurve. -/
noncomputable def spiral (R k : ℝ) (θ : ℝ) : ℝ × ℝ :=
  (R * Real.exp (k * θ) * Real.cos θ, R * Real.exp (k * θ) * Real.sin θ)

/-- Für `R > 0` und `k ≠ 0` die Bogenlänge der Halbdrehung `[0, π]` (Form des Papiers S. 2/3). -/
noncomputable def arcHalf (R k : ℝ) : ℝ := R * Real.sqrt (1 + k ^ 2) * (Real.exp (Real.pi * k) - 1) / k

/-- Für `R ≥ 0` der Abstand der Endpunkte einer Halbdrehung: `r(0) = (R, 0)`, `r(π) = (−R·e^{kπ}, 0)`. -/
noncomputable def chordHalf (R k : ℝ) : ℝ := R * (Real.exp (Real.pi * k) + 1)

/-- Auf den vollen Kreis normiertes Bogen-Sehnen-Verhältnis `Π = 2·Bogen/Sehne`. -/
noncomputable def arcChord (R k : ℝ) : ℝ := if k = 0 then Real.pi else 2 * arcHalf R k / chordHalf R k

theorem arcChord_eq (R k : ℝ) (hk : k ≠ 0) (hR : R ≠ 0) :
    arcChord R k = 2 * Real.sqrt (1 + k ^ 2) / k * Real.tanh (Real.pi * k / 2) := by
  have he0 : Real.exp (Real.pi * k / 2) ≠ 0 := Real.exp_ne_zero _
  have e1 : Real.exp (Real.pi * k / 2) * Real.exp (Real.pi * k / 2) = Real.exp (Real.pi * k) := by
    rw [← Real.exp_add]
    exact congrArg Real.exp (by ring)
  have hid : Real.tanh (Real.pi * k / 2)
      = (Real.exp (Real.pi * k) - 1) / (Real.exp (Real.pi * k) + 1) := by
    rw [Real.tanh_eq, div_eq_div_iff (by positivity) (by positivity), ← e1, Real.exp_neg]
    field_simp
  rw [arcChord, ite_eq_right hk, arcHalf, chordHalf, hid]
  have hE : Real.exp (Real.pi * k) + 1 ≠ 0 := by positivity
  field_simp

end CarmenCore.V25.Reconstruction
