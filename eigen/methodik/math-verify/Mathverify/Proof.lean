import Mathlib
import Mathverify.SagnacFormal

open SagnacFormal

/-!
# Mathverify.Proof

Beweis-Register: jede hier stehende Aussage ist maschinell bewiesen (kein `sorry`).
-/

theorem quadriert (a b : ℝ) : (a + b) * (a + b) = a*a + 2*a*b + b*b := by ring

theorem folge_identitaet (n : ℕ) : (n + 1)^2 = n^2 + 2*n + 1 := by ring

theorem wp_klein : (2:ℝ)^10 = 1024 := by norm_num

/-! ## Sagnac: Flächenformel für den Kreisring

Ring-Interferometer: Umfangssegment L = 2πR (Winkelgeschwindigkeit Ω,
Tangentialgeschwindigkeit v = ΩR). Einsetzen in die Segmentformel
`deltaT` aus `Mathverify.SagnacFormal` liefert die klassische
Flächenformel Δt = 4AΩ / (c² − Ω²R²) mit A = πR². -/

/-- Die Kreisring-Flächenformel folgt exakt aus der Segmentformel.
    Voraussetzungen: c > 0, R > 0, Ω > 0, ΩR < c (Nenner ≠ 0, mitlaufender Strahl). -/
theorem sagnac_area_circle (c R Ω : ℝ) (_hc : 0 < c) (hR : 0 < R) (hΩ : 0 < Ω)
    (hΩR : Ω * R < c) :
    deltaT (2 * π * R) c (Ω * R)
      = 4 * (π * R^2) * Ω / (c^2 - (Ω * R)^2) := by
  have hv : (0:ℝ) < Ω * R := by nlinarith
  have h1 : 0 < c - Ω * R := by linarith
  have h2 : 0 < c + Ω * R := by linarith
  have hne1 : c - Ω * R ≠ 0 := ne_of_gt h1
  have hne2 : c + Ω * R ≠ 0 := ne_of_gt h2
  have e : deltaT (2 * π * R) c (Ω * R)
      = ((2 * π * R) * (c + Ω * R) - (c - Ω * R) * (2 * π * R))
        / ((c - Ω * R) * (c + Ω * R)) := by
    simp only [deltaT]
    exact div_sub_div _ _ hne1 hne2
  rw [e]
  congr 1
  · ring
  · ring
