import Mathlib

namespace SagnacFormal

/-! # Sagnac-Laufzeitdifferenz

Klassische Sagnac-Geometrie: Zweier-Ring mit Umfang L, Signalgeschwindigkeit c
und Tangentialgeschwindigkeit v. Die Laufzeitdifferenz ist

  Δt = L/(c−v) − L/(c+v).

Formalisiert werden: Ruhesystem (Δt = 0), Richtungsumkehr (Δt(−v) = −Δt(v))
und der Sagnac-Vorzeichen-Effekt: 0 < v < c → Δt > 0, −c < v < 0 → Δt < 0. -/

noncomputable def deltaT (L c v : ℝ) : ℝ :=
  L / (c - v) - L / (c + v)

/-- Ruhesystem (v = 0): keine Laufzeitdifferenz. -/
theorem deltaT_at_rest (L c : ℝ) : deltaT L c 0 = 0 := by
  simp [deltaT]

/-- Richtungsumkehr: Spiegelung von v kehrt das Vorzeichen von Δt um. -/
theorem deltaT_reverse (L c v : ℝ) :
    deltaT L c (-v) = -deltaT L c v := by
  simp [deltaT]
  ring

/-- Sagnac-Effekt, mitlaufender Strahl: 0 < v < c → Δt > 0. -/
theorem deltaT_pos (L c v : ℝ) (hL : 0 < L) (hc : 0 < c) (hv : 0 < v) (hvc : v < c) :
    0 < deltaT L c v := by
  have h1 : 0 < c - v := by linarith
  have h2 : 0 < c + v := by linarith
  have hd : 0 < (c - v) * (c + v) := mul_pos h1 h2
  have key : 0 < L * ((c + v) - (c - v)) := by nlinarith
  have e : L / (c - v) - L / (c + v)
      = L * ((c + v) - (c - v)) / ((c - v) * (c + v)) := by
    field_simp
  show 0 < L / (c - v) - L / (c + v)
  rw [e]
  exact div_pos key hd

/-- Sagnac-Effekt, gegenlaufender Strahl: −c < v < 0 → Δt < 0. -/
theorem deltaT_neg (L c v : ℝ) (hL : 0 < L) (hc : 0 < c) (hv : v < 0) (hvc : -c < v) :
    deltaT L c v < 0 := by
  have hpos := deltaT_pos L c (-v) hL hc (by linarith) (by linarith)
  rw [deltaT] at hpos
  have h2 := deltaT_reverse L c v
  rw [deltaT, deltaT] at h2
  show L / (c - v) - L / (c + v) < 0
  linarith

end SagnacFormal
