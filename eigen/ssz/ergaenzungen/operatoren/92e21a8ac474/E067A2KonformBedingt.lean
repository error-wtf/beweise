import Mathlib

/-!
# E-067c Teil A2-Nachprüfung: Konforme Transformation — bedingte Algebra vs. kovariante Geometrie

**Ehrliche Trennung (Prüfauftrag, bindend):**

1. **KOVARIANTE GEOMETRIE — NICHT in Lean bewiesen.** Die Konform-Identität selbst
   (Transformation des Ricci-Skalars unter `g̃ = F·g`, σ = ½·ln F) und die
   Maxwell-Dichte-Invarianz sind hier **keine** Lean-Theoreme; sie treten ausschließlich
   als **ausdrückliche Prämissen** (`hAlt`/`hWahr`-Ebene, Randbedingung `hRand`) auf.
   Ihre Zertifizierung erfolgt durch die unabhängige, exakte Koordinaten-Gegenrechnung
   mit nichtkonstantem F: `e067c_a2_conformal_gegenrechnung.py` (eigene
   Christoffel/Ricci-Implementierung, FLRW-Literaturanker, Kandidaten-Batterie mit
   Exactly-One-Zero, exakte Falsifizierung der alten Formel). Pfade + Hashes:
   ERRATUM_11_1_KONFORM.md im selben Verzeichnis. Ein kompilierter Satz über
   idealisierte Eingaben zertifiziert nicht die reale Geometrie
   (RESEARCH INTEGRITY, §5 Regel 7).

2. **BEDINGTE ALGEBRA — vollständig in Lean bewiesen.** Alles, was aus der (als
   Prämisse genommenen) Identität plus expliziter Randbuchhaltung folgt, ist hier
   bewiesen: die Einstein-Rahmen-Kinetik `Z(F) = 1/F + 3/(2·F²)` bei `F = 2 − φ`,
   ihre Positivität, die Eindeutigkeit der Z-Ablesung gegen die doppelt-große Mutante,
   und die **exakte Falsifizierung der alten Formel** (Baseline E067A2Kinetic.lean,
   Zeile 10) im Konstant-F-Limes.

**Kontext:** Minimalwirkung (P5-Konvention, G4 = F/2, F = 2 − φ):
`S = ∫√−g [F/2·R(g) − ½(∇φ)² − ¼F_μνF^μν]`, konforme Karte `g̃ = F·g`, n = 4.
Maschinell bestätigte korrekte Identität:

  `R(g) = F·[ R̃ + 6·□̃σ − 6·|∇̃σ|² ]`   (σ = ½ ln F; □̃ und |·|² w.r.t. g̃)

Die im Baseline-Header stehende Form `R(g) = F⁻¹·[R̃ − 6□̃σ − 6|∇̃σ|²]` ist die
falsche Richtung (exakt falsifiziert, Gegenrechnung Gate 2; schon im Konstant-F-Limes
um den Faktor F² falsch). Der final geerntete Wert `Z = 1/F + 3/(2F²)` bleibt korrekt.
-/

/-- Die (als Prämisse zu nehmende) transformierte Kinetik — getreue Übernahme des
Baseline-Werts. Herleitung des Koeffizienten: `kinetikkoeffizient_bedingt`. -/
noncomputable def ZFactor (F : ℝ) : ℝ := 1 / F + 3 / (2 * F ^ 2)

/-! ### Bedingte Algebra: Sektor-Bilanz → Z = 1/F + 3/(2F²)

Integranden-Ebenen (jeweils maschinell zertifiziert, Gegenrechnung Gate 4/5):
  R-Sektor : √−g·(F/2)·R(g) = √−g̃·[R̃/2 + 3·□̃σ − 3·|∇̃σ|²]
  Randterm : ∫√−g̃·6·□̃σ = 6·∮√−g̃·∂̃^νσ dΣ_ν  (reiner Fluss — Gewicht-1-Green-Identität);
             als Prämisse `hRand : I_lap = 0` (gilt z.B. bei kompakt getragenem σ oder
             verschwindendem Fluss am Rand; NICHT generell — Gegenrechnung Gate 4c/Gate 6
             zeigt einen nichtverschwindenden Box-Fluss für generisches σ).
  σ-Bilanz : |∇̃σ|² = |∇̃φ|²/(4F²)  für F = 2 − φ. -/

/-- Bedingter Hauptsatz: die Kanonisierung des Einstein-Rahmen-Bulks
`−3·|∇̃σ|² − (1/(2F))·|∇̃φ|² = −½·Z·|∇̃φ|²` ist eine exakte algebraische Identität,
und zwar genau für `Z = 1/F + 3/(2F²)`. -/
theorem kinetikkoeffizient_bedingt (F : ℝ) (hF : F ≠ 0) :
    -3 / (4 * F ^ 2) - 1 / (2 * F) = -(1 / 2) * ZFactor F := by
  show -3 / (4 * F ^ 2) - 1 / (2 * F) = -(1 / 2) * (1 / F + 3 / (2 * F ^ 2))
  field_simp
  ring

/-- Differenz zwischen der doppelt-großen Mutante `1/F + 3/F²` (Ergebnis der
fehlerhaften Gewicht-1/F-IBP-Buchhaltung im Provenienz-Skript) und dem korrekten Z. -/
theorem Z_mutante_differenz (F : ℝ) (hF : F ≠ 0) :
    (1 / F + 3 / F ^ 2) - (1 / F + 3 / (2 * F ^ 2)) = 3 / (2 * F ^ 2) := by
  field_simp
  ring

theorem Z_mutante_nicht_gleich (F : ℝ) (hF : F ≠ 0) :
    (1 / F + 3 / F ^ 2) ≠ (1 / F + 3 / (2 * F ^ 2)) := by
  intro h
  have h1 := Z_mutante_differenz F hF
  rw [h] at h1
  simp at h1
  have h2 : (3:ℝ) / (2 * F ^ 2) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hF))
  exact h2 (by linarith)

/-! ### Positivität (Ebene des Baseline-Theorems, hier re-bewiesen) -/

theorem ZFactor_pos_of_pos (F : ℝ) (hF : 0 < F) : 0 < ZFactor F := by
  have h1 : 0 < (1:ℝ) / F := div_pos (by norm_num) hF
  have hF2 : 0 < 2 * F ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos hF)
  have h2 : 0 < 3 / (2 * F ^ 2) := div_pos (by norm_num) hF2
  exact add_pos h1 h2

/-! ### Exakte Falsifizierung der alten Formel (Konstant-F-Limes)

Alte Formel (Baseline Zeile 10, Provenienz-Skript Zeile 5):
`R(g) = F⁻¹·[R̃ − 6□̃σ − 6|∇̃σ|²]`. Bei konstantem F verschwinden die Ableitungsterme;
die wahre Identität reduziert sich auf `R̃ = R/F`. Alte Formel + wahre Identität
⇒ `R = R/F²` ⇒ für R ≠ 0, F > 0 folgt F = 1 — für jedes F ≠ 1 Widerspruch.
Strukturelle Falsifizierung der Richtungsinversion, unabhängig von der
nichtkonstanten Gegenrechnung. -/

theorem alte_formel_falsch_konstantF (R Rt F : ℝ) (hF : 0 < F) (hF1 : F ≠ 1)
    (hR : R ≠ 0) (hAlt : R = Rt / F) (hWahr : Rt = R / F) : False := by
  rw [hWahr] at hAlt
  field_simp at hAlt
  -- hAlt : F ^ 2 = 1 (field_simp kürzt R mittels hR weg)
  rcases sq_eq_one_iff.mp hAlt with h | h
  · exact absurd h hF1
  · exact absurd h (by linarith)

/-- Konkreter Zahlen-Einzelnachweis: Z(3/2) = 13/6; die Mutante liefert 10/3 ≠ 13/6. -/
example : ZFactor (3 / 2 : ℝ) = 13 / 6 := by
  show 1 / (3 / 2 : ℝ) + 3 / (2 * (3 / 2 : ℝ) ^ 2) = 13 / 6
  norm_num
example : (1 / (3 / 2 : ℝ) + 3 / (3 / 2 : ℝ) ^ 2) = 10 / 3 := by norm_num
example : (10 / 3 : ℝ) ≠ 13 / 6 := by norm_num

#print axioms kinetikkoeffizient_bedingt
#print axioms ZFactor_pos_of_pos
#print axioms alte_formel_falsch_konstantF
#print axioms Z_mutante_nicht_gleich
