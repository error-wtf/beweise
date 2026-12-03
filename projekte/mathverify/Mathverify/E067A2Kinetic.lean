import Mathlib

/-!
# E-067c Teil A2: Positivität des skalaren kinetischen Faktors

Minimalwirkung (P5-Konvention, G4 = F/2 mit F = 2 − phi):
S = ∫√−g [F/2·R − ½(∇φ)² − ¼F_μνF^μν].
Konforme Transformation g̃ = F·g ⇒ Einstein-Rahmen-Kinetik:
Z(φ) = 1/F + 3/(2F²)  [Herleitung: Konform-Identität
R(g) = F⁻¹[R̃ − 6□̃σ − 6|∇̃σ|²], σ = ½lnF, mit Volumen F⁻²√−g̃;
extern verifiziert: src/e067c_a2_conformal.py, sympy-Identität True].
Dieser Satz beweist die Positivitätsebene für F > 0.
-/

/-- Der transformierte kinetische Faktor (nach Konform-Transformation). -/
noncomputable def ZFactor (F : ℝ) : ℝ := 1 / F + 3 / (2 * F ^ 2)

/-- **Haupttheorem A2**: Z(F) > 0 für alle F > 0.
Beide Summanden sind positiv (div_pos mit F>0 bzw. F²>0). -/
theorem Z_pos_of_pos (F : ℝ) (hF : 0 < F) : 0 < ZFactor F := by
  have h1 : 0 < 1 / F := div_pos (by norm_num : (0:ℝ) < 1) hF
  have hF2 : 0 < 2 * F ^ 2 := by
    have hsq : 0 < F ^ 2 := sq_pos_of_pos hF
    have h2 : (0:ℝ) < 2 := by norm_num
    exact mul_pos h2 hsq
  have h2t : 0 < 3 / (2 * F ^ 2) := div_pos (by norm_num : (0:ℝ) < 3) hF2
  exact add_pos h1 h2t

/-- Das Zentrum der P5-Domäne: F ≈ 1.0024 (gemessen, min über Grid) —
konkretes Positivitäts-Beispiel mit rationalem Nachbarn. -/
theorem Z_at_10024 : ZFactor (10024 / 10000) = 1 / (10024 / 10000) + 3 / (2 * (10024 / 10000) ^ 2) := rfl

/-- Positivität am konkreten Domänenwert F = 1.0024. -/
theorem Z_pos_at_domain : 0 < ZFactor (10024 / 10000) :=
  Z_pos_of_pos (10024 / 10000) (by norm_num)

#print axioms Z_pos_of_pos
#print axioms Z_pos_at_domain
