/-
E-067 LEAN A — Kovarianter Strang: Luminal-Kegelfaktorisierung + Z-Positivität.
BEDINGTE SÄTZE (ehrlich klassifiziert): Die Hypothese G = fh • K ist eine
EXPLIZITE Voraussetzung — sie ist NICHT hier aus der Wirkung bewiesen
(Beweispflicht: Stage 2/3 + späterer Lean-Import). Bewiesen wird:
(A1) det(c•K) = c³·det K für invertierbares 3×3-K (Faktorisierungs-Kern);
(A2) unter G = fh•K: Hauptsymbol = (ν²−fh)³·det K — dreifache Nullstelle;
(A3) für ν² ≠ fh ist das Hauptsymbol invertierbar (keine weiteren Wurzeln);
(A4) Z(φ) > 0 für 2−φ > 0 (Kern der A2-Konform-Positivität, nachgetragen).
Kein sorry, kein admit. Status: FORMALLY_PROVED (als bedingte Sätze).
-/

import Mathlib

namespace E067LeanA

/-- (A1) Skalar-Faktorisierung der Determinante für 3×3. -/
theorem det_smul_three (K : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    Matrix.det (c • K) = c ^ 3 * Matrix.det K := by
  rw [Matrix.det_smul, Fintype.card_fin]

/-- (A2) Unter der Identität G = fh•K faktorisiert das Hauptsymbol

det(ν²K − G) = (ν² − fh)³ · det K. -/
theorem symbol_under_identity (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ)
    (hG : G = fh • K) :
    Matrix.det (ν^2 • K - G) = (ν^2 - fh) ^ 3 * Matrix.det K := by
  subst hG
  rw [← sub_smul, det_smul_three]

/-- (A3) Für ν² ≠ fh ist ν²•K − G invertierbar: die einzige Wurzel des
Pencils ist der luminaler Kegel ν² = fh. -/
theorem no_other_roots (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ)
    (hK : Matrix.det K ≠ 0) (hG : G = fh • K) (hν : ν^2 ≠ fh) :
    Matrix.det (ν^2 • K - G) ≠ 0 := by
  subst hG
  have hf : (ν^2 - fh) ^ 3 * Matrix.det K ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (sub_ne_zero_of_ne hν)) hK
  rw [← sub_smul, det_smul_three]
  exact hf

/-- (A4) Z(φ)-Positivität: Z = 1/(2−φ) + 3/(2(2−φ)²) > 0 für 2−φ > 0.
(Kern der E067A2-Konform-Transformation; hier als isolierter Satz.) -/
theorem Z_positivity (φ : ℝ) (hφ : 2 - φ > 0) :
    0 < 1 / (2 - φ) + 3 / (2 * (2 - φ) ^ 2) := by
  have h2 : 0 < (2 - φ) ^ 2 := sq_pos_of_pos hφ
  have h4 : 0 < 2 * (2 - φ) ^ 2 := by linarith
  have h5 : 0 < 3 / (2 * (2 - φ) ^ 2) := div_pos (by norm_num) h4
  rw [one_div]
  have h6 : 0 < (2 - φ)⁻¹ := inv_pos.mpr hφ
  linarith

end E067LeanA

#print axioms E067LeanA.det_smul_three
#print axioms E067LeanA.symbol_under_identity
#print axioms E067LeanA.no_other_roots
#print axioms E067LeanA.Z_positivity
