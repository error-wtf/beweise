/-
E-067 LEAN B — Operator-Strang: Slot-Identitäten + P22-Verschwinden.
BEWIESENE SÄTZE über FREIEN Slot-Parametern (keine numerischen Werte, kein
Fit): die Constraint-Identitäten der Reduktion gelten strukturell.
(B1) P22 = −(−b4·aq + ℓ·b5)²/(4ℓ·b1) + ℓ·d1 verschwindet identisch unter
     den Slot-Definitionen b1=a4/(2f), b5=−2b1, d1=b1, b4=−2a3/f,
     aq=ℓa4/a3 (replay.symbolic Z.39/42: P22_from_h1 == 0, exakt).
(B2) Luminal-Instanz: K⁻¹(fh•K) = fh•I — unter der Hypothese G = fh•K
     sind alle charakteristischen Geschwindigkeiten √(fh) (läuft in
     LEAN A symbol_under_identity/no_other_roots ein).
Kein sorry, kein admit. Status: FORMALLY_PROVED (Strukturidentitäten).
Offene Verpflichtung (dokumentiert): INSTANZIERUNG der Hypothese G = fh•K
an den P5-Hintergrund (Stage 2/3) und das P21-Rang-Argument.
-/
import Mathlib

namespace E067LeanB

/-- Slot-Definitionen (emit_from_primitives, freie Parameter). -/
noncomputable def b1 (a4 f : ℝ) : ℝ := a4 / (2 * f)
noncomputable def b5 (a4 f : ℝ) : ℝ := -2 * b1 a4 f
noncomputable def b4 (a3 f : ℝ) : ℝ := -2 * a3 / f
noncomputable def d1 (a4 f : ℝ) : ℝ := b1 a4 f
noncomputable def aq (ell a4 a3 : ℝ) : ℝ := ell * a4 / a3
noncomputable def P22 (a3 a4 f ell : ℝ) : ℝ :=
  -((-b4 a3 f * aq ell a4 a3 + ell * b5 a4 f) ^ 2) / (4 * ell * b1 a4 f)
    + ell * d1 a4 f

/-- (B1) P22 verschwindet identisch unter den Slot-Definitionen.
Kern: −b4·aq + ℓ·b5 = 2ℓ·b1 (reine Algebra), also Term −(2ℓb1)²/(4ℓb1)
= −ℓb1 und +ℓd1 = +ℓb1 → Summe 0. -/
theorem P22_vanishes (a3 a4 f ell : ℝ)
    (ha3 : a3 ≠ 0) (hf : f ≠ 0) (hEll : ell ≠ 0) (ha4 : a4 ≠ 0) :
    P22 a3 a4 f ell = 0 := by
  have _ha3 := ha3
  have hsum : -b4 a3 f * aq ell a4 a3 + ell * b5 a4 f = 2 * ell * b1 a4 f := by
    unfold b4 aq b5 b1
    field_simp
    ring
  have hden : 4 * ell * b1 a4 f ≠ 0 := by
    unfold b1
    exact mul_ne_zero (mul_ne_zero (by norm_num) hEll)
      (div_ne_zero ha4 (mul_ne_zero (by norm_num) hf))
  have hx : (2 * ell * b1 a4 f) ^ 2 = (4 * ell * b1 a4 f) * (ell * b1 a4 f) := by ring
  have hterm : -((4 * ell * b1 a4 f) * (ell * b1 a4 f)) / (4 * ell * b1 a4 f)
      = -(ell * b1 a4 f) := by
    rw [neg_div, mul_div_cancel_left₀ _ hden]
  unfold P22 d1
  rw [hsum, hx, hterm]
  ring

/-- (B2) Luminal-Instanz: die Identität G = fh•K gibt K⁻¹G = fh•I. -/
theorem luminal_instance (K : Matrix (Fin 3) (Fin 3) ℝ) (fh : ℝ)
    (hK : Matrix.det K ≠ 0) :
    K⁻¹ * (fh • K) = fh • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  calc K⁻¹ * (fh • K) = fh • (K⁻¹ * K) := by
        rw [Matrix.mul_smul]
    _ = fh • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        rw [Matrix.nonsing_inv_mul K (isUnit_iff_ne_zero.mpr hK)]

end E067LeanB

#print axioms E067LeanB.P22_vanishes
#print axioms E067LeanB.luminal_instance
