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

/-
REPAIR v2 (2026-11-24, mathverify-closure.j159fyv5/ssz-reduction) —
Reproduktion der eingefrorenen ZIP-Baseline (Mathverify_new.zip, Mitglied
bytegleich mit baseline/ und local-repo-sources/, sha256 e5dbd272…) unter
Lean 4.35.0-rc4 + mathlib 2da3ab0a20dc (gepinnte .lake/packages aus
/home/error/math-verify) schlug FEHL (EXIT=1, 5 Fehlerblöcke; beide
#print axioms mit sorryAx — der Baselinestatus "FORMALLY_PROVED" war unter
dieser Pin ungültig). Ursachen: mathlib-Signaturdrift/Argumentfehler in den
BEWEISEN (div_ne_zero-Argumentreihenfolge, neg_ne_zero auf 4ℓb1 statt ℓb1,
rw [mul_neg] ohne Muster, nonsing_inv_mul erwartet IsUnit det K).
Diese v2 repariert NUR die Beweiskörper. Die Satztypen (defs b1…P22,
beide theorem-Statements, Hypothesen, Namensraum) sind gegen v1
byte-identisch. Keine Fit-Kette, keine numerischen Werte.
KEINE Behauptung: der Konditionalsatz G = fh•K wird hier NICHT aus der
Wirkung hergeleitet — er bleibt explizite Voraussetzung (B2-Satz gilt für
beliebiges invertierbares K und beliebiges fh; Rang/Freiheitsgrad-Scope
siehe SCOPE_RANK_FREIHEITSGRAD.md im Arbeitsverzeichnis).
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
  have hsum : -b4 a3 f * aq ell a4 a3 + ell * b5 a4 f = 2 * ell * b1 a4 f := by
    unfold b4 aq b5 b1
    field_simp
    ring
  have h2f : (2:ℝ) * f ≠ 0 := mul_ne_zero (by norm_num) hf
  have hb1 : b1 a4 f ≠ 0 := by
    unfold b1
    exact div_ne_zero ha4 h2f
  have hden : 4 * ell * b1 a4 f ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) hEll) hb1
  have hx : (2 * ell * b1 a4 f) ^ 2 = (4 * ell * b1 a4 f) * (ell * b1 a4 f) := by ring
  unfold P22 d1
  rw [hsum, hx, ← neg_mul, neg_mul_comm, mul_div_cancel_left₀ _ hden]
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

set_option pp.universes true in
open Lean Elab Command Meta in
run_cmd do
  for n in #[``E067LeanB.aq, ``E067LeanB.b1, ``E067LeanB.b4, ``E067LeanB.b5, ``E067LeanB.d1, ``E067LeanB.P22, ``E067LeanB.P22_vanishes, ``E067LeanB.luminal_instance] do
    let ci ← getConstInfo n
    let some v := ci.value? (allowOpaque := true) | throwError "opaque/unreadable: {n}"
    let t ← liftTermElabM (Meta.ppExpr ci.type)
    let ns := fun (xs : Array Name) => toJson (xs.map toString)
    let j := Json.mkObj [("name",toJson (toString n)),("statement",toJson (toString t)),("type_refs",ns ci.type.getUsedConstants),("body_refs",ns v.getUsedConstants),("axioms",ns (← Lean.collectAxioms n))]
    logInfo m!"NODE {j.compress}"
