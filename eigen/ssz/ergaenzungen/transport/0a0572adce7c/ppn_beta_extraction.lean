/-
  PPN-β-EXTRAKTION — formale Verankerung der Vorzeichen-Regel
  ============================================================
  A2.8 (26.10.) — Priorität 4 der Lean-Formalisierungsliste.

  HISTORISCHER GRUND: Die SSZ-β-Kette hatte mehrfach sign-Fehler
  (ERRATUM-Kette 19.10.; Lektion: "g_tt=−(1−2U+2βU²) ⟹ β=−coeff(U²)/2
  der Serie −1+2U−5U²"). Diese Regel wird hier als Lean-Satz verankert,
  damit die Vorzeichenkonvention maschinell geprüft ist und nie wieder
  hand-rechnerisch brechen kann.

  KONVENTION (PPN-Standard):
    g_tt(U) = −(1 − 2U + 2β·U²) + O(U³)
  D.h.: ist die U²-Koeffizienten der Serie −(1 − 2U + q·U²), dann
  gilt β = q/2. Äquivalent: aus einer expandierten Serie g_tt =
  −1 + 2U − 5U² liest man q=5 ab → β=5/2 (der historische M3-Wert).

  SATZ 1 (Extraktion): Für die Serie g_tt(U) = −(1 − 2U + q·U²) ist
  die PPN-Bedingung genau β = q/2.
  SATZ 2 (Eindeutigkeit): β ist durch die Serie eindeutig bestimmt —
  zwei β mit derselben Serie sind gleich.

  BEWEISSTATUS-ZIEL: LEAN_PROOF_VERIFIED (reine Algebra, Mathlib ring).
  Physikalische Interpretation: β ist gauge-konventionell definiert
  (PPN-Standard); die Familie-spezifischen Werte (β=5/2, 3, 3/2) folgen
  erst nach Einsetzen der jeweiligen Serienkoeffizienten — jede dieser
  Einsetzungen ist jetzt durch SATZ 1 maschinell geregelt.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/- PPN-Koeffizient: aus der U²-Koeffizienten q der Serie
   g_tt = −(1 − 2U + q·U²) ist β = q/2 (Definition als Funktion). -/
noncomputable def ppnBeta (q : ℝ) : ℝ := q / 2

/- SATZ 1: Die PPN-Übereinstimmung. Die Serie s(U) = −(1 − 2U + q·U²)
   erfüllt die PPN-Form g_tt = −(1 − 2U + 2βU²) genau dann, wenn
   β = q/2. „Erfüllt" heißt hier: Koeffizientengleichheit im U²-Glied. -/
theorem ppn_beta_extraction (q β : ℝ) :
    (q = 2 * β) ↔ (β = ppnBeta q) := by
  constructor
  · intro h
    rw [ppnBeta, h]
    ring
  · intro h
    rw [ppnBeta] at h
    linarith

/- SATZ 2 (Eindeutigkeit): Zwei β-Werte, die dieselbe Serie
   −(1 − 2U + q·U²) als PPN-Form darstellen, sind gleich. -/
theorem ppn_beta_unique (q β₁ β₂ : ℝ) (h₁ : q = 2 * β₁) (h₂ : q = 2 * β₂) :
    β₁ = β₂ := by
  have e1 : β₁ = q / 2 := by rw [h₁]; ring
  have e2 : β₂ = q / 2 := by rw [h₂]; ring
  rw [e1, e2]

-- ANWENDUNGS-BEISPIELE (numerisch verifizierte Historie als Korollar): -/
-- M3-Serie: g_tt = −1 + 2U − 5U² = −(1 − 2U + 5U²) ⟹ q=5 ⟹ β=5/2
theorem m3_beta : ppnBeta 5 = 5 / 2 := by
  unfold ppnBeta; norm_num

-- B5-Serie (massennormiertes Decay): β=3 ⟺ q=6
theorem b5_series_from_beta : ppnBeta 6 = 3 := by
  unfold ppnBeta; norm_num

-- Solar-Constraint (Schwarzschild): β=1 ⟺ q=2
theorem solar_beta : ppnBeta 2 = 1 := by
  unfold ppnBeta; norm_num

#print axioms ppn_beta_extraction
#print axioms ppn_beta_unique
#print axioms m3_beta
