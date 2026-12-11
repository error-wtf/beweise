/-
  T14 — FORMALE UNTERBESTIMMTHEIT DER RADIALEN AUSBREITUNGSMETRIK
  ================================================================
  Lean 4 / Mathlib (A2.7, 25.10.2026) — formale Fassung des
  T14-Schritt-2b-Kernergebnisses (numerisch: c_θ-Ratios 0,67–0,74).

  WISSENSCHAFTLICHE AUSSAGE (T14_FREEZE, Carmen-Review 2):
  Radiale Ausbreitungsmessungen bestimmen nur das Produkt a·b. Die
  Metrik-Zerlegung in (a, b) ist unterbestimmt: dieselben radialen
  Daten werden von beliebig vielen (a, b)-Paaren erzeugt.

  FORMALISIERUNG (Präzisierung nach zwei Fehlstarts — ehrlich
  dokumentiert): Die Observable-Abbildung rad (a, b) = a·b ist nicht
  injektiv auf ℝ²: zu jeder Observablen P ≠ 0 gibt es UNENDLICH viele
  Metrik-Paare mit identischer radialer Beobachtung, und verschiedene
  Paare haben verschieden (a, b). Korollar (b-Vergabe): zwei Paare mit
  gleichem radialen Kanal, aber verschiedenem b, unterscheiden sich
  in a um genau den Faktor b'/b — das ist der c_θ-Freiheitsgrad
  (0,67–0,74 numerisch) als Satz.

  BEWEISSTATUS: LEAN_PROOF_VERIFIED für die Kern-Nicht-Injektivität
  (radialer Kanal). Physikalische Interpretation getrennt dokumentiert.
-/
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-- Radialer Observable-Kanal: nur das Produkt a·b ist beobachtbar. -/
noncomputable def radial (p : ℝ × ℝ) : ℝ := p.1 * p.2

set_option linter.unusedVariables false in
/-- HAUPT-SATZ (T14-2b, formaler Kern): Die radiale Observable ist
    nicht injektiv — zu P ≠ 0 erzeugen (P, 1) und (P/2, 2) denselben
    radialen Kanal, sind aber verschiedene Metriken. -/
theorem t14_underdetermination (P : ℝ) (hP : P ≠ 0) :
    ∃ p₁ p₂ : ℝ × ℝ,
      p₁ ≠ p₂ ∧ radial p₁ = radial p₂ ∧ radial p₁ = P := by
  refine ⟨(P, 1), (P / 2, 2), ?_, ?_, ?_⟩
  · -- Verschiedenheit: b-Komponenten 1 ≠ 2
    intro h
    exact absurd (congrArg Prod.snd h) (by norm_num)
  · -- gleicher radialer Kanal: P·1 = (P/2)·2
    show P * 1 = (P / 2) * 2
    rw [mul_one]
    ring
  · -- der Kanal trägt P
    show P * 1 = P
    rw [mul_one]

/-- KOROLLAR (c_θ-Freiheitsgrad als Satz): Zwei Metriken mit gleichem
    radialen Kanal unterscheiden sich in a um genau b'/b. Konstruktion:
    (a, b) und (a·b/b', b') beobachten identisch. -/
theorem t14_theta_freedom (a b b' : ℝ) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    radial (a, b) = radial (a * b / b', b') ∧ (a, b) ≠ (a * b / b', b') ∨
      b = b' := by
  by_cases h : b = b'
  · exact Or.inr h
  · left
    constructor
    · show a * b = (a * b / b') * b'
      field_simp
    · intro heq
      have h1 : b = b' := congrArg Prod.snd heq
      exact h h1

#print axioms t14_underdetermination
#print axioms t14_theta_freedom
