import FivePhaseTorusConjugacy

/-!
# Erratum zu `FivePhaseTorusConjugacy`: die gesperrten Torus-Konjugationen standen in vertauschter Richtung

Die im eingefrorenen Skelett `WORK/skeletons/FivePhaseTorusConjugacy.lean`
(Archiv: `.bak_vor_erratum_20261218`) gesperrten Aussagen

    intAction catM4 (intAction conjU x) = intAction conjU (intAction goldBH (intAction goldBH x))
    intAction fibQ4 (intAction conjU x) = intAction conjU (intAction goldBH x)

sind falsch. Sie besagen `catM4 · U = U · B_H²` bzw. `Q ⊕ Q · U = U · B_H` und widersprechen damit den
im selben Skelett gesperrten (und bewiesenen) Aussagen `conjugation_catM` (`U⁻¹ B_H² U = M ⊕ M`) und
`conjugation_fibQ` (`U⁻¹ B_H U = Q ⊕ Q`). Die korrekten Richtungen stehen in `FivePhaseTorusConjugacy`
(`torus_conjugacy_catM`, `torus_conjugacy_fibQ`). Hier die Widerlegung der ursprünglichen Fassungen am
Toruspunkt mit Lift `(0, 1/8, 0, 0)`; in der Koordinate `1` steht links `1/8` und rechts `0`.
Die Berechnung der Matrix-Vektoren läuft über `ℝ`, der Schluss auf Verschiedenheit über
`AddCircle.coe_eq_zero_iff` (ohne `decide` auf reellen Zahlen, ohne `native_decide`).
HERMES / ZCode (Orchestrator), 18.12.2026. Beweisarchitektur: Agent C4 (Befund), Nachrechnung: Orchestrator.
-/

open Matrix Real
open scoped BigOperators

set_option autoImplicit false

namespace CarmenCore.V25.FivePhaseTorusConjugacyErratum

open CarmenCore.V25

/-- Wirkung einer ganzzahligen Matrix auf einen Toruspunkt mit reellem Lift `y` (Eintrag für Eintrag). -/
private theorem intAction_circle_real (A : Matrix (Fin 4) (Fin 4) ℤ) (y : Fin 4 → ℝ) :
    intAction A (fun j => ((y j : ℝ) : UnitAddCircle))
      = fun i => ∑ j, (((A i j : ℝ) * y j : ℝ) : UnitAddCircle) := by
  funext i
  simp only [intAction, ← AddCircle.coe_zsmul, zsmul_eq_mul]

/-- Die Projektion `ℝ → ℝ/ℤ` ist ein Homomorphismus: Summen lassen sich herausziehen. -/
private theorem coe_sum_circle {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((Finset.sum s fun j => f j : ℝ) : UnitAddCircle) = Finset.sum s fun j => (f j : UnitAddCircle) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, AddCircle.coe_add, ih]

/-- `1/8` ist auf dem Einheitstorus nicht `0` (kein ganzzahliges Vielfaches von `1`). -/
private theorem one_div_eight_ne_zero : ((1 / 8 : ℝ) : UnitAddCircle) ≠ 0 := by
  rw [ne_eq, AddCircle.coe_eq_zero_iff]
  rintro ⟨n, hn⟩
  have hn' : (n : ℝ) = 1 / 8 := by rw [← hn]; simp
  have h8 : (n : ℝ) * 8 = 1 := by rw [hn']; ring
  have h9 : n * 8 = 1 := by exact_mod_cast h8
  omega

/-- Die gesperrte Aussage `catM4 (U x) = U (B_H² x)` ist falsch (Gegenbeispiel: Lift `(0, 1/8, 0, 0)`,
Koordinate `1`: links `1/8`, rechts `0`). -/
theorem torus_conjugacy_catM_original_false :
    ¬ ∀ x : Fin 4 → UnitAddCircle,
      intAction catM4 (intAction conjU x) = intAction conjU (intAction goldBH (intAction goldBH x)) := by
  intro h
  have hx := h (fun j => ((![0, 1 / 8, 0, 0] : Fin 4 → ℝ) j : UnitAddCircle))
  rw [← intAction_mul, ← intAction_mul, ← intAction_mul, intAction_circle_real, intAction_circle_real] at hx
  have h1 := congrFun hx 1
  have hL : ∑ j, (((catM4 * conjU) 1 j : ℝ) * (![0, 1 / 8, 0, 0] : Fin 4 → ℝ) j : ℝ) = 1 / 8 := by
    simp [Fin.sum_univ_four, catM4, conjU]
  have hR : ∑ j, (((conjU * goldBH * goldBH) 1 j : ℝ) * (![0, 1 / 8, 0, 0] : Fin 4 → ℝ) j : ℝ) = 0 := by
    simp [Fin.sum_univ_four, conjU, goldBH]
  rw [← coe_sum_circle, ← coe_sum_circle, hL, hR] at h1
  simp only [AddCircle.coe_zero] at h1
  exact one_div_eight_ne_zero h1

/-- Die gesperrte Aussage `fibQ4 (U x) = U (B_H x)` ist falsch (Gegenbeispiel: Lift `(0, 1/8, 0, 0)`,
Koordinate `1`: links `1/8`, rechts `0`). -/
theorem torus_conjugacy_fibQ_original_false :
    ¬ ∀ x : Fin 4 → UnitAddCircle,
      intAction fibQ4 (intAction conjU x) = intAction conjU (intAction goldBH x) := by
  intro h
  have hx := h (fun j => ((![0, 1 / 8, 0, 0] : Fin 4 → ℝ) j : UnitAddCircle))
  rw [← intAction_mul, ← intAction_mul, intAction_circle_real, intAction_circle_real] at hx
  have h1 := congrFun hx 1
  have hL : ∑ j, (((fibQ4 * conjU) 1 j : ℝ) * (![0, 1 / 8, 0, 0] : Fin 4 → ℝ) j : ℝ) = 1 / 8 := by
    simp [Fin.sum_univ_four, fibQ4, conjU]
  have hR : ∑ j, (((conjU * goldBH) 1 j : ℝ) * (![0, 1 / 8, 0, 0] : Fin 4 → ℝ) j : ℝ) = 0 := by
    simp [Fin.sum_univ_four, conjU, goldBH]
  rw [← coe_sum_circle, ← coe_sum_circle, hL, hR] at h1
  simp only [AddCircle.coe_zero] at h1
  exact one_div_eight_ne_zero h1

end CarmenCore.V25.FivePhaseTorusConjugacyErratum
