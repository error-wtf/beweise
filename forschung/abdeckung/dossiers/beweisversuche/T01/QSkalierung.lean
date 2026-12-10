import SSZClosureLogic

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SSZPaper.Analytic

/-! T01 FlatThresholdTarget – Beweisversuch "QSkalierung".
    Exakte Differenz und Konvexitaet der freien Energie in der Ladung Q
    bei festem Profil. Beides ist Ladungsseite des in Abschnitt 4 des
    Sammeldossiers verwendeten Stetigkeitsarguments ("nur der Term
    (Q'^2 - Q^2)/(4I) aendert sich"); der dort fehlende gleichmaessige
    untere Normschnitt fuer minimierende Folgen ist hier NICHT bewiesen.
    Nicht in den Typlisten enthalten (geprueft am 10.12.2026). -/

theorem t01_flat_energy_Q_difference (p : Parameters) (Q1 Q2 : ℝ) (f : FlatDomain p) :
    flatFunctional p Q2 f - flatFunctional p Q1 f =
      (Q2 ^ 2 - Q1 ^ 2) / (4 * normSq f.1) := by
  have hI : normSq f.1 ≠ 0 := ne_of_gt f.2.1
  have hIne : 4 * normSq f.1 ≠ 0 := mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hI
  simp only [flatFunctional, flatEnergy]
  field_simp
  ring

theorem t01_flat_energy_convex_in_Q (p : Parameters) (f : FlatDomain p)
    (Q1 Q2 t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    flatFunctional p (t * Q1 + (1 - t) * Q2) f ≤
      t * flatFunctional p Q1 f + (1 - t) * flatFunctional p Q2 f := by
  have hIp : 0 < normSq f.1 := f.2.1
  have hIne : 4 * normSq f.1 ≠ 0 := by linarith
  have hkern : 0 ≤ t * (1 - t) * (Q1 - Q2) ^ 2 :=
    mul_nonneg (mul_nonneg ht (by linarith)) (sq_nonneg _)
  have hident :
      t * flatFunctional p Q1 f + (1 - t) * flatFunctional p Q2 f
        - flatFunctional p (t * Q1 + (1 - t) * Q2) f
      = t * (1 - t) * (Q1 - Q2) ^ 2 / (4 * normSq f.1) := by
    simp only [flatFunctional, flatEnergy]
    field_simp
    ring
  have hdiv : 0 ≤ t * (1 - t) * (Q1 - Q2) ^ 2 / (4 * normSq f.1) :=
    div_nonneg hkern (by linarith)
  linarith

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.t01_flat_energy_Q_difference
#print axioms SSZPaper.Analytic.t01_flat_energy_convex_in_Q
