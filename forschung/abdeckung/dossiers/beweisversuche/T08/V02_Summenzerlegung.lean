import SSZPaperAll

/-! T08 Beweisversuch V02: Zerlegung der gemeinsamen Konvergenz in T08.
    Die dritte Konjunktion der Zielkonklusion fordert
    `Tendsto (fun n => A n + B n + C n) atTop (nhds 0)` für die drei
    Distanzintegrale. Für nichtnegative Folgen ist das äquivalent zur
    Konvergenz jeder Einzelkomponente. Zusätzlich: die drei Distanzintegrale
    sind punktweise nichtnegativ, ohne jede Integrabilitätsvoraussetzung.
    Damit darf ein Kompaktheitsbeweis die drei Terme getrennt kontrollieren.
    Kategorie (a) im Dossier: neue Teilbeweise. -/

noncomputable section
open Filter Real

namespace T08.V02

private theorem squeeze_zero {F S : ℕ → ℝ}
    (hF : ∀ n, 0 ≤ F n) (hle : ∀ n, F n ≤ S n)
    (hS : Filter.Tendsto S Filter.atTop (nhds 0)) :
    Filter.Tendsto F Filter.atTop (nhds 0) := by
  refine Metric.tendsto_atTop.mpr fun eps heps => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hS eps heps
  refine ⟨N, fun n hn => ?_⟩
  have hSn := hN n hn
  rw [Real.dist_eq, sub_zero] at hSn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF n)]
  calc F n ≤ S n := hle n
    _ ≤ |S n| := le_abs_self (S n)
    _ < eps := hSn

/-- Äquivalenzform der T08-Konvergenzkonjunktion für nichtnegative Folgen:
    Summe gegen null konvergiert genau dann, wenn jede Komponente es tut. -/
theorem sum_three_tendsto_zero_iff {A B C : ℕ → ℝ}
    (hA : ∀ n, 0 ≤ A n) (hB : ∀ n, 0 ≤ B n) (hC : ∀ n, 0 ≤ C n) :
    (Filter.Tendsto (fun n => A n + B n + C n) Filter.atTop (nhds 0) ↔
      (Filter.Tendsto A Filter.atTop (nhds 0) ∧
      Filter.Tendsto B Filter.atTop (nhds 0) ∧
      Filter.Tendsto C Filter.atTop (nhds 0))) := by
  constructor
  · intro h
    refine ⟨squeeze_zero hA (fun n => by linarith [hB n, hC n]) h,
      squeeze_zero hB (fun n => by linarith [hA n, hC n]) h,
      squeeze_zero hC (fun n => by linarith [hA n, hB n]) h⟩
  · rintro ⟨h1, h2, h3⟩
    simpa only [add_zero] using (h1.add h2).add h3

/-- Das Materie-Distanzintegral ist nichtnegativ (für alle Profile und
    Verschiebungen, ohne Integrabilitätsvoraussetzung). -/
theorem matterDistanceSq_nonneg (f g : SSZPaper.Analytic.MatterProfile)
    (a : SSZPaper.Analytic.Space) :
    0 ≤ SSZPaper.Analytic.matterDistanceSq f g a := by
  simp only [SSZPaper.Analytic.matterDistanceSq]
  refine add_nonneg ?_ ?_
  · exact MeasureTheory.integral_nonneg fun x =>
      add_nonneg (sq_nonneg _) (sq_nonneg _)
  · exact MeasureTheory.integral_nonneg fun x =>
      Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Das Feld-Distanzintegral (quadratisch) ist nichtnegativ. -/
theorem fieldDistanceSq_nonneg (y z : SSZPaper.Analytic.SegmentProfile)
    (a : SSZPaper.Analytic.Space) :
    0 ≤ SSZPaper.Analytic.fieldDistanceSq y z a := by
  simp only [SSZPaper.Analytic.fieldDistanceSq]
  exact MeasureTheory.integral_nonneg fun x =>
    Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Das Feld-Distanzintegral (quartisch) ist nichtnegativ. -/
theorem fieldDistanceFourth_nonneg (y z : SSZPaper.Analytic.SegmentProfile)
    (a : SSZPaper.Analytic.Space) :
    0 ≤ SSZPaper.Analytic.fieldDistanceFourth y z a := by
  simp only [SSZPaper.Analytic.fieldDistanceFourth]
  exact MeasureTheory.integral_nonneg fun x => sq_nonneg _

/-- Zielform: Aus der Summenkonvergenz in `QuarticCompactnessTarget` folgt
    die getrennte Konvergenz aller drei Distanzintegrale. -/
theorem target_distance_decomposition
    (fseq : ℕ → SSZPaper.Analytic.MatterProfile)
    (uM : SSZPaper.Analytic.MatterProfile)
    (yseq : ℕ → SSZPaper.Analytic.SegmentProfile)
    (uY : SSZPaper.Analytic.SegmentProfile)
    (shift : ℕ → SSZPaper.Analytic.Space)
    (h : Filter.Tendsto (fun n =>
        SSZPaper.Analytic.matterDistanceSq (fseq n) uM (shift n) +
        SSZPaper.Analytic.fieldDistanceSq (yseq n) uY (shift n) +
        SSZPaper.Analytic.fieldDistanceFourth (yseq n) uY (shift n))
        Filter.atTop (nhds 0)) :
    Filter.Tendsto
        (fun n => SSZPaper.Analytic.matterDistanceSq (fseq n) uM (shift n))
        Filter.atTop (nhds 0) ∧
    Filter.Tendsto
        (fun n => SSZPaper.Analytic.fieldDistanceSq (yseq n) uY (shift n))
        Filter.atTop (nhds 0) ∧
    Filter.Tendsto
        (fun n => SSZPaper.Analytic.fieldDistanceFourth (yseq n) uY (shift n))
        Filter.atTop (nhds 0) :=
  (sum_three_tendsto_zero_iff
    (fun n => matterDistanceSq_nonneg (fseq n) uM (shift n))
    (fun n => fieldDistanceSq_nonneg (yseq n) uY (shift n))
    (fun n => fieldDistanceFourth_nonneg (yseq n) uY (shift n))).mp h

end T08.V02

#print axioms T08.V02.sum_three_tendsto_zero_iff
#print axioms T08.V02.matterDistanceSq_nonneg
#print axioms T08.V02.fieldDistanceSq_nonneg
#print axioms T08.V02.fieldDistanceFourth_nonneg
#print axioms T08.V02.target_distance_decomposition
#print axioms T08.V02.squeeze_zero
