import korrektur.M1Grund

/-! Unabhängiger eigener Beweisweg für den Fundamentalsatz der Variationsrechnung (Gegenprüfung zu
    `SSZ.M1.ae_eq_zero_of_forall_integral_mul_eq_zero`, das den Mathlib-Satz
    `ae_eq_zero_of_integral_contDiff_smul_eq_zero` verwendet).

    Weg (eigene Herleitung, Herleitungsdokument M1/HERLEITUNGEN/M1_Grundlagen.md, Abschnitt 3b):
    Sei u lokal integrierbar mit ∫ u·test = 0 für alle glatten kompakt getragenen test.
    1. kern n ist ein normierbarer glatter Kern mit Radien 1/(n+2) < 1/(n+1) → 0 und rOut ≤ 2·rIn.
    2. Für jedes x₀ ist s ↦ (kern n).normed volume (x₀ − s) eine glatte kompakt getragene Funktion
       (Träger in der abgeschlossenen Kugel um x₀ mit Radius rOut), also eine zulässige Testfunktion.
    3. Die Faltung (kern n ⋆ u)(x₀) = ∫ (kern n)(t)·u(x₀ − t) dt ist nach der Substitution t ↦ x₀ − t
       (Lebesgue-Maß reflexionsinvariant) gleich ∫ (kern n)(x₀ − s)·u(s) ds, also nach Voraussetzung 0.
    4. Die Faltung normierter Kerne konvergiert für lokal integrierbares u fast überall gegen u
       (Lebesguescher Differenzierungssatz; hier Mathlib: ae_convolution_tendsto_right_of_locallyIntegrable).
    5. Also konvergiert die Nullfolge fast überall gegen u(x₀), d. h. u(x₀) = 0 fast überall.
    Fremd sind die Sätze 4 (Mathlib) sowie Existenz und Glätte der Kerne (Mathlib); die Schritte 2 und 3
    (Testfunktion, Substitution, Schluss) sind eigene Brücken. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology Convolution

namespace SSZ.M1

/-- Normierbare glatte Kerne: rIn = 1/(n+2) < rOut = 1/(n+1). -/
def kern (n : ℕ) : ContDiffBump (0 : Space) where
  rIn := 1 / (n + 2)
  rOut := 1 / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    linarith

/-- Das Verhältnis äußerer zu innerer Radien bleibt beschränkt (rOut ≤ 2·rIn). -/
theorem kern_ratio (n : ℕ) : (kern n).rOut ≤ 2 * (kern n).rIn := by
  show (1:ℝ) / ((n:ℝ) + 1) ≤ 2 * ((1:ℝ) / ((n:ℝ) + 2))
  rw [← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  linarith

/-- Die Kerne ziehen sich auf den Punkt zusammen. -/
theorem kern_tendsto : Tendsto (fun n : ℕ => (kern n).rOut) atTop (𝓝 (0:ℝ)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-- Substitution s = x₀ − t: das Lebesgue-Maß ist translations- und reflexionsinvariant. -/
theorem integral_sub_left_eq (x₀ : Space) (F : Space → ℝ) : ∫ t, F (x₀ - t) = ∫ s, F s :=
  (volume.measurePreserving_sub_left x₀).integral_comp (measurableEmbedding_subLeft x₀) F

/-- Der gespiegelte Kern ist eine glatte Funktion. -/
theorem kern_test_smooth (n : ℕ) (x₀ : Space) :
    ContDiff ℝ ∞ (fun s => (kern n).normed volume (x₀ - s)) :=
  ((kern n).contDiff_normed (n := ⊤)).comp (contDiff_const.sub contDiff_id)

/-- Der gespiegelte Kern ist kompakt getragen: Träger ⊆ abgeschlossene Kugel um x₀ mit Radius rOut. -/
theorem kern_test_compact (n : ℕ) (x₀ : Space) :
    HasCompactSupport (fun s => (kern n).normed volume (x₀ - s)) := by
  refine HasCompactSupport.intro' (K := closedBall x₀ (kern n).rOut) (isCompact_closedBall _ _)
    isClosed_closedBall ?_
  intro s hs
  refine Function.notMem_support.mp (fun hmem => hs ?_)
  rw [(kern n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
  rw [Metric.mem_closedBall, dist_comm s x₀, dist_eq_norm_sub] at hs
  linarith

/-- FUNDAMENTALSATZ DER VARIATIONSRECHNUNG, eigener Beweisweg über die Faltung.
    Er ist vom Mathlib-Weg unabhängig (kein Gebrauch von `ae_eq_zero_of_integral_contDiff_smul_eq_zero`)
    und liefert dieselbe Aussage wie `SSZ.M1.ae_eq_zero_of_forall_integral_mul_eq_zero`. -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero_conv {u : Space → ℝ} (hu : LocallyIntegrable u volume)
    (h0 : ∀ test : Space → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      ∫ x, u x * test x = 0) : ∀ᵐ x ∂volume, u x = 0 := by
  filter_upwards [ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (g := u) (φ := kern) (l := atTop) (K := 2) kern_tendsto (Filter.Eventually.of_forall kern_ratio) hu]
    with x₀ hx₀
  have hz : ∀ n, ((kern n).normed volume ⋆[lsmul ℝ ℝ, volume] u) x₀ = 0 := by
    intro n
    rw [convolution_def]
    simp only [lsmul_apply]
    have e1 := integral_sub_left_eq x₀
      (fun z => lsmul ℝ ℝ ((kern n).normed volume z) (u (x₀ - z)))
    simp only [sub_sub_cancel, lsmul_apply] at e1
    have hmul : ∀ s, (kern n).normed volume (x₀ - s) * u s = u s * (kern n).normed volume (x₀ - s) :=
      fun s => mul_comm _ _
    calc ∫ t, (kern n).normed volume t * u (x₀ - t)
        = ∫ s, (kern n).normed volume (x₀ - s) * u s := e1.symm
      _ = ∫ x, u x * (kern n).normed volume (x₀ - x) :=
        integral_congr_ae (Filter.Eventually.of_forall hmul)
      _ = 0 := h0 _ (kern_test_smooth n x₀) (kern_test_compact n x₀)
  rw [funext hz] at hx₀
  exact (tendsto_const_nhds_iff.mp hx₀).symm

/-- Eindeutigkeit des schwachen Gradienten, ausschließlich über den Faltungsweg hergeleitet
    (Gegenstück zu `SSZ.M1.weakGradient_unique`; dieselbe Aussage, anderer Beweisweg). -/
theorem weakGradient_unique_conv {f : Space → ℝ} {g h : Fin 3 → Space → ℝ}
    (hg : ∀ i, LocallyIntegrable (g i) volume) (hh : ∀ i, LocallyIntegrable (h i) volume)
    (h1 : WeakGradient f g) (h2 : WeakGradient f h) : ∀ i, ∀ᵐ x ∂volume, g i x = h i x := by
  intro i
  have key : ∀ test : Space → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      ∫ x, (g i - h i) x * test x = 0 := by
    intro test ht hts
    have hi1 := integrable_mul_of_locallyIntegrable (hg i) ht.continuous hts
    have hi2 := integrable_mul_of_locallyIntegrable (hh i) ht.continuous hts
    have e1 := h1 i test ht hts
    have e2 := h2 i test ht hts
    have heq : ∀ x, (g i - h i) x * test x = g i x * test x - h i x * test x := by
      intro x
      simp only [Pi.sub_apply, sub_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall heq), integral_sub hi1 hi2, sub_eq_zero]
    linarith
  filter_upwards [ae_eq_zero_of_forall_integral_mul_eq_zero_conv ((hg i).sub (hh i)) key] with x hx
  simp only [Pi.sub_apply] at hx
  linarith

end SSZ.M1

#print axioms SSZ.M1.kern_ratio
#print axioms SSZ.M1.kern_tendsto
#print axioms SSZ.M1.integral_sub_left_eq
#print axioms SSZ.M1.kern_test_smooth
#print axioms SSZ.M1.kern_test_compact
#print axioms SSZ.M1.ae_eq_zero_of_forall_integral_mul_eq_zero_conv
#print axioms SSZ.M1.weakGradient_unique_conv
