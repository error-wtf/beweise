import SSZPaperAll

/-! T03 Beweisversuch 5 (Kategorie a, neuer Teilbeweis):
    Die Vacuitaet der Testklasse in `WeakGradient`.

    Schluesselbeobachtung (Wahrheitspruefung): In `SSZAnalyticTargets.lean`
    fordert `WeakGradient` `ContDiff ℝ ⊤ test`. Ohne `open scoped ContDiff`
    ist `⊤ : WithTop ℕ∞` die Ordnungsspitze `omega`; nach
    `contDiff_omega_iff_analyticOnNhd` sind solche `test` reell-analytisch
    auf ganz R³. Eine reell-analytische Funktion mit kompaktem Träger ist
    identisch 0 (Identitätssatz). Damit ist jede kompakt getragene Test-
    funktion in `WeakGradient` identisch 0, und `WeakGradient f g` gilt fuer
    JEDES Paar (f, g): beide Seiten des Testintegrals sind 0.

    Bewiesen: (i) `test_eq_zero`; (ii) `weak_zero` in entfalteter Form:
    das Gradientenfeld 0 ist schwache Ableitung eines BELIEBIGEN Feldes. -/

set_option autoImplicit false

noncomputable section

namespace T03Tests

open MeasureTheory Set Filter
open scoped Topology BigOperators
open SSZPaper.Analytic

/-- Jede reell-analytische Funktion auf R³ mit kompaktem Träger ist
    identisch 0 (Identitätssatz). -/
theorem test_eq_zero {test : Space → ℝ} (hc : ContDiff ℝ ⊤ test)
    (hs : HasCompactSupport test) : ∀ x, test x = 0 := by
  have han : AnalyticOnNhd ℝ test univ := contDiff_omega_iff_analyticOnNhd.mp hc
  -- Der abgeschlossene Träger ist kompakt, seine Koordinate 0 also beschränkt.
  obtain ⟨M, hM⟩ := (hs.isCompact.image (continuous_apply (0 : Fin 3))).bddAbove
  set z : Space := fun _ => M + 1 with hzdef
  have hz2 : z ∉ tsupport test := by
    intro hmem
    have h0 : (M:ℝ) + 1 ≤ M := hM (Set.mem_image_of_mem _ hmem)
    linarith
  have h0 : test =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
    have hopen : (tsupport test)ᶜ ∈ 𝓝 z :=
      (isOpen_compl_iff.mpr (isClosed_tsupport test)).mem_nhds hz2
    filter_upwards [hopen] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact fun x =>
    (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero han
      isPreconnected_univ (Set.mem_univ z) h0)
      (Set.mem_univ x)

/-- Entfaltete Form: das Nullfeld ist schwache Ableitung eines beliebigen
    Feldes, denn jede Testfunktion ist identisch 0. -/
theorem weak_zero (F : Space → ℝ) : WeakGradient F (fun _ _ => (0 : ℝ)) := by
  intro i test hc hs
  have hz : ∀ x, test x = (0 : ℝ) := test_eq_zero hc hs
  have hfd : fderiv ℝ test = (0 : Space → Space →L[ℝ] ℝ) := by
    rw [← fderiv_const (0:ℝ)]
    exact congrArg (fderiv ℝ) (funext hz)
  rw [hfd, funext hz]
  simp

end T03Tests

#print axioms T03Tests.test_eq_zero
#print axioms T03Tests.weak_zero
