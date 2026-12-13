import SSZPaperAll

set_option autoImplicit false

noncomputable section

open MeasureTheory
open Filter

/-! T07, Beweisversuch h (neuer Teilbeweis, Hilfsresultate zur
    Profilkonstruktion):
    Fuer einen glatten Fall (Mathlib `ContDiffBump`) im Koordinatenraum
    `Space = Fin 3 -> ℝ` werden die beiden traegertheoretischen Felder des
    Profils kerngeprueft geliefert:
      1. `bumpF_memLp` - die Funktion liegt in L^2 (Stetigkeit +
         kompakter Traeger),
      2. `bumpGrad_hasCompactSupport` - der wahre schwache Gradient
         (fderiv) hat kompakten Traeger: ausserhalb der abgeschlossenen
         Kugel ist der Fall lokal konstant 0, also verschwindet das fderiv
         (konstruiert ueber lokale Konstanz und
         `HasFDerivAt.congr_of_eventuallyEq`),
      3. `bumpGrad_memLp` - der Gradient liegt in L^2.
    Diese Resultate sind die kompilierbaren Vorarbeiten zu
    `Nonempty (QuarticDomain p)` (einer Wurzel von T07, siehe Versuch c);
    das verbleibende Feld (`weak`, die schwache Gradientenidentitaet) ist
    der Gegenstand des gescheiterten Versuchs g. Die fruehere Fassung
    dieser Datei scheiterte an zwei Schreibfehlern (scoped-Notation `𝓝`
    statt `nhds`, `continuous_norm'` statt `continuous_norm`) und an einem
    unannotierten Nullderivat, das die Typklassensuche blockierte; alle
    drei Stellen sind behoben, kein Satz wurde geschwaecht. -/

namespace SSZPaper.Analytic

private def bumpRaum : ContDiffBump (0 : Space) :=
  ⟨0.5, 1, by norm_num, by norm_num⟩

private def bumpF : Space → ℝ := fun x => bumpRaum x

private def bumpGrad : Fin 3 → Space → ℝ :=
  fun i x => (fderiv ℝ bumpF x) (Pi.single i (1 : ℝ))

theorem bumpF_memLp : MemLp bumpF 2 volume := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x => bumpRaum x) := bumpRaum.contDiff
  have h2 : HasCompactSupport bumpF := bumpRaum.hasCompactSupport
  exact h1.continuous.memLp_of_hasCompactSupport h2

theorem bumpGrad_hasCompactSupport (i : Fin 3) :
    HasCompactSupport (bumpGrad i) := by
  rw [← exists_compact_iff_hasCompactSupport]
  refine ⟨Metric.closedBall (0 : Space) bumpRaum.rOut,
    isCompact_closedBall (0 : Space) bumpRaum.rOut, ?_⟩
  intro x hx
  have hnb : ¬ (dist x (0 : Space) ≤ bumpRaum.rOut) := fun h =>
    hx (Metric.mem_closedBall.mpr h)
  have hout : bumpRaum.rOut < ‖x‖ := by
    simpa [dist_zero_right] using not_le.mp hnb
  have hnbhd : ∀ᶠ y in nhds x, bumpF y = 0 := by
    have hopen : IsOpen {y : Space | bumpRaum.rOut < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    have hxin : x ∈ {y : Space | bumpRaum.rOut < ‖y‖} := hout
    exact Filter.eventually_of_mem (hopen.mem_nhds hxin) (fun y hy => by
      have hyd : bumpRaum.rOut ≤ dist y (0 : Space) := by
        rw [dist_zero_right]
        exact le_of_lt hy
      exact bumpRaum.zero_of_le_dist hyd)
  have hfd : HasFDerivAt bumpF (0 : Space →L[ℝ] ℝ) x :=
    HasFDerivAt.congr_of_eventuallyEq (hasFDerivAt_const 0 x) hnbhd
  show (fderiv ℝ bumpF x) (Pi.single i (1 : ℝ)) = 0
  rw [hfd.fderiv]
  rfl

theorem bumpGrad_memLp (i : Fin 3) : MemLp (bumpGrad i) 2 volume := by
  have hcf : Continuous (fderiv ℝ bumpF) :=
    ContDiff.continuous_fderiv
      (h := show ContDiff ℝ (⊤ : ℕ∞) (fun x => bumpRaum x) from
        bumpRaum.contDiff) (hn := by simp)
  have hcg : Continuous (bumpGrad i) := hcf.clm_apply continuous_const
  exact hcg.memLp_of_hasCompactSupport (bumpGrad_hasCompactSupport i)

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.bumpF_memLp
#print axioms SSZPaper.Analytic.bumpGrad_hasCompactSupport
#print axioms SSZPaper.Analytic.bumpGrad_memLp
