import SSZPaperAll

set_option autoImplicit false

noncomputable section

open MeasureTheory
open Filter

/-! T07, Beweisversuch g (GESCHEITERT, als solcher dokumentiert):
    Versuch, `Nonempty (QuarticDomain p)` - die gemeinsame Wurzel von T06,
    T07 und T08 - durch ein konkretes Profil zu erzeugen.

    Die Taktik: Mathlibs `ContDiffBump` (glatter Fall im Koordinatenraum)
    liefert `f`; als `grad` wird der wahre schwache Gradient (fderiv)
    genommen. Kompilierbar sind in dieser Datei:
      - `bumpF_memLp` (MemLp aus Stetigkeit + kompaktem Traeger),
      - `bumpGrad_hasCompactSupport` (das fderiv verschwindet ausserhalb
        der abgeschlossenen Kugel, weil der Fall dort lokal konstant 0 ist).
    GESCHEITERT ist der Versuch am Feld `weak`: die schwache
    Gradientenidentitaet
        ∫ f * (∂ᵢ test) = - ∫ gᵢ * test
    fuer alle Tests verlangt den mehrdimensionalen Integrationssatz
    (Mathlib: `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`,
    boxbasiert) uebertragen auf Tests mit beliebigem kompaktem Traeger.
    Diese Uebertragung ist hier NICHT ausgefuehrt; die Datei bricht an
    genau dieser Stelle mit unerledigten Zielen ab (kein `sorry`, kein
    `axiom`). Das Fehlerbild im Kompilierprotokoll nennt die offene
    Zielformel. -/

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
  have hnbhd : ∀ᶠ y in 𝓝 x, bumpF y = 0 := by
    have hopen : IsOpen {y : Space | bumpRaum.rOut < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm'
    have hxin : x ∈ {y : Space | bumpRaum.rOut < ‖y‖} := hout
    exact Filter.eventually_of_mem (hopen.mem_nhds hxin) (fun y hy => by
      have hyd : bumpRaum.rOut ≤ dist y (0 : Space) := by
        rw [dist_zero_right]
        exact le_of_lt hy
      exact bumpRaum.zero_of_le_dist hyd)
  have hfd : HasFDerivAt bumpF 0 x := by
    have h0 : bumpF =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := hnbhd
    exact h0.hasFDerivAt_iff.mpr (hasFDerivAt_const 0 x)
  show (fderiv ℝ bumpF x) (Pi.single i (1 : ℝ)) = 0
  rw [hfd.fderiv]
  rfl

/-- Der Profilversuch: alle Felder bis auf `weak` sind ausgefuellt.
    Die Datei compiliert bis zur offenen schwachen
    Gradientenidentitaet und ist damit ein dokumentierter
    MISSErfolg, kein Teilergebnis. -/
theorem bumpProfil_versuch :
    ∃ pr : RealProfile,
      pr.f = bumpF ∧ pr.grad = bumpGrad := by
  have hGL : ∀ i, MemLp (bumpGrad i) 2 volume := by
    intro i
    have hcf : Continuous (fderiv ℝ bumpF) :=
      ContDiff.continuous_fderiv
        (h := show ContDiff ℝ (⊤ : ℕ∞) (fun x => bumpRaum x) from
          bumpRaum.contDiff) (hn := by simp)
    have hcg : Continuous (bumpGrad i) :=
      hcf.clm_apply continuous_const
    exact hcg.memLp_of_hasCompactSupport (bumpGrad_hasCompactSupport i)
  refine ⟨⟨bumpF, bumpGrad, bumpF_memLp, hGL, ?_⟩, rfl, rfl⟩
  intro i test htest hcptest
  -- Hier endet der Versuch. Offen bleibt fuer alle Tests:
  --   ∫ x, bumpF x * (fderiv ℝ test x) (Pi.single i 1)
  --     = -∫ x, bumpGrad i x * test x
  -- Die Uebertragung des Bochner-Divergenzsatzes auf beliebig
  -- getragene Tests ist nicht ausgefuehrt.

end SSZPaper.Analytic
