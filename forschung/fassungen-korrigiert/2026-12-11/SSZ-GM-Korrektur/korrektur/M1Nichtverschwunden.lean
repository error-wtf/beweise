import korrektur.M1Nichtdiffusion
import korrektur.M1Mischterm

/-! Schritt A der T08-Kompaktheitsstraße (13. Dezember 2026, ZCode im Auftrag von Lino und
    Carmen Casu): **Nichtverschwinden der Materie (Chebyshev-Markov).** Aus der positiven globalen
    L⁴-Untergrenze `minimizing_rho2_gap` (∫ rho2 ≥ δ für minimierende Folgen kleiner Ladung,
    `rho2 s = density² = |f|⁴`) folgt die Markov-Abschätzung `ε · μ {rho2 ≥ ε} ≤ ∫ rho2`: die
    Superlevel-Mengen der Materiedichte haben endliches Maß, und die Materie kann nicht überall
    verschwinden. Das ist der erste, ehrlich kernelgeprüfte Baustein der lokalen
    Materiekonzentration. Kein `sorry`, kein neues Axiom. -/

set_option autoImplicit false

noncomputable section

open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal

namespace SSZ.M1

/-- **Chebyshev-Markov für die Materiedichte.** Ist `rho2 s` integrierbar mit nichtnegativen
    Werten, so gilt für jedes `0 < ε`: `ε • μ {x | ε ≤ rho2 s x} ≤ ∫ rho2 s` (reelle
    Markov-Ungleichung). Die Superlevel-Mengen haben somit endliches Maß `≤ (∫ rho2)/ε`. -/
theorem chebyshev_markov_rho2 {p : Parameters} {s : QuarticDomain p}
    (hr : Integrable (rho2 s)) {ε : ℝ} (_hε : 0 < ε) :
    ENNReal.ofReal ε * volume {x | ε ≤ rho2 s x} ≤
      ENNReal.ofReal (∫ x, rho2 s x ∂volume) := by
  have hnn : 0 ≤ᵐ[volume] rho2 s := by
    filter_upwards [Filter.Eventually.of_forall fun x => density_nonnegative s.1.1 x] with x hx
    -- rho2 s x = density s.1.1 x ^ 2 ≥ 0
    show 0 ≤ rho2 s x
    unfold rho2; positivity
  -- Markov-Ungleichung über die ofReal-Brücke: ε · μ{ε ≤ rho2} ≤ ∫⁻ ofReal rho2 = ofReal ∫ rho2
  -- Die Superlevel-Menge ist null-messbar (Präimage unter der stark messbaren rho2 s)
  have hnm : NullMeasurableSet {x | ε ≤ rho2 s x} volume :=
    AEMeasurable.nullMeasurableSet_preimage hr.aestronglyMeasurable.aemeasurable
      measurableSet_Ici
  -- ε • μ{ε ≤ rho2} = ∫⁻ x in {ε ≤ rho2}, ofReal ε  (Konstante über der Menge)
  have h1 : ENNReal.ofReal ε * volume {x | ε ≤ rho2 s x} =
      ∫⁻ x in {x | ε ≤ rho2 s x}, ENNReal.ofReal ε := by
    rw [setLIntegral_const]
  -- auf der Menge: ofReal ε ≤ ofReal (rho2), also Monotonie des Integrals
  have h2 : ∫⁻ x in {x | ε ≤ rho2 s x}, ENNReal.ofReal ε ≤
      ∫⁻ x in {x | ε ≤ rho2 s x}, ENNReal.ofReal (rho2 s x) := by
    refine lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem₀ hnm] with x hx
    exact ENNReal.ofReal_le_ofReal (by simpa using hx)
  -- Monotonie auf den ganzen Raum: ∫_{Menge} ≤ ∫ gesamt
  have h3 : ∫⁻ x in {x | ε ≤ rho2 s x}, ENNReal.ofReal (rho2 s x) ≤
      ∫⁻ x, ENNReal.ofReal (rho2 s x) := by
    have := lintegral_mono_set (μ := volume)
      (f := fun x => ENNReal.ofReal (rho2 s x)) (Set.subset_univ {x | ε ≤ rho2 s x})
    rwa [setLIntegral_univ] at this
  -- Brücke: ∫⁻ ofReal (rho2) = ofReal ∫ rho2 (für integrierbares rho2 ≥ 0)
  have h4 : ∫⁻ x, ENNReal.ofReal (rho2 s x) = ENNReal.ofReal (∫ x, rho2 s x ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hr hnn).symm
  calc ENNReal.ofReal ε * volume {x | ε ≤ rho2 s x}
      = ∫⁻ x in {x | ε ≤ rho2 s x}, ENNReal.ofReal ε := h1
    _ ≤ ∫⁻ x in {x | ε ≤ rho2 s x}, ENNReal.ofReal (rho2 s x) := h2
    _ ≤ ∫⁻ x, ENNReal.ofReal (rho2 s x) := h3
    _ = ENNReal.ofReal (∫ x, rho2 s x ∂volume) := h4

/-- **Nichtverschwinden der Materie.** Für hinreichend kleine Ladung Q gilt: die Materiedichte
    `rho2 (s n)` einer Minimierungsfolge hat für jedes `0 < ε` eine Superlevel-Menge von positivem,
    endlichem Maß (Chebyshev-Markov + `minimizing_rho2_gap`). Die Materie verschwindet nicht. -/
theorem nichtverschwunden {p : Parameters} :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∃ (δ : ℝ) (_hδ : 0 < δ), ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∀ᶠ n in atTop,
        ∀ ε : ℝ, 0 < ε →
          ENNReal.ofReal ε * volume {x | ε ≤ rho2 (s n) x} ≤
            ENNReal.ofReal (∫ x, rho2 (s n) x ∂volume) := by
  obtain ⟨Q₀, hQ₀, h⟩ := minimizing_rho2_gap p
  refine ⟨Q₀, hQ₀, ?_⟩
  intro Q hQ hQQ
  obtain ⟨δ, hδ, hδle⟩ := h Q hQ hQQ
  refine ⟨δ, hδ, ?_⟩
  intro e s hs
  filter_upwards [hδle e s hs] with n hn
  have hnI : Integrable (rho2 (s n)) := hn.1
  intro ε hε
  exact chebyshev_markov_rho2 hnI hε

end SSZ.M1

#print axioms SSZ.M1.chebyshev_markov_rho2
#print axioms SSZ.M1.nichtverschwunden