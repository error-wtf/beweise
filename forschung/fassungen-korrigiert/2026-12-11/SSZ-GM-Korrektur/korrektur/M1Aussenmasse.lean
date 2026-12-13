import korrektur.M1Ringdichotomie

/-!
# Entlang energiearmer Ringe verschwindet die äußere Gesamtmasse

Die Radien und Zentren sind frei wählbar, solange die Zentren die
lokale Materiemasse festhalten, die Radien divergieren und die Ringe
energiearm werden. Es genügt, das Verschwinden auf einer Teilfolge
zu erhalten. Im Widerspruchsargument ist die untere Schranke für die
äußere Masse auf der ganzen gewählten Folge positiv.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

theorem outer_shell_subsequence (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∀ a : ℕ → Space, ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
      ∀ c : ℝ, 0 < c →
      (∀ᶠ n in atTop, c ≤ ∫ x in EuBall (a n) 2, density (s n).1.1 x) →
      Tendsto (fun n => ∫ x in annulus (a n) (R n), shellData (s n) x) atTop (𝓝 0) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        Tendsto (fun n => ∫ x in (EuBall (a (φ n)) (R (φ n)))ᶜ, shellData (s (φ n)) x)
          atTop (𝓝 0) := by
  obtain ⟨q,hq,H⟩ := minimizing_uniform_shell p
  obtain ⟨q₁,hq₁,F⟩ := no_mask_split p
  obtain ⟨q₂,hq₂,G⟩ := shell_mass_removal p
  refine ⟨min q (min q₁ q₂),lt_min hq (lt_min hq₁ hq₂),?_⟩
  intro Q hQ hQq e s hs a R hp ht c hc hm hd
  obtain ⟨hQq,hQs⟩ := lt_min_iff.mp hQq
  obtain ⟨hQ₁,hQ₂⟩ := lt_min_iff.mp hQs
  have hh := H Q hQ hQq e s hs
  obtain ⟨α,β,hα,hβ,φ,hφ,h₁,h₂⟩ := radial_mask_subsequence s a R hp ht hc hm
    (K := shellBudget p (p.m*Q)) (hh.mono fun _ h => ⟨h.1,h.2.2⟩)
  have hφt := hφ.tendsto_atTop
  have hm' : MinimizingSequence (quarticFunctional p Q) e (s ∘ φ) := ⟨hs.1, hs.2.comp hφt⟩
  have hd' := hd.comp hφt
  obtain ⟨C,hC,hW⟩ := radialWindow_bound
  let m n := radialMask (a (φ n)) (R (φ n)) (hp (φ n))
  let k n := complementMask (m n)
  let S n := annulus (a (φ n)) (R (φ n))
  let D n := (EuBall (a (φ n)) (R (φ n)))ᶜ
  let r n := C/R (φ n)
  let B := 32*Real.pi*C^3/3
  have hB : 0 < B := by unfold B; positivity
  have hr : ∀ᶠ n in atTop, MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧
      0 ≤ r n ∧ r n ≤ 1 ∧ volume.real (S n)*(r n)^3 ≤ B := by
    filter_upwards [(ht.comp hφt).eventually (eventually_ge_atTop C)] with n hn
    have hu := hp (φ n)
    exact ⟨annulus_measurable _ _,annulus_finite _ hu,div_nonneg hC.le hu.le,
      (div_le_one hu).mpr hn,annulus_volume_cost _ hu hC⟩
  rcases hβ.eq_or_lt with hz | hb
  · rw [← hz] at h₂
    have hj := outer_jsite_vanishes (s ∘ φ) (a ∘ φ) (R ∘ φ) (fun n => hp (φ n))
      ((hφt.eventually hh).mono fun _ h => ⟨h.1,h.2.2.1⟩) hd' h₂
    refine ⟨φ,hφ,G Q hQ hQ₂ e _ hm' m k D S r B hB hj hd' ?_⟩
    filter_upwards [hr] with n hn
    exact ⟨(measurableSet_EuBall _ _).compl,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,
      radial_erase hW _ (hp (φ n))⟩
  · exfalso
    refine F Q hQ hQ₁ e _ hm' m k α β hα hb h₁ h₂ S r B hB hd' ?_
    filter_upwards [hr] with n hn
    exact ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,radialMask_pair hW _ (hp (φ n))⟩

end SSZ.M1
#print axioms SSZ.M1.outer_shell_subsequence
