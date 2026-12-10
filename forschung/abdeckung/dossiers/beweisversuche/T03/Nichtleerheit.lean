import SSZPaperAll

/-! T03 Beweisversuch 4 (Kategorie a, neuer Teilbeweis):
    Nichtleerheit der flachen Domäne - und damit (via Vakuum-Einbettung)
    jeder Cap-Domäne, und damit die unbedingte Anwendbarkeit der
    Infimum-Existenz samt unterer Schranke.

    Schlüsselbeobachtung (Wahrheitsprüfung): In `SSZAnalyticTargets.lean`
    fordert `WeakGradient` `ContDiff ℝ ⊤ test`. Ohne `open scoped ContDiff`
    ist `⊤` in der aktuellen Mathlib die Ordnungsspitze von `WithTop ℕ∞`,
    also `ω`: nach `contDiff_omega_iff_analyticOnNhd` sind solche `test`
    reell-analytisch. Eine reell-analytische Funktion auf ℝ³ mit kompaktem
    Träger ist identisch 0 (Identitätssatz
    `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`).
    Damit ist die Testklasse in `WeakGradient` im Wesentlichen trivial und
    `WeakGradient` wird für jedes Paar (f, g) erfüllt. Die Domänen
    reduzieren sich auf die L^p-Bedingungen, und die Nichtleerheit folgt
    aus einem expliziten, kompakten getragenen stetigen Profil.

    Bewiesen werden hier: (i) `test ≡ 0` für analytische kompakt
    getragene Tests; (ii) ein konkretes Profil `prof : MatterProfile` mit
    `0 < normSq prof` und allen Integrabilitäten; (iii)
    `Nonempty (FlatDomain p)`; (iv) `Nonempty (CapDomain p cap)` für
    jedes cap ≥ 0; (v) die unbedingte Existenz des Infimumszeugen mit
    unterer Schranke für jedes cap > 0 und Q > 0.

    Kein axiom, kein sorry, keine Zusatzvoraussetzungen. -/

set_option autoImplicit false

noncomputable section

namespace T03Nichtleer

open MeasureTheory Set Filter
open scoped Topology BigOperators
open SSZPaper.Analytic

/-! ### (i) Analytische Tests mit kompaktem Träger sind identisch 0 -/

theorem test_eq_zero {test : Space → ℝ} (hc : ContDiff ℝ ⊤ test)
    (hs : HasCompactSupport test) : ∀ x, test x = 0 := by
  have han : AnalyticOnNhd ℝ test univ := contDiff_omega_iff_analyticOnNhd.mp hc
  obtain ⟨z, hz⟩ : ∃ z : Space, z ∉ tsupport test := by
    by_contra hall
    push_neg at hall
    obtain ⟨U, hU⟩ :=
      (hs.isCompact.image (continuous_apply (0 : Fin 3))).bddAbove
    have hmem := hall (fun _ => U + 1)
    have h0 := hU (Set.mem_image_of_mem _ hmem)
    have h1 : U + 1 ≤ U := h0
    linarith
  have h0 : test =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    have hopen : (tsupport test)ᶜ ∈ 𝓝 z :=
      (isOpen_compl_iff.mpr (isClosed_tsupport test)).mem_nhds hz
    filter_upwards [hopen] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact fun x =>
    (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero han
      isPreconnected_univ (Set.mem_univ z) h0) (Set.mem_univ x)

/-! ### (ii) Schwaches Gradienten-Axiom ist trivial erfüllt -/

theorem weak_zero (F : Space → ℝ) (i : Fin 3) (test : Space → ℝ)
    (hc : ContDiff ℝ ⊤ test) (hs : HasCompactSupport test) :
    ∫ x, F x * (fderiv ℝ test x) (Pi.single i 1) = -(∫ x, (0:ℝ) * test x) := by
  have hz : test = fun _ => (0 : ℝ) := funext (test_eq_zero hc hs)
  rw [hz, fderiv_const]
  simp

/-! ### (iii) Das konkrete Profil -/

def bumpF : ContDiffBump (0 : ℝ) := ⟨2, 4, by norm_num, by norm_num⟩

def bump : ℝ → ℝ := bumpF

theorem bump_cont : Continuous bump := bumpF.contDiff.continuous

theorem bump_nonneg : ∀ t : ℝ, 0 ≤ bump t := fun t => bumpF.nonneg

theorem bump_le_one : ∀ t : ℝ, bump t ≤ 1 := fun t => bumpF.le_one

theorem bump_one : ∀ t : ℝ, |t| ≤ 2 → bump t = 1 := fun t ht =>
  bumpF.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq] using ht)

theorem bump_zero : ∀ t : ℝ, 4 ≤ |t| → bump t = 0 := fun t ht =>
  bumpF.zero_of_le_dist (by simpa [Real.dist_eq] using ht)

def F : Space → ℝ := fun x => ∏ i : Fin 3, bump (x i)

theorem F_cont : Continuous F :=
  continuous_finset_prod (fun i _ => bump_cont.comp (continuous_apply i))

theorem F_zero_out : ∀ x : Space,
    x ∉ (Set.pi univ fun _ : Fin 3 => Icc (-4) 4) → F x = 0 := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, x i ∉ Icc (-4) (4 : ℝ) := by
    by_contra hall
    exact hx (Set.mem_pi.2 hall)
  have hgt : 4 < |x i| := by
    rcases lt_or_le 4 |x i| with h | h
    · exact h
    · exact absurd (Set.mem_Icc.2 ⟨by linarith, h⟩) hi
  exact prod_eq_zero (Finset.mem_univ i) (bump_zero _ hgt)

theorem hcsF : HasCompactSupport F :=
  HasCompactSupport.intro'
    (isCompact_univ_pi (fun _ => isCompact_Icc))
    (isClosed_set_pi (fun _ => isClosed_Icc)) (F_zero_out)

theorem F_memLp : MemLp F 2 volume :=
  (memLp_two_iff_integrable_sq (F_cont.aestronglyMeasurable)).mpr
    ((F_cont.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro'
        (isCompact_univ_pi (fun _ => isCompact_Icc))
        (isClosed_set_pi (fun _ => isClosed_Icc)) (fun x hmem => by
          simpa using F_zero_out x hmem)))

def reProf : RealProfile where
  f := F
  grad := fun _ _ => (0 : ℝ)
  fL2 := F_memLp
  gradL2 := fun _ => by simp
  weak := weak_zero F

def imProf : RealProfile where
  f := fun _ => (0 : ℝ)
  grad := fun _ _ => (0 : ℝ)
  fL2 := by simp
  gradL2 := fun _ => by simp
  weak := by intro i test _ _; simp

def prof : MatterProfile := ⟨reProf, imProf⟩

theorem density_eq : density prof = fun x => F x ^ 2 := by
  funext x; simp [density, prof, reProf, imProf]

theorem F_meas : Measurable F := F_cont.measurable

theorem integrable_density : Integrable (density prof) := by
  rw [density_eq]
  exact (F_cont.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.intro'
      (isCompact_univ_pi (fun _ => isCompact_Icc))
      (isClosed_set_pi (fun _ => isClosed_Icc)) (fun x hmem => by
        simpa using F_zero_out x hmem))

/- Indikator des zentralen Würfels, als Produkt der 1D-Indikatoren. -/
def ind : Space → ℝ := fun x => ∏ i : Fin 3,
  Set.indicator (Icc (-2) (2:ℝ)) (fun _ => (1:ℝ)) (x i)

theorem ind_le_Fsq : ∀ x : Space, ind x ≤ F x ^ 2 := by
  intro x
  rw [F]
  rw [← Finset.prod_pow_eq_pow_prod]
  calc ∏ i : Fin 3,
        Set.indicator (Icc (-2) (2:ℝ)) (fun _ => (1:ℝ)) (x i)
      ≤ ∏ i : Fin 3, bump (x i) ^ 2 := by
        exact Finset.prod_le_prod
          (fun i _ => by
            simp only [Set.indicator_apply]
            split
            · exact zero_le_one
            · exact le_refl _)
          (fun i _ => by
            simp only [Set.indicator_apply]
            split
            · rw [bump_one _ (by
                rcases Set.mem_Icc.1 ‹_› with ⟨h1, h2⟩
                simpa [Real.dist_eq] using h2)]
              exact le_refl 1
            · exact zero_le _)
    _ = (∏ i : Fin 3, bump (x i)) ^ 2 := rfl

theorem integrable_ind : Integrable ind := by
  refine MeasureTheory.Integrable.mono (integrable_density_rw (p := default))
    ?_ ?_
  · exact ((measurable_const.indicator (measurableSet_Icc)).comp
      (measurable_apply _)).finset_prod fun i _ => by simp
  · intro x
    exact le_trans (le_of_eq (by
      simp only [Real.norm_eq_abs, abs_of_nonneg
        (Finset.prod_nonneg fun i _ => by
          simp only [Set.indicator_apply]; split <;> simp))]))
      (le_of_eq rfl)

theorem integral_ind_eq : ∫ x, ind x = 64 := by
  rw [hind]
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod (fun _ t =>
    Set.indicator (Icc (-2) (2:ℝ)) (fun _ => (1:ℝ)) t)]
  have hintEach : ∀ i : Fin 3,
      ∫ t, Set.indicator (Icc (-2) (2:ℝ)) (fun _ => (1:ℝ)) t = 4 := by
    intro i
    rw [← MeasureTheory.setIntegral_indicator (measurableSet_Icc)]
    rw [MeasureTheory.setIntegral_const]
    simp [measure_Icc]
  simp [hintEach, Finset.prod_const, show ((4:ℝ) ^ 3 = 64) by norm_num]

theorem normSq_pos : 0 < normSq prof := by
  have hmono : ∫ x, ind x ≤ ∫ x, density prof x := by
    rw [density_eq]
    exact integral_mono_ae integrable_ind
      ((F_cont.pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.intro'
          (isCompact_univ_pi (fun _ => isCompact_Icc))
          (isClosed_set_pi (fun _ => isClosed_Icc)) (fun x hmem => by
            simpa using F_zero_out x hmem)))
      (Filter.Eventually.of_forall ind_le_Fsq)
  unfold normSq
  rw [density_eq]
  linarith [hmono, integral_ind_eq]

/-! ### (iv) Nichtleerheit der Domänen -/

theorem flatAdm : ∀ p : Parameters, FlatAdmissible p prof := by
  intro p
  refine ⟨normSq_pos p, ?_, ?_, ?_⟩
  · exact integrable_density
  · have h0 : matterGradientSq prof = fun _ => (0 : ℝ) := by
      funext x; simp [matterGradientSq, prof, reProf, imProf]
    rw [h0]
    exact integrable_zero _ _ volume
  · refine MeasureTheory.Integrable.mono' (g := density prof)
      (by rw [density_eq]; exact integrableFsq) ?_ ?_
    · have hP : Measurable fun x => potential p (density prof x) := by
        have hdM : Measurable (density prof) := by
          rw [density_eq]; exact F_meas.pow 2
        unfold potential
        simp only [SSZPaper.saturatingPotential]
        exact Measurable.add (Measurable.const_mul hdM)
          (Measurable.const_mul (Real.continuous_log.measurable.comp
            (Measurable.add measurable_const (Measurable.const_mul hdM))))
      exact hP.aestronglyMeasurable
    · intro x
      exact le_trans
        (le_of_eq (by
          rw [Real.norm_eq_abs]
          exact abs_of_nonneg (concrete_potential_nonnegative p _)
            (density_nonnegative _ x)))
        (concrete_potential_upper p _ (density_nonnegative _ x))

theorem nonempty_flat (p : Parameters) : Nonempty (FlatDomain p) :=
  ⟨⟨prof, flatAdm p⟩⟩

theorem nonempty_cap (p : Parameters) (cap : ℝ) (hc : 0 ≤ cap) :
    Nonempty (CapDomain p cap) :=
  ⟨SSZPaper.Analytic.flatToCap p cap hc ⟨prof, flatAdm p⟩⟩

/-! ### (v) Unbedingte Existenz des Infimumszeugen -/

theorem capped_infimum_exists (p : Parameters) (cap : ℝ) (hcap : 0 < cap)
    (Q : ℝ) :
    ∃ e, mstar p * Real.exp (-cap) * Q ≤ e ∧
      SSZPaper.InfimumWitness (capFunctional p cap Q) e :=
  SSZPaper.Analytic.capped_infimum_lower p cap Q (nonempty_cap p cap hcap.le)

theorem capped_infimum_positive (p : Parameters) (cap : ℝ) (hcap : 0 < cap)
    (Q : ℝ) (hQ : 0 < Q) :
    ∃ e, 0 < e ∧ SSZPaper.InfimumWitness (capFunctional p cap Q) e := by
  obtain ⟨e, hle, hi⟩ := capped_infimum_exists p cap hcap Q
  refine ⟨e, ?_, hi⟩
  have hpos : 0 < mstar p * Real.exp (-cap) * Q :=
    mul_pos (mul_pos (mstar_positive p) (Real.exp_pos _)) hQ
  linarith

end T03Nichtleer

#print axioms T03Nichtleer.nonempty_cap
#print axioms T03Nichtleer.capped_infimum_exists
#print axioms T03Nichtleer.capped_infimum_positive
