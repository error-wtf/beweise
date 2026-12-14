import korrektur.M1Kette

/-! P1 (D-AUF-08), Modul korrektur.M1LapseKette: allgemeine glatte Kettenregel für Segmentprofile,
    Approximationsfamilie σ_ε für die nichtglatte Lapse-Funktion und die Kettenregeln für
    v = (1 − e^{y/2})₊ und z_M = min(M, (e^{y/2} − 1)₊). Stand: Ebene B, Teilschritte.
    Herleitung: HERLEITUNGEN/M1_P1_Kettenregel.md (in Arbeit).

    Für y ∈ L⁶ mit schwachem Gradient g und eine stetig differenzierbare Funktion ψ mit beschränkter, stetiger,
    Lipschitz-stetiger Ableitung hat ψ ∘ y den schwachen Gradient ψ′(y)·g. Beweis wie majorantChainRule
    (korrektur.M1Kette): Glättung, klassische partielle Integration (Mathlib:
    `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`), Grenzübergang n → ∞ über die Young-Ungleichung.
    Kein sorry, kein Axiom, keine Zusatzvoraussetzung. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology NNReal ENNReal

namespace SSZ.M1

/-! ### 1. Klassische Kettenregel in einer Richtung -/

/-- Klassische Kettenregel in einer Richtung: ∂ᵢ(ψ ∘ u)(x) = d(u x)·∂ᵢu(x). -/
theorem partialD_comp_of_hasDerivAt {ψ d : ℝ → ℝ} {u : Space → ℝ} {x : Space} (i : Fin 3)
    (hder : ∀ t, HasDerivAt ψ (d t) t) (hu : DifferentiableAt ℝ u x) :
    partialD (fun z => ψ (u z)) i x = d (u x) * partialD u i x := by
  have h3 : HasFDerivAt (fun z : Space => ψ (u z))
      ((ContinuousLinearMap.toSpanSingleton ℝ (d (u x))).comp (fderiv ℝ u x)) x :=
    (hder (u x)).hasFDerivAt.comp x hu.hasFDerivAt
  unfold partialD
  rw [h3.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]

/-! ### 2. Integrierbarkeit: Lipschitz-Funktionen einer L⁶-Funktion und ihrer Glättung -/

/-- Lipschitz-stetige Funktionen wachsen höchstens linear. -/
theorem abs_lipschitz_le {ψ : ℝ → ℝ} {L : ℝ} (hψ : ∀ s t, |ψ s - ψ t| ≤ L*|s - t|) (t : ℝ) :
    |ψ t| ≤ |ψ 0| + L*|t| := by
  have h := hψ t 0
  rw [sub_zero] at h
  calc |ψ t| = |(ψ t - ψ 0) + ψ 0| := by ring
    _ ≤ |ψ t - ψ 0| + |ψ 0| := by
      rw [← Real.norm_eq_abs, ← Real.norm_eq_abs, ← Real.norm_eq_abs]; exact norm_add_le _ _
    _ ≤ L*|t| + |ψ 0| := by
      have := add_le_add_right h (|ψ 0|)
      simpa [add_comm] using this
    _ = |ψ 0| + L*|t| := by ring

/-- Lipschitz-stetige Funktion einer L⁶-Funktion mal stetige kompakt getragene Funktion ist integrierbar. -/
theorem integrable_lipschitz_comp_mul_compact {ψ : ℝ → ℝ} {L : ℝ}
    (hψ : ∀ s t, |ψ s - ψ t| ≤ L*|s - t|) (hψc : Continuous ψ) {u : Space → ℝ}
    (hu : MemLp u 6 volume) {test : Space → ℝ} (htc : Continuous test) (hts : HasCompactSupport test) :
    Integrable (fun x => ψ (u x) * test x) := by
  have hle : ∀ x, |ψ (u x) * test x| ≤ |ψ 0| * |test x| + L * |test x| * |u x| := by
    intro x
    rw [abs_mul]
    calc |ψ (u x)| * |test x| ≤ (|ψ 0| + L*|u x|) * |test x| :=
        mul_le_mul_of_nonneg_right (abs_lipschitz_le hψ (u x)) (abs_nonneg _)
      _ = |ψ 0| * |test x| + L * |test x| * |u x| := by ring
  have h1 : Integrable (fun x => |ψ 0| * |test x|) := (htc.integrable_of_hasCompactSupport hts).abs.const_mul _
  have h2 : Integrable (fun x => L * |test x| * |u x|) :=
    ((integrable_memLp_six_mul_compact hu htc hts).abs.const_mul L).congr
      (Eventually.of_forall fun x => by show L*abs (u x * test x) = L*abs (test x)*abs (u x); rw [abs_mul]; ring)
  exact integrable_of_abs_le ((hψc.comp_aestronglyMeasurable hu.aestronglyMeasurable).mul htc.aestronglyMeasurable)
    (h1.add h2) hle

/-- Lipschitz-stetige Funktion einer Glättung M_{κₙ}y mal stetige kompakt getragene Funktion ist integrierbar
    (auf dem Träger der Testfunktion stimmt die Glättung mit der einer abgeschnittenen L²-Funktion überein). -/
theorem integrable_lipschitz_comp_moll_mul_compact {ψ : ℝ → ℝ} {L : ℝ}
    (hψ : ∀ s t, |ψ s - ψ t| ≤ L*|s - t|) (hψc : Continuous ψ) (y : SegmentProfile) (n : ℕ)
    {test : Space → ℝ} (htc : Continuous test) (hts : HasCompactSupport test) :
    Integrable (fun x => ψ (moll y.y ((kern n).normed volume) x) * test x) := by
  obtain ⟨R₀, hR₀⟩ := exists_ball_of_compactSupport hts
  have hcm : Continuous (moll (cutBall y.y (R₀ + 2)) ((kern n).normed volume)) :=
    continuous_moll (kern_smooth n) (kern_compact n)
      ((memLp_two_cut_ball y.y _ y.yL6).locallyIntegrable (by norm_num))
  have hm : Continuous (moll y.y ((kern n).normed volume)) :=
    continuous_moll (kern_smooth n) (kern_compact n) (y.yL6.locallyIntegrable (by norm_num))
  have hle : ∀ x, |ψ (moll y.y ((kern n).normed volume) x) * test x|
      ≤ |ψ 0| * |test x| + L * |test x| * |moll (cutBall y.y (R₀ + 2)) ((kern n).normed volume) x| := by
    intro x
    by_cases hx : x ∈ tsupport test
    · rw [moll_eq_moll_cut hR₀ n hx, abs_mul]
      calc |ψ (moll (cutBall y.y (R₀ + 2)) ((kern n).normed volume) x)| * |test x|
          ≤ (|ψ 0| + L*|moll (cutBall y.y (R₀ + 2)) ((kern n).normed volume) x|) * |test x| :=
          mul_le_mul_of_nonneg_right (abs_lipschitz_le hψ _) (abs_nonneg _)
        _ = |ψ 0| * |test x| + L * |test x| * |moll (cutBall y.y (R₀ + 2)) ((kern n).normed volume) x| := by ring
    · rw [image_eq_zero_of_notMem_tsupport hx]
      simp
  have h1 : Integrable (fun x => |ψ 0| * |test x|) := (htc.integrable_of_hasCompactSupport hts).abs.const_mul _
  have h2 : Integrable (fun x => L * |test x| * |moll (cutBall y.y (R₀ + 2)) ((kern n).normed volume) x|) :=
    ((integrable_mul_test (memLp_two_moll n (memLp_two_cut_ball y.y _ y.yL6)) htc hts).abs.const_mul L).congr
      (Eventually.of_forall fun x => by show L*abs (moll (cutBall y.y (R₀ + 2)) ((kern n).normed volume) x * test x) = L*abs (test x)*abs (moll (cutBall y.y (R₀ + 2)) ((kern n).normed volume) x); rw [abs_mul]; ring)
  exact integrable_of_abs_le ((hψc.comp_aestronglyMeasurable hm.aestronglyMeasurable).mul htc.aestronglyMeasurable)
    (h1.add h2) hle

/-! ### 3. Klassische partielle Integration der gemäßigten Profile -/

/-- S5 für allgemeine stetig differenzierbare ψ:
    ∫ ψ(M_{κₙ}y)·∂ᵢφ = −∫ ψ′(M_{κₙ}y)·(M_{κₙ}gᵢ)·φ. -/
theorem integral_psi_moll_eq_neg {ψ d : ℝ → ℝ} {L c : ℝ} (hψc : Continuous ψ)
    (hψ : ∀ s t, |ψ s - ψ t| ≤ L*|s - t|) (hder : ∀ t, HasDerivAt ψ (d t) t) (hdc : Continuous d)
    (hd : ∀ t, |d t| ≤ c) (y : SegmentProfile) (n : ℕ) (i : Fin 3)
    {test : Space → ℝ} (ht : ContDiff ℝ ∞ test) (hts : HasCompactSupport test) :
    ∫ x, ψ (moll y.y ((kern n).normed volume) x) * fderiv ℝ test x (Pi.single i (1:ℝ)) ∂volume
      = -(∫ x, d (moll y.y ((kern n).normed volume) x) *
          moll (y.grad i) ((kern n).normed volume) x * test x ∂volume) := by
  have hu_loc : LocallyIntegrable y.y volume := y.yL6.locallyIntegrable (by norm_num)
  have hm : Continuous (moll y.y ((kern n).normed volume)) :=
    continuous_moll (kern_smooth n) (kern_compact n) hu_loc
  have hdu : ∀ x, DifferentiableAt ℝ (fun z => ψ (moll y.y ((kern n).normed volume) z)) x :=
    fun x => (hder _).differentiableAt.comp x
      ((hasFDerivAt_moll (kern_smooth n) (kern_compact n) hu_loc x).1).differentiableAt
  have hD : ∀ x, fderiv ℝ (fun z => ψ (moll y.y ((kern n).normed volume) z)) x (Pi.single i (1:ℝ))
      = d (moll y.y ((kern n).normed volume) x) * moll (y.grad i) ((kern n).normed volume) x := by
    intro x
    show partialD (fun z => ψ (moll y.y ((kern n).normed volume) z)) i x = _
    rw [partialD_comp_of_hasDerivAt i hder
      ((hasFDerivAt_moll (kern_smooth n) (kern_compact n) hu_loc x).1).differentiableAt]
    congr 1
    exact fderiv_moll_eq y n x i
  have hmeas : AEStronglyMeasurable (fun x => d (moll y.y ((kern n).normed volume) x)) volume :=
    hdc.comp_aestronglyMeasurable hm.aestronglyMeasurable

  have hf'g : Integrable (fun x => fderiv ℝ (fun z => ψ (moll y.y ((kern n).normed volume) z)) x
      (Pi.single i (1:ℝ)) * test x) := by
    refine (integrable_mul_memLp_two (memLp_two_bounded_mul (C := c) (fun x => hd (moll y.y ((kern n).normed volume) x)) hmeas
      (memLp_two_moll n (y.gradL2 i))) (continuous_memLp_of_compact ht.continuous hts 2)).congr
      (Eventually.of_forall fun x => by show d (moll y.y ((kern n).normed volume) x) * moll (y.grad i) ((kern n).normed volume) x * test x = fderiv ℝ (fun z => ψ (moll y.y ((kern n).normed volume) z)) x (Pi.single i (1:ℝ)) * test x; rw [hD x])



  have hfg' := integrable_lipschitz_comp_moll_mul_compact hψ hψc y n (partial_cont ht i)
    (partial_hasCompactSupport hts i)
  have hfg := integrable_lipschitz_comp_moll_mul_compact hψ hψc y n ht.continuous hts
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'g hfg' hfg
    (fun x _ => hdu x) (fun x _ => ht.differentiable (by simp) x)
  have e1 : ∫ x, ψ (moll y.y ((kern n).normed volume) x) * fderiv ℝ test x (Pi.single i (1:ℝ)) ∂volume
      = ∫ x, (fun z => ψ (moll y.y ((kern n).normed volume) z)) x * fderiv ℝ test x (Pi.single i (1:ℝ)) ∂volume :=
    integral_congr_ae (Eventually.of_forall fun _ => rfl)
  have e2 : ∫ x, fderiv ℝ (fun z => ψ (moll y.y ((kern n).normed volume) z)) x (Pi.single i (1:ℝ)) * test x ∂volume
      = ∫ x, d (moll y.y ((kern n).normed volume) x) *
          moll (y.grad i) ((kern n).normed volume) x * test x ∂volume :=
    integral_congr_ae (Eventually.of_forall fun x => by show fderiv ℝ (fun z => ψ (moll y.y ((kern n).normed volume) z)) x (Pi.single i (1:ℝ)) * test x = d (moll y.y ((kern n).normed volume) x) * moll (y.grad i) ((kern n).normed volume) x * test x; rw [hD x])
  rw [e1, hibp, e2]



/-! ### 4. Grenzübergang mit beschränktem Faktor -/

/-- Grenzübergang für den Term B·(M_{κₙ}g − g)·φ mit messbarem, durch c beschränktem B und g ∈ L²:
    Integrierbarkeit und Konvergenz gegen 0 (Young-Ungleichung; Eₙ = ∫ (M_{κₙ}g − g)² → 0 aus korrektur.M1Moll). -/
theorem integrable_tendsto_integral_bdd_mul_sub {B g : Space → ℝ} {c : ℝ} (hg : MemLp g 2 volume)
    (hB : ∀ x, |B x| ≤ |c|) (hBm : AEStronglyMeasurable B volume)
    {test : Space → ℝ} (htc : Continuous test) (hts : HasCompactSupport test) :
    (∀ n, Integrable (fun x => B x * (moll g ((kern n).normed volume) x - g x) * test x))
      ∧ Tendsto (fun n => ∫ x, B x * (moll g ((kern n).normed volume) x - g x) * test x ∂volume)
          atTop (𝓝 0) := by
  have htest2 : Integrable (fun x => (test x)^2) := integrable_sq_of_compact htc hts
  have hsubm : ∀ n, AEStronglyMeasurable
      (fun x => moll g ((kern n).normed volume) x - g x) volume :=
    fun n => (memLp_two_moll n hg).aestronglyMeasurable.sub hg.aestronglyMeasurable
  have hsub2 : ∀ n, Integrable (fun x => (moll g ((kern n).normed volume) x - g x)^2) := fun n =>
    (memLp_two_iff_integrable_sq (hsubm n)).mp ((memLp_two_moll n hg).sub hg)
  have hFm : ∀ n, AEStronglyMeasurable
      (fun x => B x * (moll g ((kern n).normed volume) x - g x) * test x) volume := fun n =>
    (hBm.mul (hsubm n)).mul htc.aestronglyMeasurable
  have hpq : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∀ x : Space,
      2 * (|B x * (moll g ((kern n).normed volume) x - g x) * test x|)
        ≤ δ⁻¹ * |c|^2 * (moll g ((kern n).normed volume) x - g x)^2 + δ * (1:ℝ) * (test x)^2 := by
    intro n δ hδ x
    have h1 := two_mul_abs_le_sq_split (c * (moll g ((kern n).normed volume) x - g x)) (test x) δ hδ
    have h2 : |B x * (moll g ((kern n).normed volume) x - g x)|
        ≤ |c * (moll g ((kern n).normed volume) x - g x)| := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right (hB x) (abs_nonneg _)
    calc 2 * (|B x * (moll g ((kern n).normed volume) x - g x) * test x|)
        = 2 * (|B x * (moll g ((kern n).normed volume) x - g x)| * |test x|) := by rw [abs_mul]
      _ ≤ 2 * (|c * (moll g ((kern n).normed volume) x - g x)| * |test x|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by norm_num)
      _ ≤ δ⁻¹ * (c * (moll g ((kern n).normed volume) x - g x))^2 + δ * (test x)^2 := h1
      _ = δ⁻¹ * |c|^2 * (moll g ((kern n).normed volume) x - g x)^2 + δ * (1:ℝ) * (test x)^2 := by rw [sq_abs]; ring
  have hint : ∀ n, Integrable (fun x => B x * (moll g ((kern n).normed volume) x - g x) * test x) := by
    intro n
    have hg' : Integrable (fun x => ((1:ℝ)⁻¹ * |c|^2 * (moll g ((kern n).normed volume) x - g x)^2
        + (1:ℝ) * (test x)^2)) := by
      rw [← Pi.add_def]
      exact ((hsub2 n).const_mul ((1:ℝ)⁻¹ * |c|^2)).add (htest2.const_mul (1:ℝ))
    refine integrable_of_abs_le (hFm n) hg' (fun x => ?_)
    have h := hpq n 1 one_pos x
    have hg0 : 0 ≤ |c|^2 * (moll g ((kern n).normed volume) x - g x)^2 + (test x)^2 :=
      add_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
    norm_num at h ⊢
    have hF : |B x * (moll g ((kern n).normed volume) x - g x) * test x| = |B x| * |moll g ((kern n).normed volume) x - g x| * |test x| := by rw [abs_mul, abs_mul]
    linarith [h, hF, hg0, abs_nonneg (B x * (moll g ((kern n).normed volume) x - g x) * test x)]
  refine ⟨hint, tendsto_integral_zero_of_sq_split
    (E := fun n => ∫ x, (moll g ((kern n).normed volume) x - g x)^2 ∂volume)
    (c₁ := |c|^2) (c₂ := ∫ x, (test x)^2 ∂volume)
    (tendsto_integral_sq_moll_sub hg) (fun n => integral_nonneg fun x => sq_nonneg _) (sq_nonneg _)
    (integral_nonneg fun x => sq_nonneg _) ?_⟩
  intro δ hδ n
  have hle := two_abs_integral_le_sq_split (hpq n δ hδ) (hFm n) (hsub2 n) htest2
  rw [one_mul] at hle
  exact hle

/-! ### 5. Hauptsatz: allgemeine glatte Kettenregel -/

/-- **(K1)** Allgemeine glatte Kettenregel für Segmentprofile: ψ stetig mit Lipschitz-Schranke L, überall
    differenzierbar mit stetiger, durch c beschränkter und L_d-Lipschitz-stetiger Ableitung d. Für y ∈ L⁶ mit
    schwachem Gradient g hat ψ ∘ y den schwachen Gradient d(y)·g. -/
theorem smooth_chain_rule {ψ d : ℝ → ℝ} {L c Ld : ℝ} (hψc : Continuous ψ)
    (hψ : ∀ s t, |ψ s - ψ t| ≤ L*|s - t|) (hder : ∀ t, HasDerivAt ψ (d t) t) (hdc : Continuous d)
    (hd : ∀ t, |d t| ≤ c) (hdL : ∀ s t, |d s - d t| ≤ Ld*|s - t|) (y : SegmentProfile) :
    WeakGradient (fun x => ψ (y.y x)) (fun i x => d (y.y x) * y.grad i x) := by
  intro i test ht hts
  have hu_ae : AEStronglyMeasurable y.y volume := y.yL6.aestronglyMeasurable
  have hψc' : Continuous (partialD test i) := partial_cont ht i
  have hψs : HasCompactSupport (partialD test i) := partial_hasCompactSupport hts i
  have hψ2 : Integrable (fun x => (partialD test i x)^2) := integrable_sq_of_compact hψc' hψs
  have hψ0 : ∀ (n : ℕ) {x : Space}, x ∉ tsupport test → partialD test i x = 0 := by
    intro n x hx
    show fderiv ℝ test x (Pi.single i 1) = 0
    rw [fderiv_eq_zero_of_notMem_tsupport hx]
    rfl
  have ht0 : ∀ (n : ℕ) {x : Space}, x ∉ tsupport test →
      moll (y.grad i) ((kern n).normed volume) x * test x = 0 := by
    intro n x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  -- (i) ∫ (ψ(uₙ) − ψ(u))·∂ᵢφ → 0
  obtain ⟨h1i, h1⟩ := integrable_tendsto_integral_sub_mul_of_memLp_six
    (u := y.y) (A := ψ) (L := L) (w := fun _ => partialD test i)
    (C := ∫ x, (partialD test i x)^2 ∂volume) y.yL6 hψc hψ
    (integral_nonneg fun x => sq_nonneg _) (fun n => le_refl _)
    (fun n => hψc'.aestronglyMeasurable) (fun n => hψ2) hts hψ0
  have hi1 : Integrable (fun x => ψ (y.y x) * partialD test i x) :=
    integrable_lipschitz_comp_mul_compact hψ hψc y.yL6 hψc' hψs
  have hA : Tendsto (fun n => ∫ x, ψ (moll y.y ((kern n).normed volume) x)
        * partialD test i x ∂volume) atTop
      (𝓝 (∫ x, ψ (y.y x) * partialD test i x ∂volume)) := by
    have hkey : ∀ n, ∫ x, ψ (moll y.y ((kern n).normed volume) x) * partialD test i x ∂volume
        = ∫ x, ψ (y.y x) * partialD test i x ∂volume
          + ∫ x, (ψ (moll y.y ((kern n).normed volume) x) - ψ (y.y x)) * partialD test i x ∂volume := by
      intro n
      have hcongr : ∫ x, ψ (moll y.y ((kern n).normed volume) x) * partialD test i x ∂volume
          = ∫ x, (ψ (y.y x) * partialD test i x
              + (ψ (moll y.y ((kern n).normed volume) x) - ψ (y.y x)) * partialD test i x) ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hcongr, integral_add hi1 (h1i n)]
    rw [funext hkey]
    simpa [add_zero] using
      (tendsto_const_nhds (x := ∫ x, ψ (y.y x) * partialD test i x ∂volume)).add h1
  -- (ii) ∫ d(uₙ)·(M_{κₙ}gᵢ)·φ = ∫ d(u)·gᵢ·φ + ∫ (d(uₙ) − d(u))·(M_{κₙ}gᵢ)·φ + ∫ d(u)·(M_{κₙ}gᵢ − gᵢ)·φ
  obtain ⟨M_t, hMt0, hMt⟩ := exists_abs_bound_of_compactSupport ht.continuous hts
  have hGn : 0 ≤ ∫ x, (y.grad i x)^2 ∂volume := integral_nonneg fun x => sq_nonneg _
  have hw2 : ∀ n, Integrable (fun x => (moll (y.grad i) ((kern n).normed volume) x * test x)^2) :=
    fun n => integrable_sq_mul_test (memLp_two_moll n (y.gradL2 i)) ht.continuous hts
  have hwb : ∀ n, ∫ x, (moll (y.grad i) ((kern n).normed volume) x * test x)^2 ∂volume
      ≤ M_t^2 * ∫ x, (y.grad i x)^2 ∂volume := by
    intro n
    have hYoung := integral_moll_sq_le (kern_smooth n) (kern_compact n) ((kern n).nonneg_normed)
      ((kern n).integral_normed) (y.gradL2 i)
    calc ∫ x, (moll (y.grad i) ((kern n).normed volume) x * test x)^2 ∂volume
        ≤ ∫ x, M_t^2 * (moll (y.grad i) ((kern n).normed volume) x)^2 ∂volume := by
          refine integral_mono_ae (hw2 n) (hYoung.1.const_mul (M_t^2)) (Eventually.of_forall fun x => ?_)
          have e1 : |test x|^2 ≤ M_t^2 := pow_le_pow_left₀ (abs_nonneg _) (hMt x) 2
          show (moll (y.grad i) ((kern n).normed volume) x * test x)^2
            ≤ M_t^2 * (moll (y.grad i) ((kern n).normed volume) x)^2
          have hs : (test x)^2 = |test x|^2 := (sq_abs _).symm
          rw [mul_pow, hs]
          calc (moll (y.grad i) ((kern n).normed volume) x)^2 * |test x|^2
              ≤ (moll (y.grad i) ((kern n).normed volume) x)^2 * M_t^2 :=
            mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
            _ = M_t^2 * (moll (y.grad i) ((kern n).normed volume) x)^2 := by ring
      _ = M_t^2 * ∫ x, (moll (y.grad i) ((kern n).normed volume) x)^2 ∂volume :=
          (integral_const_mul (M_t^2) (fun x => (moll (y.grad i) ((kern n).normed volume) x)^2))
      _ ≤ M_t^2 * ∫ x, (y.grad i x)^2 ∂volume :=
          mul_le_mul_of_nonneg_left hYoung.2 (sq_nonneg M_t)
  obtain ⟨h2i, h2⟩ := integrable_tendsto_integral_sub_mul_of_memLp_six
    (u := y.y) (A := d) (L := Ld)
    (w := fun n x => moll (y.grad i) ((kern n).normed volume) x * test x)
    (C := M_t^2 * ∫ x, (y.grad i x)^2 ∂volume) y.yL6 hdc hdL
    (mul_nonneg (sq_nonneg M_t) hGn) hwb
    (fun n => (memLp_two_moll n (y.gradL2 i)).aestronglyMeasurable.mul ht.continuous.aestronglyMeasurable)
    hw2 hts ht0
  obtain ⟨h3i, h3⟩ := integrable_tendsto_integral_bdd_mul_sub (B := fun x => d (y.y x)) (g := y.grad i)
    (c := c) (y.gradL2 i) (fun x => by
      have hc : 0 ≤ c := le_trans (abs_nonneg _) (hd (y.y x))
      exact (hd (y.y x)).trans (le_of_eq (abs_of_nonneg hc).symm))
      (hdc.comp_aestronglyMeasurable hu_ae) ht.continuous hts
  have hB : Tendsto (fun n => ∫ x, d (moll y.y ((kern n).normed volume) x)
      * moll (y.grad i) ((kern n).normed volume) x * test x ∂volume) atTop
      (𝓝 (∫ x, d (y.y x) * y.grad i x * test x ∂volume)) := by
    have hkey : ∀ n, ∫ x, d (moll y.y ((kern n).normed volume) x) * moll (y.grad i) ((kern n).normed volume) x
        * test x ∂volume
        = ∫ x, d (y.y x) * y.grad i x * test x ∂volume
          + (∫ x, (d (moll y.y ((kern n).normed volume) x) - d (y.y x))
              * (moll (y.grad i) ((kern n).normed volume) x * test x) ∂volume
            + ∫ x, d (y.y x) * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x)
              * test x ∂volume) := by
      intro n
      have hiB : Integrable (fun x => d (y.y x) * y.grad i x * test x) := by
        simpa only [mul_assoc] using
          integrable_bounded_mul (fun x => by
            have hc : 0 ≤ c := le_trans (abs_nonneg _) (hd (y.y x))
            exact (hd (y.y x)).trans (le_of_eq (abs_of_nonneg hc).symm))
            (integrable_mul_test (y.gradL2 i) ht.continuous hts)
            (hdc.comp_aestronglyMeasurable hu_ae)
      have hcongr : ∫ x, d (moll y.y ((kern n).normed volume) x) * moll (y.grad i) ((kern n).normed volume) x
          * test x ∂volume
          = ∫ x, (d (y.y x) * y.grad i x * test x + ((d (moll y.y ((kern n).normed volume) x) - d (y.y x))
              * (moll (y.grad i) ((kern n).normed volume) x * test x) + d (y.y x)
              * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x) * test x)) ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      have hiFH : Integrable (fun x => ((d (moll y.y ((kern n).normed volume) x) - d (y.y x))
          * (moll (y.grad i) ((kern n).normed volume) x * test x) + d (y.y x)
          * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x) * test x)) := by
        rw [← Pi.add_def]
        exact (h2i n).add (h3i n)
      have e1 : ∫ x, (d (y.y x) * y.grad i x * test x + ((d (moll y.y ((kern n).normed volume) x) - d (y.y x))
          * (moll (y.grad i) ((kern n).normed volume) x * test x) + d (y.y x)
          * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x) * test x)) ∂volume
          = ∫ x, d (y.y x) * y.grad i x * test x ∂volume
            + ∫ x, ((d (moll y.y ((kern n).normed volume) x) - d (y.y x))
                * (moll (y.grad i) ((kern n).normed volume) x * test x) + d (y.y x)
                * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x) * test x) ∂volume :=
        integral_add_lambda hiB hiFH
      have e2 : ∫ x, ((d (moll y.y ((kern n).normed volume) x) - d (y.y x))
          * (moll (y.grad i) ((kern n).normed volume) x * test x) + d (y.y x)
          * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x) * test x) ∂volume
          = ∫ x, (d (moll y.y ((kern n).normed volume) x) - d (y.y x))
              * (moll (y.grad i) ((kern n).normed volume) x * test x) ∂volume
            + ∫ x, d (y.y x) * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x)
              * test x ∂volume :=
        integral_add_lambda (h2i n) (h3i n)
      rw [hcongr, e1, e2]
    rw [funext hkey]
    simpa [add_zero] using
      (tendsto_const_nhds (x := ∫ x, d (y.y x) * y.grad i x * test x ∂volume)).add (h2.add h3)
  -- Schluss: partielle Integration der gemäßigten Profile und Grenzübergang
  have hIBP : ∀ n, ∫ x, ψ (moll y.y ((kern n).normed volume) x) * partialD test i x ∂volume
      = -(∫ x, d (moll y.y ((kern n).normed volume) x)
          * moll (y.grad i) ((kern n).normed volume) x * test x ∂volume) :=
    fun n => integral_psi_moll_eq_neg hψc hψ hder hdc hd y n i ht hts
  have hcongr : (fun n => -(∫ x, d (moll y.y ((kern n).normed volume) x)
      * moll (y.grad i) ((kern n).normed volume) x * test x ∂volume))
      =ᶠ[atTop] (fun n => ∫ x, ψ (moll y.y ((kern n).normed volume) x)
        * partialD test i x ∂volume) :=
    Eventually.of_forall fun n => (hIBP n).symm
  have heq := tendsto_nhds_unique hA (hB.neg.congr' hcongr)
  exact heq

/-- Gegenprobe am bisherigen Satz: Für den Majoranten liefert die allgemeine Kettenregel dieselbe Aussage wie
    `majorantChainRule`. -/
example (y : SegmentProfile) : WeakGradient (fun x => lapseMajorant (y.y x)) (morreyGrad y) :=
  smooth_chain_rule continuous_lapseMajorant
    (fun s t => by show |lapseMajorant s - lapseMajorant t| ≤ 1*|s - t|; simpa using abs_sub_lapseMajorant_le s t)
    (fun t => hasDerivAt_lapseMajorant t) continuous_lapseMajorantDeriv
    (fun t => lapseMajorantDeriv_abs_le t)
    (fun s t => by show |lapseMajorantDeriv s - lapseMajorantDeriv t| ≤ 4*|s - t|; simpa using abs_sub_lapseMajorantDeriv_le s t) y

end SSZ.M1

#print axioms SSZ.M1.partialD_comp_of_hasDerivAt
#print axioms SSZ.M1.abs_lipschitz_le
#print axioms SSZ.M1.integrable_lipschitz_comp_mul_compact
#print axioms SSZ.M1.integrable_lipschitz_comp_moll_mul_compact
#print axioms SSZ.M1.integral_psi_moll_eq_neg
#print axioms SSZ.M1.integrable_tendsto_integral_bdd_mul_sub
#print axioms SSZ.M1.smooth_chain_rule
