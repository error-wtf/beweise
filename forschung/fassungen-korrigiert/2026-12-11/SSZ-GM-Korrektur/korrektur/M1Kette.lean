import korrektur.M1Moll
import korrektur.M1Morrey

/-! T06, Stufe S, Teil 3 (S5 und S8): Kettenregel für den Majoranten w ∘ y.

    Für ein Segmentprofil y (y ∈ L⁶, g = ∇y komponentenweise in L², schwacher Gradient) wird
    w(y) = lapseMajorant ∘ y der schwache Gradient w′(y)·g zugeschrieben. Beweisschritte:
      S5  klassische partielle Integration für die gemäßigten Profile M_{κₙ} y (Mathlib:
          `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) nach der Kettenregel
          ∂ᵢ(w ∘ M_{κₙ} y) = w′(M_{κₙ} y)·M_{κₙ} gᵢ (Vertauschung aus M1Moll);
      Abschneiden: auf dem Träger der Testfunktion ist M_{κₙ} y = M_{κₙ}(y·1_B), wobei
          y·1_B ∈ L² liegt (L⁶ auf endlichen Maßen, Mathlib: `MemLp.mono_exponent`);
      S8  Grenzübergang n → ∞ mit der Young-Ungleichung 2|ab| ≤ δ⁻¹a² + δb² und der
          L²-Konvergenz aus M1Moll (`tendsto_integral_sq_moll_sub`).
    Herleitung: HERLEITUNGEN/M1_T06_StufeS_Kettenregel.md, Abschnitte 5 und 8.
    Kein sorry, kein Axiom, keine Zusatzvoraussetzung. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology NNReal ENNReal

namespace SSZ.M1

/-! ### 1. Lipschitz-Abschätzungen des Majoranten (aus Stufe S7) -/

/-- Der Majorant ist 1-Lipschitz, in absoluten Differenzen. -/
theorem abs_sub_lapseMajorant_le (s t : ℝ) : |lapseMajorant s - lapseMajorant t| ≤ |s - t| := by
  have h := lipschitzWith_lapseMajorant.edist_le_mul s t
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_one, one_mul,
    ENNReal.ofReal_le_ofReal_iff (abs_nonneg _)] at h
  exact h

/-- Seine Ableitung ist 4-Lipschitz, in absoluten Differenzen. -/
theorem abs_sub_lapseMajorantDeriv_le (s t : ℝ) :
    |lapseMajorantDeriv s - lapseMajorantDeriv t| ≤ 4*|s - t| := by
  have h := lipschitzWith_lapseMajorantDeriv.edist_le_mul s t
  have h4 : ((4:ℝ≥0):ℝ≥0∞) = ENNReal.ofReal 4 := by norm_num
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, h4, ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  exact h

/-! ### 2. Integrierbarkeit: beschränkte Faktoren, Produkte, Majoranten -/

/-- Beschränkter Faktor mal integrierbare Funktion (Mathlib: `Integrable.bdd_mul`). -/
theorem integrable_bounded_mul {a b : Space → ℝ} {c : ℝ} (ha : ∀ x, |a x| ≤ c)
    (hb : Integrable b) (ham : AEStronglyMeasurable a volume) : Integrable (fun x => a x * b x) :=
  hb.bdd_mul ham (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact ha x)

/-- Produkt zweier L²-Funktionen (Mathlib: `MemLp.integrable_mul`). -/
theorem integrable_mul_memLp_two {a b : Space → ℝ} (ha : MemLp a 2 volume) (hb : MemLp b 2 volume) :
    Integrable (fun x => a x * b x) := ha.integrable_mul hb

/-- L²-Funktion mal stetige kompakt getragene Funktion. -/
theorem integrable_mul_test {a : Space → ℝ} {test : Space → ℝ} (ha : MemLp a 2 volume)
    (htc : Continuous test) (hts : HasCompactSupport test) : Integrable (fun x => a x * test x) :=
  integrable_mul_memLp_two ha (continuous_memLp_of_compact htc hts 2)

/-- Aus einer integrierbaren Majorante für |F| folgt die Integrierbarkeit von F
    (Mathlib: `integrable_norm_iff`). -/
theorem integrable_of_abs_le {F g : Space → ℝ} (hFm : AEStronglyMeasurable F volume)
    (hg : Integrable g) (h : ∀ x, |F x| ≤ g x) : Integrable F :=
  (integrable_norm_iff hFm).mp
    (hg.mono' hFm.norm (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_abs]; exact h x))

/-- Jede stetige kompakt getragene Funktion ist beschränkt (Mathlib: `IsCompact.bddAbove_image`). -/
theorem exists_abs_bound_of_compactSupport {f : Space → ℝ} (hf : Continuous f)
    (hs : HasCompactSupport f) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M := by
  obtain ⟨M, hM⟩ := hs.isCompact.bddAbove_image (f := fun x => |f x|) hf.abs.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_left M 0)
  · rw [image_eq_zero_of_notMem_tsupport hx]
    simp

/-- Der Träger einer kompakt getragenen Funktion liegt in einer abgeschlossenen Kugel um den Ursprung. -/
theorem exists_ball_of_compactSupport {f : Space → ℝ} (hs : HasCompactSupport f) :
    ∃ R : ℝ, ∀ x ∈ tsupport f, ‖x‖ ≤ R :=
  (hs.isCompact.bddAbove_image continuous_id.norm.continuousOn).imp
    fun _ hR x hx => hR ⟨x, hx, rfl⟩

/-- Quadrat einer Funktion mit kompakt getragenem stetigem Faktor: L² mal L². -/
theorem integrable_sq_mul_test {a : Space → ℝ} {test : Space → ℝ} (ha : MemLp a 2 volume)
    (htc : Continuous test) (hts : HasCompactSupport test) :
    Integrable (fun x => (a x * test x)^2) := by
  obtain ⟨M, hM0, hM⟩ := exists_abs_bound_of_compactSupport htc hts
  have hia : Integrable (fun x => (a x)^2) := (memLp_two_iff_integrable_sq ha.aestronglyMeasurable).mp ha
  have hmajor : Integrable (fun x => M^2 * (a x)^2) := hia.const_mul (M^2)
  have hFm : AEStronglyMeasurable (fun x => (a x * test x)^2) volume :=
    (ha.aestronglyMeasurable.mul htc.aestronglyMeasurable).pow 2
  refine hmajor.mono' hFm (Eventually.of_forall fun x => ?_)
  have e1 : |test x|^2 ≤ M^2 := pow_le_pow_left₀ (abs_nonneg _) (hM x) 2
  calc ‖(a x * test x)^2‖ = (a x)^2 * (test x)^2 := by rw [Real.norm_eq_abs, abs_pow, sq_abs, mul_pow]
    _ = |a x|^2 * |test x|^2 := by rw [sq_abs, sq_abs]
    _ ≤ |a x|^2 * M^2 := mul_le_mul_of_nonneg_left e1 (sq_nonneg _)
    _ = M^2 * (a x)^2 := by rw [sq_abs]; ring

/-! ### 3. Young-Ungleichung mit Parameter und Grenzwertlemma -/

/-- Young-Ungleichung mit freiem Parameter δ > 0, ohne Wurzeln (aus δ·(|a| − δ|b|)² ≥ 0). -/
theorem two_mul_abs_le_sq_split (a b δ : ℝ) (hδ : 0 < δ) :
    2 * (|a| * |b|) ≤ δ⁻¹ * a^2 + δ * b^2 := by
  have h5 : 0 ≤ δ * (|a| - δ * |b|)^2 := mul_nonneg hδ.le (sq_nonneg _)
  have hsq : |a|^2 = a^2 := sq_abs a
  have hsq2 : |b|^2 = b^2 := sq_abs b
  have h6 : δ * (δ * (δ⁻¹ * a^2 + δ * b^2)) = δ * |a|^2 + δ^3 * |b|^2 := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hδ), one_mul, ← hsq, ← hsq2]
    ring
  have key : δ * (δ * (2 * (|a| * |b|))) ≤ δ * (δ * (δ⁻¹ * a^2 + δ * b^2)) := by
    rw [h6]
    nlinarith [h5]
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left key hδ) hδ

/-- Integralform der Young-Ungleichung: Aus 2|F| ≤ δ⁻¹·c·p² + δ·d·q² folgt die gleiche
    Abschätzung für die Integrale. -/
theorem two_abs_integral_le_sq_split {F p q : Space → ℝ} {c d δ : ℝ}
    (hpq : ∀ x, 2 * |F x| ≤ δ⁻¹ * c * (p x)^2 + δ * d * (q x)^2)
    (hFm : AEStronglyMeasurable F volume)
    (hip : Integrable (fun x => (p x)^2)) (hiq : Integrable (fun x => (q x)^2)) :
    2 * |∫ x, F x ∂volume|
      ≤ δ⁻¹ * (c * ∫ x, (p x)^2 ∂volume) + δ * (d * ∫ x, (q x)^2 ∂volume) := by
  have hmajor : Integrable (fun x => δ⁻¹ * c * (p x)^2 + δ * d * (q x)^2) := by
    rw [← Pi.add_def]
    exact (hip.const_mul (δ⁻¹ * c)).add (hiq.const_mul (δ * d))
  have h2F : Integrable (fun x => 2 * |F x|) :=
    hmajor.mono' (hFm.norm.const_mul 2) (Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_abs]
      exact hpq x)
  have hEq : (fun x => |F x|) = fun x => ((1:ℝ)/2) * (2 * |F x|) := by funext x; ring
  have hFabs : Integrable (fun x => |F x|) := by
    rw [hEq]; exact h2F.const_mul ((1:ℝ)/2)
  calc 2 * |∫ x, F x ∂volume|
      ≤ 2 * ∫ x, |F x| ∂volume := by
        nlinarith [abs_integral_le_integral_abs (μ := volume) (f := fun x => F x)]
    _ = ∫ x, 2 * |F x| ∂volume := (integral_const_mul (2:ℝ) (fun x => |F x|)).symm
    _ ≤ ∫ x, δ⁻¹ * c * (p x)^2 + δ * d * (q x)^2 ∂volume :=
        integral_mono_ae h2F hmajor (Eventually.of_forall fun x => hpq x)
    _ = δ⁻¹ * (c * ∫ x, (p x)^2 ∂volume) + δ * (d * ∫ x, (q x)^2 ∂volume) := by
        rw [integral_add (hip.const_mul (δ⁻¹ * c)) (hiq.const_mul (δ * d)),
          integral_const_mul (δ⁻¹ * c) (fun x => (p x)^2),
          integral_const_mul (δ * d) (fun x => (q x)^2)]
        ring

/-- Grenzwertlemma: Ist jedes Integral für jedes δ > 0 durch (δ⁻¹·c₁·Eₙ + δ·c₂)/2 beherrscht
    (c₁, c₂ ≥ 0, Eₙ ≥ 0, Eₙ → 0), so konvergieren die Integrale gegen 0. -/
theorem tendsto_integral_zero_of_sq_split {F : ℕ → Space → ℝ} {E : ℕ → ℝ} {c₁ c₂ : ℝ}
    (hE : Tendsto E atTop (𝓝 0)) (hEn : ∀ n, 0 ≤ E n) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂)
    (hb : ∀ δ : ℝ, 0 < δ → ∀ n,
      2 * |∫ x, F n x ∂volume| ≤ δ⁻¹ * (c₁ * E n) + δ * c₂) :
    Tendsto (fun n => ∫ x, F n x ∂volume) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc1' : (0:ℝ) < c₁ + 1 := by linarith
  have hc2' : (0:ℝ) < c₂ + 1 := by linarith
  have hδ : (0:ℝ) < ε / (c₂ + 1) := div_pos hε hc2'
  filter_upwards [(Metric.tendsto_nhds.mp hE (ε * (ε / (c₂ + 1)) / (c₁ + 1)) (by positivity))] with n hn
  have h1 := hb _ hδ n
  rw [Real.dist_eq, sub_zero]
  have hn' : E n ≤ ε * (ε / (c₂ + 1)) / (c₁ + 1) := le_of_lt (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hEn n)] at hn; exact hn)
  have h2 : (ε / (c₂ + 1))⁻¹ * (c₁ * E n) ≤ ε * c₁ / (c₁ + 1) := by
    have hle : c₁ * E n ≤ c₁ * (ε * (ε / (c₂ + 1)) / (c₁ + 1)) :=
      mul_le_mul_of_nonneg_left hn' hc1
    have hkey : ((ε / (c₂ + 1))⁻¹) * (c₁ * (ε * (ε / (c₂ + 1)) / (c₁ + 1))) = ε * c₁ / (c₁ + 1) := by
      field_simp [ne_of_gt hε, ne_of_gt hc1', ne_of_gt hc2']
    exact le_trans (mul_le_mul_of_nonneg_left hle (by positivity)) (le_of_eq hkey)
  have hεc : ε * c₁ / (c₁ + 1) < ε := by rw [div_lt_iff₀ hc1']; linarith
  have h3 : ε / (c₂ + 1) * c₂ ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc2']; linarith
  nlinarith

/-! ### 4. Kettenregel und klassische partielle Integration (S5) -/

/-- Beschränkter Faktor mal L²-Funktion liegt wieder in L². -/
theorem memLp_two_bounded_mul {c v : Space → ℝ} {C : ℝ} (hc : ∀ x, |c x| ≤ C)
    (hcm : AEStronglyMeasurable c volume) (hv : MemLp v 2 volume) :
    MemLp (fun x => c x * v x) 2 volume := by
  have hv2 : Integrable (fun x => (v x)^2) := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mp hv
  have hmajor : Integrable (fun x => C^2 * (v x)^2) := hv2.const_mul (C^2)
  refine (memLp_two_iff_integrable_sq (hcm.mul hv.aestronglyMeasurable)).mpr
    (hmajor.mono' ((hcm.mul hv.aestronglyMeasurable).pow 2) (Eventually.of_forall fun x => ?_))
  calc ‖(c x * v x)^2‖ = (c x)^2 * (v x)^2 := by rw [Real.norm_eq_abs, abs_pow, sq_abs, mul_pow]
    _ = |c x|^2 * (v x)^2 := by rw [sq_abs]
    _ ≤ C^2 * (v x)^2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hc x) 2) (sq_nonneg _)

/-- Außerhalb des abgeschlossenen Trägers verschwindet die Ableitung. -/
theorem fderiv_eq_zero_of_notMem_tsupport {f : Space → ℝ} {x : Space} (hx : x ∉ tsupport f) :
    fderiv ℝ f x = 0 := by
  have hz : f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    have hopen : (tsupport f)ᶜ ∈ 𝓝 x := (isOpen_compl_iff.mpr (isClosed_tsupport f)).mem_nhds hx
    filter_upwards [hopen] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq (f₁ := f) hz).fderiv

/-- Klassische Kettenregel in einer Richtung: ∂ᵢ(w ∘ u)(x) = w′(u x)·∂ᵢu(x). -/
theorem partialD_lapseMajorant_comp {u : Space → ℝ} {x : Space} (i : Fin 3)
    (hu : DifferentiableAt ℝ u x) :
    partialD (fun z => lapseMajorant (u z)) i x = lapseMajorantDeriv (u x) * partialD u i x := by
  have h3 : HasFDerivAt (fun z : Space => lapseMajorant (u z))
      ((ContinuousLinearMap.toSpanSingleton ℝ (lapseMajorantDeriv (u x))).comp (fderiv ℝ u x)) x :=
    (hasDerivAt_lapseMajorant (u x)).hasFDerivAt.comp x hu.hasFDerivAt
  unfold partialD
  rw [h3.fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply, mul_comm]

/-- Der Majorant einer differenzierbaren Funktion ist differenzierbar. -/
theorem differentiable_lapseMajorant_comp {u : Space → ℝ} (hu : Differentiable ℝ u) :
    Differentiable ℝ (fun z => lapseMajorant (u z)) :=
  fun x => ((hasDerivAt_lapseMajorant (u x)).differentiableAt).comp x (hu x)

/-- Klassische partielle Integration für beschränkte differenzierbare Funktionen, deren i-te Ableitung
    in L² liegt (Mathlib: `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`). -/
theorem integral_mul_fderiv_eq_neg_of_sq {a b : Space → ℝ} {ca : ℝ} (i : Fin 3)
    (hca : ∀ x, |a x| ≤ ca) (hda : Differentiable ℝ a)
    (hD : ∀ x, fderiv ℝ a x (Pi.single i 1) = b x)
    (hb2 : MemLp b 2 volume)
    {test : Space → ℝ} (ht : ContDiff ℝ ∞ test) (hts : HasCompactSupport test) :
    ∫ x, a x * fderiv ℝ test x (Pi.single i 1) ∂volume = -(∫ x, b x * test x ∂volume) := by
  have ham : AEStronglyMeasurable a volume := hda.continuous.aestronglyMeasurable
  have hib : Integrable (fun x => b x * test x) := integrable_mul_test hb2 ht.continuous hts
  have hψc : Continuous (partialD test i) := partial_cont ht i
  have hψs : HasCompactSupport (partialD test i) := partial_hasCompactSupport hts i
  have hbrw : (fun x => b x * test x) = fun x => fderiv ℝ a x (Pi.single i 1) * test x :=
    funext fun x => by rw [hD x]
  rw [hbrw]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (by simpa only [hD] using hib)
    (integrable_bounded_mul hca (hψc.integrable_of_hasCompactSupport hψs) ham)
    (integrable_bounded_mul hca (ht.continuous.integrable_of_hasCompactSupport hts) ham)
    (fun x _ => hda x) (fun x _ => ht.differentiable (by simp) x)

/-! ### 5. Gemäßigte Profile: Ableitung und partielle Integration (S5) -/

/-- Die normierten Kerne sind glatt. -/
theorem kern_smooth (n : ℕ) : ContDiff ℝ ∞ ((kern n).normed volume) :=
  (kern n).contDiff_normed (n := ⊤)

/-- Die Kerne sind kompakt getragen. -/
theorem kern_compact (n : ℕ) : HasCompactSupport ((kern n).normed volume) :=
  (kern n).hasCompactSupport_normed

/-- Die Mollifikation einer L²-Funktion liegt wieder in L² (Young (2,1) aus M1Moll). -/
theorem memLp_two_moll {g : Space → ℝ} (n : ℕ) (hg : MemLp g 2 volume) :
    MemLp (moll g ((kern n).normed volume)) 2 volume := by
  have hc : Continuous (moll g ((kern n).normed volume)) :=
    continuous_moll (kern_smooth n) (kern_compact n) (hg.locallyIntegrable (by norm_num))
  exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
    (integral_moll_sq_le (kern_smooth n) (kern_compact n) ((kern n).nonneg_normed)
      ((kern n).integral_normed) hg).1

/-- Der äußere Radius der Kerne ist höchstens 1. -/
theorem kern_rOut_le_one (n : ℕ) : (kern n).rOut ≤ 1 := by
  show (1:ℝ)/((n:ℝ)+1) ≤ 1
  rw [div_le_one (by positivity)]
  have : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  linarith

/-- Klassische Ableitung der gemäßigten Profile: ∂ᵢ M_{κₙ} y = M_{κₙ} gᵢ (Vertauschung aus M1Moll). -/
theorem fderiv_moll_eq (y : SegmentProfile) (n : ℕ) (x : Space) (i : Fin 3) :
    fderiv ℝ (moll y.y ((kern n).normed volume)) x (Pi.single i 1)
      = moll (y.grad i) ((kern n).normed volume) x := by
  have hu_loc : LocallyIntegrable y.y volume := y.yL6.locallyIntegrable (by norm_num)
  have h1 := (hasFDerivAt_moll (kern_smooth n) (kern_compact n) hu_loc x).1
  rw [h1.fderiv]
  exact moll_weak_commute (kern_smooth n) (kern_compact n) hu_loc y.weak x i

/-- S5: Klassische partielle Integration für die gemäßigten Profile:
    ∫ w(M_{κₙ}y)·∂ᵢφ = −∫ w′(M_{κₙ}y)·(M_{κₙ}gᵢ)·φ. -/
theorem integral_lapse_moll_eq_neg (y : SegmentProfile) (n : ℕ) (i : Fin 3)
    {test : Space → ℝ} (ht : ContDiff ℝ ∞ test) (hts : HasCompactSupport test) :
    ∫ x, lapseMajorant (moll y.y ((kern n).normed volume) x) * fderiv ℝ test x (Pi.single i 1) ∂volume
      = -(∫ x, lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) *
          moll (y.grad i) ((kern n).normed volume) x * test x ∂volume) := by
  have hu_loc : LocallyIntegrable y.y volume := y.yL6.locallyIntegrable (by norm_num)
  have hd : Differentiable ℝ (fun z => lapseMajorant (moll y.y ((kern n).normed volume) z)) :=
    differentiable_lapseMajorant_comp
      (fun x => ((hasFDerivAt_moll (kern_smooth n) (kern_compact n) hu_loc x).1).differentiableAt)
  have hb2 : MemLp (fun x => lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) *
      moll (y.grad i) ((kern n).normed volume) x) 2 volume :=
    memLp_two_bounded_mul (fun x => (lapseMajorantDeriv_abs_le _).trans (le_refl 4))
      ((continuous_lapseMajorantDeriv.comp
        (continuous_moll (kern_smooth n) (kern_compact n) hu_loc)).aestronglyMeasurable)
      (memLp_two_moll n (y.gradL2 i))
  refine integral_mul_fderiv_eq_neg_of_sq
    (a := fun x => lapseMajorant (moll y.y ((kern n).normed volume) x))
    (b := fun x => lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) *
      moll (y.grad i) ((kern n).normed volume) x)
    i (fun x => lapseMajorant_abs_le_two _) hd ?_ hb2 ht hts
  intro x
  show partialD (fun z => lapseMajorant (moll y.y ((kern n).normed volume) z)) i x = _
  rw [partialD_lapseMajorant_comp i
      ((hasFDerivAt_moll (kern_smooth n) (kern_compact n) hu_loc x).1).differentiableAt]
  congr 1
  exact fderiv_moll_eq y n x i

/-! ### 6. Abschneiden: L⁶ liegt lokal in L² -/

/-- Auf die offene Kugel B(0,R) abgeschnittene Funktion. -/
def cutBall (u : Space → ℝ) (R : ℝ) : Space → ℝ :=
  fun z => u z * (ball (0:Space) R).indicator (fun _ => (1:ℝ)) z

/-- Eine L⁶-Funktion, auf eine Kugel abgeschnitten, liegt in L² (L⁶ ⊂ L² auf endlichen Maßen;
    Mathlib: `MemLp.mono_exponent`, `eLpNorm_restrict_eq_of_support_subset`). -/
theorem memLp_two_cut_ball (u : Space → ℝ) (R : ℝ) (hu : MemLp u 6 volume) :
    MemLp (cutBall u R) 2 volume := by
  have hfin : IsFiniteMeasure (volume.restrict (ball (0:Space) R)) :=
    isFiniteMeasure_restrict.2 (measure_ball_ne_top (x := (0:Space)) (r := R))
  have hmeas : Measurable ((ball (0:Space) R).indicator (fun _ : Space => (1:ℝ))) :=
    Measurable.indicator measurable_const measurableSet_ball
  have hfm : AEStronglyMeasurable (cutBall u R) volume :=
    hu.aestronglyMeasurable.mul hmeas.aestronglyMeasurable
  have h1 : MemLp (cutBall u R) 6 (volume.restrict (ball (0:Space) R)) :=
    (hu.mono_measure Measure.restrict_le_self).of_le
      ((hu.aestronglyMeasurable.mono_measure Measure.restrict_le_self).mul hmeas.aestronglyMeasurable)
      (Eventually.of_forall fun z => by
        unfold cutBall
        by_cases hz : z ∈ ball (0:Space) R
        · simp [Set.indicator_of_mem hz]
        · simp [Set.indicator_of_notMem hz])
  have h2 := h1.mono_exponent (p := 2) (q := 6) (by norm_num)
  have h3 : eLpNorm (cutBall u R) 2 (volume.restrict (ball (0:Space) R))
      = eLpNorm (cutBall u R) 2 volume :=
    eLpNorm_restrict_eq_of_support_subset hfm (fun z hz => by
      by_contra hc
      have hz' : u z * (ball (0:Space) R).indicator (fun _ => (1:ℝ)) z ≠ 0 := hz
      rw [Set.indicator_of_notMem hc, mul_zero] at hz'
      exact hz' rfl)
  unfold MemLp at h2 ⊢
  rw [h3] at h2
  exact h2

/-- Abschneide-Identität: Liegt K in der abgeschlossenen Kugel B̄(0, R₀), so stimmt auf K die Mollifikation
    von u mit der Mollifikation der auf B(0, R₀+2) abgeschnittenen Funktion überein
    (der Träger von κₙ liegt in der offenen Kugel B(0,1)). -/
theorem moll_eq_moll_cut {u : Space → ℝ} {R₀ : ℝ} {K : Set Space} (hR₀ : ∀ x ∈ K, ‖x‖ ≤ R₀)
    (n : ℕ) {x : Space} (hx : x ∈ K) :
    moll u ((kern n).normed volume) x = moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x := by
  unfold moll cutBall
  symm
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show u z * (ball (0:Space) (R₀ + 2)).indicator (fun _ => (1:ℝ)) z * (kern n).normed volume (x - z)
      = u z * (kern n).normed volume (x - z)
  by_cases hz : z ∈ ball (0:Space) (R₀ + 2)
  · rw [Set.indicator_of_mem hz, mul_one]
  · have h0 : (kern n).normed volume (x - z) = 0 := by
      refine Function.notMem_support.mp fun hs => ?_
      rw [(kern n).support_normed_eq] at hs
      have h1 : ‖x - z‖ < (kern n).rOut := mem_ball_zero_iff.mp hs
      have h2 : (kern n).rOut ≤ 1 := kern_rOut_le_one n
      have h3 : R₀ + 2 ≤ ‖z‖ := not_lt.mp (mem_ball_zero_iff.not.mp hz)
      have h4 : ‖z‖ - ‖x‖ ≤ ‖x - z‖ := by rw [norm_sub_rev]; exact norm_sub_norm_le z x
      linarith [hR₀ x hx]
    simp [h0]

/-- Innerhalb der abgeschlossenen Kugel B̄(0,R₀) schneidet `cutBall u (R₀+2)` nichts ab. -/
theorem cutBall_eq {u : Space → ℝ} {R₀ : ℝ} {x : Space} (hx : ‖x‖ ≤ R₀) :
    cutBall u (R₀ + 2) x = u x := by
  unfold cutBall
  rw [Set.indicator_of_mem (mem_ball_zero_iff.mpr (by linarith)), mul_one]

/-! ### 6b. P0: Integrierbarkeit der Produkte mit kompakten Testfunktionen -/

/-- L⁶-Funktion mal stetige kompakt getragene Funktion ist integrierbar
    (L⁶ ⊂ L² auf einer Kugel, dann L²·L²). -/
theorem integrable_memLp_six_mul_compact {u : Space → ℝ} {test : Space → ℝ}
    (hu : MemLp u 6 volume) (htc : Continuous test) (hts : HasCompactSupport test) :
    Integrable (fun x => u x * test x) := by
  obtain ⟨R, hR⟩ := exists_ball_of_compactSupport hts
  have hprod := integrable_mul_memLp_two (memLp_two_cut_ball u (R + 1) hu)
    (continuous_memLp_of_compact htc hts 2)
  refine hprod.congr (Filter.Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0:Space) (R + 1)
  · simp only [cutBall, Set.indicator_of_mem hx, mul_one]
  · have hz : test x = 0 := by
      by_contra hne
      have hmem : x ∈ tsupport test := by
        by_contra hn
        exact hne (image_eq_zero_of_notMem_tsupport hn)
      exact hx (mem_ball_zero_iff.mpr (by linarith [hR x hmem]))
    simp only [cutBall, Set.indicator_of_notMem hx, mul_zero, hz]

/-- P0 (Nachprüfung 11.12.2026): Für ein Segmentprofil und eine glatte kompakt getragene Testfunktion
    sind beide Integrale der schwachen Gradientenrelation echt integrierbar – es stehen keine totalisierten
    Nullen in der Relation. -/
theorem integrable_profile_weak_products (y : SegmentProfile) (i : Fin 3) {test : Space → ℝ}
    (ht : ContDiff ℝ ∞ test) (hts : HasCompactSupport test) :
    Integrable (fun x => y.y x * fderiv ℝ test x (Pi.single i (1:ℝ))) ∧
      Integrable (fun x => y.grad i x * test x) :=
  ⟨integrable_memLp_six_mul_compact y.yL6 (partial_cont ht i) (partial_hasCompactSupport hts i),
    integrable_mul_test (y.gradL2 i) ht.continuous hts⟩

/-! ### 7. Grenzübergang (S8) -/

/-- Summenregel für Integrale in Lambda-Form (Mathlib: `integral_add`; so gestellt, dass die Summanden
    durch Muster unifiziert werden). -/
theorem integral_add_lambda {f g : Space → ℝ} (hf : Integrable f) (hg : Integrable g) :
    ∫ x, (f x + g x) ∂volume = ∫ x, f x ∂volume + ∫ x, g x ∂volume := integral_add hf hg

/-- Grenzübergang für Lipschitz-stetige Faktoren. Für u ∈ L⁶, eine L-Lipschitz-stetige Funktion A und
    Gewichtsfunktionen wₙ mit ∫ wₙ² ≤ C, die auf dem Träger der Testfunktion φ verschwinden, ist
    (A(M_{κₙ}u) − A(u))·wₙ integrierbar, und die Integrale konvergieren gegen 0.
    Beweis: Abschneiden (u·1_B ∈ L²), L²-Konvergenz aus M1Moll, Young-Ungleichung mit Parameter. -/
theorem integrable_tendsto_integral_sub_mul_of_memLp_six {u : Space → ℝ} {A : ℝ → ℝ} {L : ℝ}
    {w : ℕ → Space → ℝ} {C : ℝ} (hu : MemLp u 6 volume)
    (hAc : Continuous A) (hA : ∀ s t, |A s - A t| ≤ L*|s - t|)
    (hC : 0 ≤ C) (hw : ∀ n, ∫ x, (w n x)^2 ∂volume ≤ C)
    (hwm : ∀ n, AEStronglyMeasurable (w n) volume) (hw2 : ∀ n, Integrable (fun x => (w n x)^2))
    {test : Space → ℝ} (hts : HasCompactSupport test)
    (hzero : ∀ n {x : Space}, x ∉ tsupport test → w n x = 0) :
    (∀ n, Integrable (fun x => (A (moll u ((kern n).normed volume) x) - A (u x)) * w n x))
      ∧ Tendsto (fun n => ∫ x, (A (moll u ((kern n).normed volume) x) - A (u x)) * w n x ∂volume)
          atTop (𝓝 0) := by
  have hu_ae : AEStronglyMeasurable u volume := hu.aestronglyMeasurable
  have hu_loc : LocallyIntegrable u volume := hu.locallyIntegrable (by norm_num)
  obtain ⟨R₀, hR₀⟩ := exists_ball_of_compactSupport hts
  have hcut : ∀ (n : ℕ) {x : Space}, x ∈ tsupport test →
      moll u ((kern n).normed volume) x = moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x :=
    fun n x hx => moll_eq_moll_cut hR₀ n hx
  have hcut2 : MemLp (cutBall u (R₀ + 2)) 2 volume := memLp_two_cut_ball u _ hu
  have hconv : Tendsto (fun n => ∫ x, (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
      - cutBall u (R₀ + 2) x)^2 ∂volume) atTop (𝓝 0) := tendsto_integral_sq_moll_sub hcut2
  have hPm : ∀ n, AEStronglyMeasurable
      (fun x => moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x - cutBall u (R₀ + 2) x) volume :=
    fun n => ((continuous_moll (kern_smooth n) (kern_compact n)
      (hcut2.locallyIntegrable (by norm_num))).aestronglyMeasurable).sub hcut2.aestronglyMeasurable
  have hP2 : ∀ n, Integrable (fun x => (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
      - cutBall u (R₀ + 2) x)^2) := fun n =>
    (memLp_two_iff_integrable_sq (hPm n)).mp ((memLp_two_moll n hcut2).sub hcut2)
  have hAn : ∀ n, AEStronglyMeasurable (fun x => A (moll u ((kern n).normed volume) x)) volume :=
    fun n => (hAc.comp (continuous_moll (kern_smooth n) (kern_compact n) hu_loc)).aestronglyMeasurable
  have hAu : AEStronglyMeasurable (fun x => A (u x)) volume := hAc.comp_aestronglyMeasurable hu_ae
  have hFm : ∀ n, AEStronglyMeasurable
      (fun x => (A (moll u ((kern n).normed volume) x) - A (u x)) * w n x) volume :=
    fun n => ((hAn n).sub hAu).mul (hwm n)
  -- punktweise Young-Abschätzung (auf dem Träger der Testfunktion: uₙ − u = M_{κₙ}(u·1_B) − u·1_B)
  have hpq : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∀ x : Space,
      2 * |(A (moll u ((kern n).normed volume) x) - A (u x)) * w n x|
        ≤ δ⁻¹ * (L^2) * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
            - cutBall u (R₀ + 2) x)^2 + δ * (1:ℝ) * (w n x)^2 := by
    intro n δ hδ x
    by_cases hx : x ∈ tsupport test
    · rw [hcut n hx, abs_mul]
      have hval : cutBall u (R₀ + 2) x = u x := cutBall_eq (hR₀ x hx)
      have hA' : |A (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x) - A (u x)|
          ≤ L * |moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x - cutBall u (R₀ + 2) x| := by
        conv_lhs => rw [← hval]
        exact hA _ _
      have h1 := two_mul_abs_le_sq_split
        (L * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x - cutBall u (R₀ + 2) x)) (w n x) δ hδ
      have h2 : |A (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x) - A (u x)|
          ≤ |L * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x - cutBall u (R₀ + 2) x)| := by
        rw [abs_mul]
        exact hA'.trans (mul_le_mul_of_nonneg_right (le_abs_self L) (abs_nonneg _))
      calc 2 * (|A (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x) - A (u x)| * |w n x|)
          ≤ 2 * (|L * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
              - cutBall u (R₀ + 2) x)| * |w n x|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by norm_num)
        _ ≤ δ⁻¹ * (L * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
              - cutBall u (R₀ + 2) x))^2 + δ * (w n x)^2 := h1
        _ = δ⁻¹ * (L^2) * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
              - cutBall u (R₀ + 2) x)^2 + δ * (1:ℝ) * (w n x)^2 := by ring
    · rw [hzero n hx]
      have h0 : δ⁻¹ * (L^2) * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
          - cutBall u (R₀ + 2) x)^2 + δ * (1:ℝ) * (0:ℝ)^2
          = δ⁻¹ * (L^2) * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
            - cutBall u (R₀ + 2) x)^2 := by ring
      rw [mul_zero, abs_zero, mul_zero, h0]
      exact mul_nonneg (mul_nonneg (inv_pos.mpr hδ).le (sq_nonneg L)) (sq_nonneg _)
  -- Integrierbarkeit über die Majorante (Fall δ = 1)
  have hint : ∀ n, Integrable (fun x => (A (moll u ((kern n).normed volume) x) - A (u x)) * w n x) := by
    intro n
    have hg : Integrable (fun x => ((1:ℝ)⁻¹ * (L^2) * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
        - cutBall u (R₀ + 2) x)^2 + (1:ℝ) * (w n x)^2)) := by
      rw [← Pi.add_def]
      exact ((hP2 n).const_mul ((1:ℝ)⁻¹ * L^2)).add ((hw2 n).const_mul (1:ℝ))
    refine integrable_of_abs_le (hFm n) hg (fun x => ?_)
    have h := hpq n 1 one_pos x
    have hg0 : 0 ≤ L^2 * (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
        - cutBall u (R₀ + 2) x)^2 + (w n x)^2 :=
      add_nonneg (mul_nonneg (sq_nonneg L) (sq_nonneg _)) (sq_nonneg _)
    norm_num at h ⊢
    linarith
  refine ⟨hint, tendsto_integral_zero_of_sq_split
    (E := fun n => ∫ x, (moll (cutBall u (R₀ + 2)) ((kern n).normed volume) x
      - cutBall u (R₀ + 2) x)^2 ∂volume)
    (c₁ := L^2) (c₂ := C) hconv (fun n => integral_nonneg fun x => sq_nonneg _) (sq_nonneg L) hC ?_⟩
  intro δ hδ n
  have hle := two_abs_integral_le_sq_split (hpq n δ hδ) (hFm n) (hP2 n) (hw2 n)
  rw [one_mul] at hle
  exact hle.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hw n) hδ.le) _)

/-- Grenzübergang für den Term w′(u)·(M_{κₙ}g − g)·φ mit g ∈ L²: Integrierbarkeit und Konvergenz gegen 0
    (Young-Ungleichung mit p = 4·(M_{κₙ}g − g), q = φ; Eₙ = ∫ (M_{κₙ}g − g)² → 0 aus M1Moll). -/
theorem integrable_tendsto_integral_lapseDeriv_mul_sub {u g : Space → ℝ} (hg : MemLp g 2 volume)
    (hu_ae : AEStronglyMeasurable u volume)
    {test : Space → ℝ} (htc : Continuous test) (hts : HasCompactSupport test) :
    (∀ n, Integrable (fun x => lapseMajorantDeriv (u x) *
        (moll g ((kern n).normed volume) x - g x) * test x))
      ∧ Tendsto (fun n => ∫ x, lapseMajorantDeriv (u x) *
          (moll g ((kern n).normed volume) x - g x) * test x ∂volume) atTop (𝓝 0) := by
  have htest2 : Integrable (fun x => (test x)^2) := integrable_sq_of_compact htc hts
  have hsubm : ∀ n, AEStronglyMeasurable
      (fun x => moll g ((kern n).normed volume) x - g x) volume :=
    fun n => (memLp_two_moll n hg).aestronglyMeasurable.sub hg.aestronglyMeasurable
  have hsub2 : ∀ n, Integrable (fun x => (moll g ((kern n).normed volume) x - g x)^2) := fun n =>
    (memLp_two_iff_integrable_sq (hsubm n)).mp ((memLp_two_moll n hg).sub hg)
  have hFm : ∀ n, AEStronglyMeasurable (fun x => lapseMajorantDeriv (u x) *
      (moll g ((kern n).normed volume) x - g x) * test x) volume := fun n =>
    ((continuous_lapseMajorantDeriv.comp_aestronglyMeasurable hu_ae).mul (hsubm n)).mul
      htc.aestronglyMeasurable
  have hpq : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∀ x : Space,
      2 * |lapseMajorantDeriv (u x) * (moll g ((kern n).normed volume) x - g x) * test x|
        ≤ δ⁻¹ * 16 * (moll g ((kern n).normed volume) x - g x)^2 + δ * (1:ℝ) * (test x)^2 := by
    intro n δ hδ x
    have h1 := two_mul_abs_le_sq_split
      (4 * (moll g ((kern n).normed volume) x - g x)) (test x) δ hδ
    have h2 : |lapseMajorantDeriv (u x) * (moll g ((kern n).normed volume) x - g x)|
        ≤ |4 * (moll g ((kern n).normed volume) x - g x)| := by
      rw [abs_mul, abs_mul]
      simpa using mul_le_mul_of_nonneg_right (lapseMajorantDeriv_abs_le (u x)) (abs_nonneg _)
    calc 2 * |lapseMajorantDeriv (u x) * (moll g ((kern n).normed volume) x - g x) * test x|
        = 2 * (|lapseMajorantDeriv (u x) * (moll g ((kern n).normed volume) x - g x)| * |test x|) := by
          rw [abs_mul]
      _ ≤ 2 * (|4 * (moll g ((kern n).normed volume) x - g x)| * |test x|) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (abs_nonneg _)) (by norm_num)
      _ ≤ δ⁻¹ * (4 * (moll g ((kern n).normed volume) x - g x))^2 + δ * (test x)^2 := h1
      _ = δ⁻¹ * 16 * (moll g ((kern n).normed volume) x - g x)^2 + δ * (1:ℝ) * (test x)^2 := by ring
  have hint : ∀ n, Integrable (fun x => lapseMajorantDeriv (u x) *
      (moll g ((kern n).normed volume) x - g x) * test x) := by
    intro n
    have hg' : Integrable (fun x => ((1:ℝ)⁻¹ * 16 * (moll g ((kern n).normed volume) x - g x)^2
        + (1:ℝ) * (test x)^2)) := by
      rw [← Pi.add_def]
      exact ((hsub2 n).const_mul ((1:ℝ)⁻¹ * 16)).add (htest2.const_mul (1:ℝ))
    refine integrable_of_abs_le (hFm n) hg' (fun x => ?_)
    have h := hpq n 1 one_pos x
    have hg0 : 0 ≤ 16 * (moll g ((kern n).normed volume) x - g x)^2 + (test x)^2 :=
      add_nonneg (by positivity) (sq_nonneg _)
    norm_num at h ⊢
    linarith
  refine ⟨hint, tendsto_integral_zero_of_sq_split
    (E := fun n => ∫ x, (moll g ((kern n).normed volume) x - g x)^2 ∂volume)
    (c₁ := 16) (c₂ := ∫ x, (test x)^2 ∂volume)
    (tendsto_integral_sq_moll_sub hg) (fun n => integral_nonneg fun x => sq_nonneg _) (by norm_num)
    (integral_nonneg fun x => sq_nonneg _) ?_⟩
  intro δ hδ n
  have hle := two_abs_integral_le_sq_split (hpq n δ hδ) (hFm n) (hsub2 n) htest2
  rw [one_mul] at hle
  exact hle

/-! ### 8. Hauptsatz: Kettenregel des Majoranten -/

/-- **(O2)** Kettenregel des Majoranten für Segmentprofile: Für y ∈ L⁶ mit schwachem Gradient g hat
    w(y) = lapseMajorant ∘ y den schwachen Gradient w′(y)·g. -/
theorem majorantChainRule : MajorantChainRule := by
  intro y i test ht hts
  have hu_ae : AEStronglyMeasurable y.y volume := y.yL6.aestronglyMeasurable
  have hψc : Continuous (partialD test i) := partial_cont ht i
  have hψs : HasCompactSupport (partialD test i) := partial_hasCompactSupport hts i
  have hψ2 : Integrable (fun x => (partialD test i x)^2) := integrable_sq_of_compact hψc hψs
  have hψ0 : ∀ (n : ℕ) {x : Space}, x ∉ tsupport test → partialD test i x = 0 := by
    intro n x hx
    show fderiv ℝ test x (Pi.single i 1) = 0
    rw [fderiv_eq_zero_of_notMem_tsupport hx]
    rfl
  have ht0 : ∀ (n : ℕ) {x : Space}, x ∉ tsupport test →
      moll (y.grad i) ((kern n).normed volume) x * test x = 0 := by
    intro n x hx
    simp [image_eq_zero_of_notMem_tsupport hx]
  -- (i) ∫ (w(uₙ) − w(u))·∂ᵢφ → 0
  obtain ⟨h1i, h1⟩ := integrable_tendsto_integral_sub_mul_of_memLp_six
    (u := y.y) (A := lapseMajorant) (L := 1) (w := fun _ => partialD test i)
    (C := ∫ x, (partialD test i x)^2 ∂volume) y.yL6
    continuous_lapseMajorant (fun s t => by simpa using abs_sub_lapseMajorant_le s t)
    (integral_nonneg fun x => sq_nonneg _) (fun n => le_refl _)
    (fun n => hψc.aestronglyMeasurable) (fun n => hψ2) hts hψ0
  have hA : Tendsto (fun n => ∫ x, lapseMajorant (moll y.y ((kern n).normed volume) x)
        * partialD test i x ∂volume) atTop
      (𝓝 (∫ x, lapseMajorant (y.y x) * partialD test i x ∂volume)) := by
    have hkey : ∀ n, ∫ x, lapseMajorant (moll y.y ((kern n).normed volume) x) * partialD test i x ∂volume
        = ∫ x, lapseMajorant (y.y x) * partialD test i x ∂volume
          + ∫ x, (lapseMajorant (moll y.y ((kern n).normed volume) x) - lapseMajorant (y.y x))
              * partialD test i x ∂volume := by
      intro n
      have hi1 : Integrable (fun x => lapseMajorant (y.y x) * partialD test i x) :=
        integrable_bounded_mul (fun x => lapseMajorant_abs_le_two _)
          (hψc.integrable_of_hasCompactSupport hψs) (continuous_lapseMajorant.comp_aestronglyMeasurable hu_ae)
      have hcongr : ∫ x, lapseMajorant (moll y.y ((kern n).normed volume) x) * partialD test i x ∂volume
          = ∫ x, (lapseMajorant (y.y x) * partialD test i x
              + (lapseMajorant (moll y.y ((kern n).normed volume) x) - lapseMajorant (y.y x))
                * partialD test i x) ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      rw [hcongr, integral_add hi1 (h1i n)]
    rw [funext hkey]
    simpa [add_zero] using
      (tendsto_const_nhds (x := ∫ x, lapseMajorant (y.y x) * partialD test i x ∂volume)).add h1
  -- (ii) ∫ w′(uₙ)·(M_{κₙ}gᵢ)·φ = ∫ w′(u)·gᵢ·φ + ∫ (w′(uₙ) − w′(u))·(M_{κₙ}gᵢ)·φ + ∫ w′(u)·(M_{κₙ}gᵢ − gᵢ)·φ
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
    (u := y.y) (A := lapseMajorantDeriv) (L := 4)
    (w := fun n x => moll (y.grad i) ((kern n).normed volume) x * test x)
    (C := M_t^2 * ∫ x, (y.grad i x)^2 ∂volume) y.yL6
    continuous_lapseMajorantDeriv (fun s t => by simpa using abs_sub_lapseMajorantDeriv_le s t)
    (mul_nonneg (sq_nonneg M_t) hGn) hwb
    (fun n => (memLp_two_moll n (y.gradL2 i)).aestronglyMeasurable.mul ht.continuous.aestronglyMeasurable)
    hw2 hts ht0
  have h2' : Tendsto (fun n => ∫ x, (lapseMajorantDeriv (moll y.y ((kern n).normed volume) x)
      - lapseMajorantDeriv (y.y x)) * (moll (y.grad i) ((kern n).normed volume) x * test x) ∂volume)
      atTop (𝓝 0) := h2
  have h2i' : ∀ n, Integrable (fun x => (lapseMajorantDeriv (moll y.y ((kern n).normed volume) x)
      - lapseMajorantDeriv (y.y x)) * (moll (y.grad i) ((kern n).normed volume) x * test x)) := h2i
  obtain ⟨h3i, h3⟩ := integrable_tendsto_integral_lapseDeriv_mul_sub (y.gradL2 i) hu_ae ht.continuous hts
  have hB : Tendsto (fun n => ∫ x, lapseMajorantDeriv (moll y.y ((kern n).normed volume) x)
      * moll (y.grad i) ((kern n).normed volume) x * test x ∂volume) atTop
      (𝓝 (∫ x, lapseMajorantDeriv (y.y x) * y.grad i x * test x ∂volume)) := by
    have hkey : ∀ n, ∫ x, lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) * moll (y.grad i) ((kern n).normed volume) x
        * test x ∂volume
        = ∫ x, lapseMajorantDeriv (y.y x) * y.grad i x * test x ∂volume
          + (∫ x, (lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) - lapseMajorantDeriv (y.y x))
              * (moll (y.grad i) ((kern n).normed volume) x * test x) ∂volume
            + ∫ x, lapseMajorantDeriv (y.y x) * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x)
                * test x ∂volume) := by
      intro n
      have hiB : Integrable (fun x => lapseMajorantDeriv (y.y x) * y.grad i x * test x) := by
        simpa only [mul_assoc] using
          integrable_bounded_mul (fun x => lapseMajorantDeriv_abs_le _)
            (integrable_mul_test (y.gradL2 i) ht.continuous hts)
            (continuous_lapseMajorantDeriv.comp_aestronglyMeasurable hu_ae)
      have hcongr : ∫ x, lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) * moll (y.grad i) ((kern n).normed volume) x
          * test x ∂volume
          = ∫ x, (lapseMajorantDeriv (y.y x) * y.grad i x * test x + ((lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) - lapseMajorantDeriv (y.y x))
              * (moll (y.grad i) ((kern n).normed volume) x * test x) + lapseMajorantDeriv (y.y x)
              * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x) * test x)) ∂volume :=
        integral_congr_ae (Eventually.of_forall fun x => by ring)
      have hiFH : Integrable (fun x => ((lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) - lapseMajorantDeriv (y.y x))
          * (moll (y.grad i) ((kern n).normed volume) x * test x) + lapseMajorantDeriv (y.y x) * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x)
          * test x)) := by
        rw [← Pi.add_def]
        exact (h2i' n).add (h3i n)
      have e1 : ∫ x, (lapseMajorantDeriv (y.y x) * y.grad i x * test x + ((lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) - lapseMajorantDeriv (y.y x))
          * (moll (y.grad i) ((kern n).normed volume) x * test x) + lapseMajorantDeriv (y.y x) * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x)
          * test x)) ∂volume
          = ∫ x, lapseMajorantDeriv (y.y x) * y.grad i x * test x ∂volume
            + ∫ x, ((lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) - lapseMajorantDeriv (y.y x))
                * (moll (y.grad i) ((kern n).normed volume) x * test x) + lapseMajorantDeriv (y.y x)
                * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x) * test x) ∂volume :=
        integral_add_lambda hiB hiFH
      have e2 : ∫ x, ((lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) - lapseMajorantDeriv (y.y x))
          * (moll (y.grad i) ((kern n).normed volume) x * test x) + lapseMajorantDeriv (y.y x) * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x)
          * test x) ∂volume
          = ∫ x, (lapseMajorantDeriv (moll y.y ((kern n).normed volume) x) - lapseMajorantDeriv (y.y x))
              * (moll (y.grad i) ((kern n).normed volume) x * test x) ∂volume
            + ∫ x, lapseMajorantDeriv (y.y x) * (moll (y.grad i) ((kern n).normed volume) x - y.grad i x)
                * test x ∂volume :=
        integral_add_lambda (h2i' n) (h3i n)
      rw [hcongr, e1, e2]
    rw [funext hkey]
    simpa [add_zero] using
      (tendsto_const_nhds
        (x := ∫ x, lapseMajorantDeriv (y.y x) * y.grad i x * test x ∂volume)).add (h2'.add h3)
  -- Schluss: partelle Integration der gemäßigten Profile und Grenzübergang
  have hIBP : ∀ n, ∫ x, lapseMajorant (moll y.y ((kern n).normed volume) x) * partialD test i x ∂volume
      = -(∫ x, lapseMajorantDeriv (moll y.y ((kern n).normed volume) x)
          * moll (y.grad i) ((kern n).normed volume) x * test x ∂volume) :=
    fun n => integral_lapse_moll_eq_neg y n i ht hts
  have hcongr : (fun n => -(∫ x, lapseMajorantDeriv (moll y.y ((kern n).normed volume) x)
      * moll (y.grad i) ((kern n).normed volume) x * test x ∂volume))
      =ᶠ[atTop] (fun n => ∫ x, lapseMajorant (moll y.y ((kern n).normed volume) x)
        * partialD test i x ∂volume) :=
    Eventually.of_forall fun n => (hIBP n).symm
  have heq := tendsto_nhds_unique hA (hB.neg.congr' hcongr)
  simp only [morreyGrad]
  exact heq

/-! ### 9. Zusammensetzung: T06 aus (O1) und (O2) -/

/-- T06 folgt aus der gemischten Morrey-Abschätzung (O1) und der hier bewiesenen Kettenregel (O2):
    Für jedes quartisch admittierte Profil ist die Würfelabschätzung für die Lapse-Funktion erfüllt
    (Konstante C = 36·√3·G/ℓ, Herleitung M1_T06_Morrey.md, Abschnitt 4). Die einzige verbleibende
    analytische Verpflichtung für T06 ist damit (O1). -/
theorem quartic_positive_infimum_of_morrey_mixed (p : Parameters) (hO1 : ∀ v g, MorreyMixed v g) :
    QuarticPositiveInfimumTarget p :=
  quartic_positive_infimum_of_obligations p hO1 majorantChainRule

end SSZ.M1

#print axioms SSZ.M1.abs_sub_lapseMajorant_le
#print axioms SSZ.M1.abs_sub_lapseMajorantDeriv_le
#print axioms SSZ.M1.integrable_bounded_mul
#print axioms SSZ.M1.integrable_mul_memLp_two
#print axioms SSZ.M1.integrable_mul_test
#print axioms SSZ.M1.integrable_of_abs_le
#print axioms SSZ.M1.exists_abs_bound_of_compactSupport
#print axioms SSZ.M1.exists_ball_of_compactSupport
#print axioms SSZ.M1.integrable_sq_mul_test
#print axioms SSZ.M1.two_mul_abs_le_sq_split
#print axioms SSZ.M1.two_abs_integral_le_sq_split
#print axioms SSZ.M1.tendsto_integral_zero_of_sq_split
#print axioms SSZ.M1.memLp_two_bounded_mul
#print axioms SSZ.M1.fderiv_eq_zero_of_notMem_tsupport
#print axioms SSZ.M1.partialD_lapseMajorant_comp
#print axioms SSZ.M1.differentiable_lapseMajorant_comp
#print axioms SSZ.M1.integral_mul_fderiv_eq_neg_of_sq
#print axioms SSZ.M1.kern_smooth
#print axioms SSZ.M1.kern_compact
#print axioms SSZ.M1.memLp_two_moll
#print axioms SSZ.M1.kern_rOut_le_one
#print axioms SSZ.M1.fderiv_moll_eq
#print axioms SSZ.M1.integral_lapse_moll_eq_neg
#print axioms SSZ.M1.memLp_two_cut_ball
#print axioms SSZ.M1.moll_eq_moll_cut
#print axioms SSZ.M1.cutBall_eq
#print axioms SSZ.M1.integral_add_lambda
#print axioms SSZ.M1.integrable_tendsto_integral_sub_mul_of_memLp_six
#print axioms SSZ.M1.integrable_tendsto_integral_lapseDeriv_mul_sub
#print axioms SSZ.M1.majorantChainRule
#print axioms SSZ.M1.quartic_positive_infimum_of_morrey_mixed
#print axioms SSZ.M1.integrable_memLp_six_mul_compact
#print axioms SSZ.M1.integrable_profile_weak_products
