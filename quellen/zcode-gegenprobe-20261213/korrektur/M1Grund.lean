import korrektur.SSZEnergyBridges

/-! Grundlagen der korrigierten Implementierung (Testklasse der glatten kompakt getragenen Funktionen):
    Abnahme M1-FOUNDATION. Übernahme und Fortführung von Codex' work/m1grund/M1Grund.lean
    (11.12.2026, SHA-256 e5e7e01d36dcb3d0…): bump_exists, partialD, partial_cont und classical_weak sind
    übernommen; der Kompilierfehler in Zeile 58 (Träger von `f * f` statt `fun x => f x * f x`) ist behoben.
    Neu gegenüber Codex' Stand: Fundamentalsatz der Variationsrechnung (Mathlib ae_eq_zero_of_integral_
    contDiff_smul_eq_zero, auf die Schreibweise des Projekts umgestellt), Eindeutigkeit des schwachen
    Gradienten fast überall, Negativkontrollen gegen falsche Gradientenzuweisungen, nichtleere Domänen
    mit echten Gradienten. Codex' Domänen (MatterWeak, SegmentWeak als Zusatzbedingung zur historischen
    Domäne) sind in der Korrekturfassung in den Profilstrukturen enthalten, da deren Feld `weak` nun die
    korrigierte Relation ist. Kein sorry, kein Axiom, keine Zusatzvoraussetzungen. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology

namespace SSZ.M1

/-! ### 0. Übernahme: Codex' Fassung der Relation ist definitionsgleich mit der produktiven -/

/-- Codex' Fassung der schwachen Gradientenrelation (wörtlich aus work/m1grund/M1Grund.lean übernommen). -/
def codexWeakGradient (f : Space → ℝ) (g : Fin 3 → Space → ℝ) : Prop :=
  ∀ (i : Fin 3) (test : Space → ℝ), ContDiff ℝ ∞ test → HasCompactSupport test →
    (∫ x, f x * fderiv ℝ test x (Pi.single i (1 : ℝ))) = -(∫ x, g i x * test x)

theorem codexWeakGradient_eq : codexWeakGradient = WeakGradient := rfl

/-! ### 1. Nichttriviale Testklasse -/

/-- Nichttriviale glatte Funktion mit kompaktem Träger (Übernahme: Codex, `bump_exists`). -/
theorem bump_exists : ∃ f : Space → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ f 0 = 1 := by
  obtain ⟨f, _, hs, hf, _, h1⟩ := exists_contDiff_tsupport_subset
    (n := ⊤) (x := (0 : Space)) (s := Set.univ) Filter.univ_mem
  exact ⟨f, hf, hs, h1⟩

/-- Jede *analytische* Funktion auf ℝ³ mit kompaktem Träger ist identisch 0 (Identitätssatz).
    Deshalb degenerierte die historische Testklasse zur Nullfunktion. -/
theorem analytic_compact_support_eq_zero {test : Space → ℝ} (hc : ContDiff ℝ ⊤ test)
    (hs : HasCompactSupport test) : ∀ x, test x = 0 := by
  have han : AnalyticOnNhd ℝ test univ := contDiff_omega_iff_analyticOnNhd.mp hc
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

/-- Die korrigierte Testklasse enthält eine Funktion, die nicht null ist und darum nicht analytisch sein kann. -/
theorem test_class_nontrivial :
    ∃ b : Space → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b 0 = 1 ∧ ¬ ContDiff ℝ ⊤ b := by
  obtain ⟨b, hb, hs, h1⟩ := bump_exists
  refine ⟨b, hb, hs, h1, fun han => ?_⟩
  have h := analytic_compact_support_eq_zero han hs 0
  linarith

/-- Produkt einer glatten kompakt getragenen Funktion mit der ersten Koordinate:
    glatt, kompakt getragen, partielle Ableitung am Ursprung gleich 1. -/
theorem test_with_partial_derivative :
    ∃ ψ : Space → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      fderiv ℝ ψ 0 (Pi.single 0 1) = 1 := by
  obtain ⟨b, hb, hs, h1⟩ := bump_exists
  have hb0 : HasFDerivAt b (fderiv ℝ b 0) 0 := ((hb.differentiable (by simp)) 0).hasFDerivAt
  have hcoord : HasFDerivAt (fun x : Space => x 0) (ContinuousLinearMap.proj (0 : Fin 3) : Space →L[ℝ] ℝ) 0 :=
    ((ContinuousLinearMap.proj (0 : Fin 3) : Space →L[ℝ] ℝ).hasFDerivAt).congr_of_eventuallyEq
      (f₁ := fun x : Space => x 0) (Filter.Eventually.of_forall (fun y => rfl))
  have hp : HasFDerivAt (fun x => b x * x 0)
      (b 0 • (ContinuousLinearMap.proj (0 : Fin 3) : Space →L[ℝ] ℝ) + (0 : Space) 0 • fderiv ℝ b 0) 0 :=
    (hb0.mul hcoord).congr_of_eventuallyEq (f₁ := fun x => b x * x 0)
      (Filter.Eventually.of_forall (fun y => rfl))
  have hcs : HasCompactSupport (fun x => b x * x 0) :=
    HasCompactSupport.intro' (hs.isCompact) (isClosed_tsupport b) (fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx]; ring)
  refine ⟨fun x => b x * x 0, hb.mul ((contDiff_apply ℝ ℝ (0 : Fin 3)).comp contDiff_id), hcs, ?_⟩
  rw [hp.fderiv]
  simp [h1]

/-! ### 2. Klassischer Gradient: Glättung und Integration durch Teile (Übernahme: Codex) -/

/-- Partielle Ableitung als Funktion. -/
def partialD (f : Space → ℝ) (i : Fin 3) (x : Space) : ℝ := fderiv ℝ f x (Pi.single i 1)

theorem partial_cont {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    Continuous (partialD f i) :=
  (hf.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)

/-- Außerhalb des Trägers verschwindet die klassische partielle Ableitung. -/
theorem partial_hasCompactSupport {f : Space → ℝ} (hs : HasCompactSupport f) (i : Fin 3) : HasCompactSupport (partialD f i) := by
  refine HasCompactSupport.intro' (K := tsupport f) (hs.isCompact) (isClosed_tsupport f) ?_
  intro x hx
  have hz : f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
    have hopen : (tsupport f)ᶜ ∈ 𝓝 x :=
      (isOpen_compl_iff.mpr (isClosed_tsupport f)).mem_nhds hx
    filter_upwards [hopen] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  have h0 : HasFDerivAt f (0 : Space →L[ℝ] ℝ) x := ((hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq (f₁ := f) hz)
  simp only [partialD, h0.fderiv, zero_apply]

/-- Der klassische Gradient einer glatten Funktion erfüllt die schwache Relation (Integration durch Teile). -/
theorem classical_weak {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) :
    WeakGradient f (partialD f) := by
  intro i t ht hts
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact ((partial_cont hf i).mul ht.continuous).integrable_of_hasCompactSupport hts.mul_left
  · exact (hf.continuous.mul (partial_cont ht i)).integrable_of_hasCompactSupport
      (hts.fderiv_apply ℝ (Pi.single i 1)).mul_left
  · exact (hf.continuous.mul ht.continuous).integrable_of_hasCompactSupport hts.mul_left
  · exact fun x _ => hf.differentiable (by simp) x
  · exact fun x _ => ht.differentiable (by simp) x

/-! ### 3. Glatte kompakt getragene Profile sind zulässige Profile -/

/-- Glatte kompakt getragene Funktionen liegen in jedem L^p (Mathlib: Continuous.memLp_of_hasCompactSupport). -/
theorem continuous_memLp_of_compact {f : Space → ℝ} (hc : Continuous f) (hs : HasCompactSupport f)
    (p : ENNReal) : MemLp f p volume := hc.memLp_of_hasCompactSupport hs

/-- Ein glattes kompakt getragenes Profil mit seinem klassischen Gradienten. -/
def smoothRealProfile (f : Space → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) : RealProfile where
  f := f
  grad := partialD f
  fL2 := continuous_memLp_of_compact hf.continuous hs 2
  gradL2 i := continuous_memLp_of_compact (partial_cont hf i) (partial_hasCompactSupport hs i) 2
  weak := classical_weak hf

/-! ### 4. Fundamentalsatz der Variationsrechnung und Eindeutigkeit des schwachen Gradienten -/

/-- Produkt einer lokal integrierbaren Funktion mit einer stetigen kompakt getragenen Funktion
    ist integrierbar; für lokal integrierbare Gradienten sind die Integrale in `WeakGradient`
    also echte Integrale und keine totalisierten Nullen. -/
theorem integrable_mul_of_locallyIntegrable {u : Space → ℝ} (hu : LocallyIntegrable u volume)
    {test : Space → ℝ} (ht : Continuous test) (hs : HasCompactSupport test) :
    Integrable (fun x => u x * test x) := by
  have h1 : IntegrableOn (fun x => u x * test x) (tsupport test) volume :=
    (hu.integrableOn_isCompact hs.isCompact).mul_continuousOn ht.continuousOn hs.isCompact
  have h2 : IntegrableOn (fun x => u x * test x) (tsupport test)ᶜ volume :=
    (integrableOn_zero : IntegrableOn (0 : Space → ℝ) (tsupport test)ᶜ volume).congr_fun
      (fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx])
      ((isClosed_tsupport test).measurableSet.compl)
  have h3 := h1.union h2
  rwa [Set.union_compl_self, integrableOn_univ] at h3

/-- Fundamentalsatz der Variationsrechnung: Verschwindet `∫ u · test` für alle glatten kompakt
    getragenen Testfunktionen, so ist die lokal integrierbare Funktion `u` fast überall 0.
    Mathlib beweist den Satz für endlichdimensionale reelle Vektorräume
    (`ae_eq_zero_of_integral_contDiff_smul_eq_zero`); hier nur auf die Schreibweise des Projekts
    (`u * test` statt `test • u`) umgestellt. Die Testklasse legt also lokal integrierbare
    Funktionen fast überall fest. -/
theorem ae_eq_zero_of_forall_integral_mul_eq_zero {u : Space → ℝ} (hu : LocallyIntegrable u volume)
    (h0 : ∀ test : Space → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      ∫ x, u x * test x = 0) : ∀ᵐ x ∂volume, u x = 0 :=
  ae_eq_zero_of_integral_contDiff_smul_eq_zero hu
    (fun g hg hgs => by simpa only [smul_eq_mul, mul_comm] using h0 g hg hgs)

/-- Version für zwei Funktionen: gleiche Integrale gegen alle Testfunktionen bedeuten
    fast überall gleiche Funktionen. -/
theorem ae_eq_of_forall_integral_mul_eq {u v : Space → ℝ} (hu : LocallyIntegrable u volume)
    (hv : LocallyIntegrable v volume)
    (h : ∀ test : Space → ℝ, ContDiff ℝ ∞ test → HasCompactSupport test →
      ∫ x, u x * test x = ∫ x, v x * test x) : ∀ᵐ x ∂volume, u x = v x :=
  ae_eq_of_integral_contDiff_smul_eq hu hv
    (fun g hg hgs => by simpa only [smul_eq_mul, mul_comm] using h g hg hgs)

/-- EINDEUTIGKEIT. Ein Feld hat höchstens einen lokal integrierbaren schwachen Gradienten.
    Das schließt falsche Gradientenzuweisungen aus: Sobald ein Kandidat die Relation erfüllt,
    ist jeder andere lokal integrierbare Kandidat fast überall gleich. -/
theorem weakGradient_unique {f : Space → ℝ} {g h : Fin 3 → Space → ℝ}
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
  filter_upwards [ae_eq_zero_of_forall_integral_mul_eq_zero ((hg i).sub (hh i)) key] with x hx
  simp only [Pi.sub_apply] at hx
  linarith

/-- Die Relation hängt vom Gradienten nur über seine fast überall-Klasse ab
    (Bochner-Integrale sind fast überall invariant; keine Zusatzvoraussetzung). -/
theorem weakGradient_congr_ae {f : Space → ℝ} {g g' : Fin 3 → Space → ℝ} (h : WeakGradient f g)
    (hae : ∀ i, g i =ᵐ[volume] g' i) : WeakGradient f g' := by
  intro i test ht hts
  have e := h i test ht hts
  have e2 : (fun x => g i x * test x) =ᵐ[volume] (fun x => g' i x * test x) :=
    (hae i).mul (Filter.EventuallyEq.rfl)
  rw [← integral_congr_ae e2, ← e]

/-- Partielle Ableitung einer Konstanten. -/
theorem partialD_const (c : ℝ) (i : Fin 3) : partialD (fun _ : Space => c) i = fun _ => 0 := by
  funext x
  simp [partialD]

/-- NEGATIVKONTROLLE (allgemein): Zu einem konstanten Feld ist der lokal integrierbare
    schwache Gradient fast überall 0. -/
theorem weakGradient_of_const {c : ℝ} {g : Fin 3 → Space → ℝ}
    (hg : ∀ i, LocallyIntegrable (g i) volume) (h : WeakGradient (fun _ => c) g) :
    ∀ i, ∀ᵐ x ∂volume, g i x = 0 := by
  intro i
  have hz : ∀ j, LocallyIntegrable (partialD (fun _ : Space => c) j) volume := by
    intro j
    rw [partialD_const]
    exact locallyIntegrable_zero
  have hcl : WeakGradient (fun _ => c) (partialD (fun _ : Space => c)) :=
    classical_weak (by simpa using contDiff_const)
  have h0 := weakGradient_unique hz hg hcl h i
  filter_upwards [h0] with x hx
  rw [partialD_const] at hx
  exact hx.symm

/-- In der Profilstruktur ist der Gradient durch das Feld fast überall eindeutig festgelegt. -/
theorem realProfile_grad_unique {u v : RealProfile} (h : u.f = v.f) (i : Fin 3) :
    ∀ᵐ x ∂volume, u.grad i x = v.grad i x :=
  weakGradient_unique (fun j => (u.gradL2 j).locallyIntegrable (by norm_num))
    (fun j => (v.gradL2 j).locallyIntegrable (by norm_num)) (by rw [← h]; exact u.weak) v.weak i

theorem segmentProfile_grad_unique {u v : SegmentProfile} (h : u.y = v.y) (i : Fin 3) :
    ∀ᵐ x ∂volume, u.grad i x = v.grad i x :=
  weakGradient_unique (fun j => (u.gradL2 j).locallyIntegrable (by norm_num))
    (fun j => (v.gradL2 j).locallyIntegrable (by norm_num)) (by rw [← h]; exact u.weak) v.weak i

/-- Übernahme (Codex, `integral_square_pos`), Kompilierfehler in Zeile 58 behoben:
    `HasCompactSupport (f * f)` war nicht zur lambda-Form passend. -/
theorem integral_square_pos {f : Space → ℝ} (hf : Continuous f) (hs : HasCompactSupport f)
    (h1 : f 0 = 1) : 0 < ∫ x, f x ^ 2 := by
  have hc2 : HasCompactSupport (fun x => f x ^ 2) := by
    rw [funext (fun x => pow_two (f x))]
    exact hs.mul_right (f' := f)
  exact integral_pos_of_integrable_nonneg_nonzero (x := 0) (hf.pow 2)
    ((hf.pow 2).integrable_of_hasCompactSupport hc2) (fun x => sq_nonneg _) (by simp [h1])

/-- NEGATIVKONTROLLE (konkret, ohne Integrierbarkeitsvoraussetzung): In der korrigierten
    Implementierung wird die falsche Zuweisung "Feld 0 hat Gradient b" für jede nichttriviale
    glatte kompakt getragene Funktion b abgelehnt. -/
theorem zero_gradient_rejected {b : Space → ℝ} (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b)
    (h1 : b 0 = 1) : ¬ WeakGradient (fun _ => 0) (fun _ => b) := by
  intro h
  have eq := h 0 b hb hs
  have pos := integral_square_pos hb.continuous hs h1
  simp only [zero_mul, integral_zero, ← pow_two] at eq
  linarith

/-- Kein Profil der korrigierten Sobolev-Domäne hat das Feld 0 und einen falschen Gradienten. -/
theorem no_profile_with_false_gradient {b : Space → ℝ} (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (h1 : b 0 = 1) :
    ¬ ∃ u : RealProfile, u.f = (fun _ => 0) ∧ u.grad = fun _ => b := by
  rintro ⟨u, huf, hug⟩
  apply zero_gradient_rejected hb hs h1
  have hw := u.weak
  rw [huf, hug] at hw
  exact hw

/-! ### 5. Nichtleere Domänen mit echten Gradienten -/

/-- Stetigkeit des Potentials auf `[0, ∞)` (Beweis übernommen aus dem historischen Modul
    B01_profil_kollaps.lean, SHA-256 7fb6fc9bef987290…; dort noch von der Testklasse unabhängig). -/
theorem potential_cont_on_nonneg (p : Parameters) : ContinuousOn (potential p) (Ici 0) := by
  have hb : (0:ℝ) < p.b := p.bPos
  unfold potential SSZPaper.saturatingPotential
  have hlog : ContinuousOn (fun u => Real.log (1 + p.b * u)) (Ici 0) :=
    ContinuousOn.log (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun u hu => by
        simp only [Set.mem_Ici] at hu
        have hbu : (0:ℝ) ≤ p.b * u := mul_nonneg hb.le hu
        have hpos : (0:ℝ) < 1 + p.b * u := by linarith
        exact ne_of_gt hpos)
  exact (ContinuousOn.const_mul continuousOn_id (p.m ^ 2 - p.lam)).add
    (ContinuousOn.const_mul hlog (p.lam / p.b))

/-- Integrierbarkeit des Potentials aus der punktuellen Schranke `potential ≤ m² · d`
    (Brücke `concrete_potential_upper`) für stetige, nichtnegative, integrierbare Dichten. -/
theorem potential_integrable_of_bounded (p : Parameters) {g : Space → ℝ} (hg : Continuous g)
    (h0 : ∀ x, 0 ≤ g x) (hgi : Integrable g) : Integrable (fun x => potential p (g x)) := by
  have hc : Continuous (fun x => potential p (g x)) := by
    have h : ContinuousOn (fun x => potential p (g x)) univ :=
      (potential_cont_on_nonneg p).comp hg.continuousOn (fun x _ => h0 x)
    exact continuousOn_univ.mp h
  refine Integrable.mono' (Integrable.const_mul hgi (p.m ^ 2)) hc.measurable.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  have hn := concrete_potential_nonnegative p (g x) (h0 x)
  simp only [Real.norm_eq_abs, abs_of_nonneg hn]
  exact concrete_potential_upper p (g x) (h0 x)

/-- Integrierbarkeit des Quadrats einer stetigen kompakt getragenen Funktion. -/
theorem integrable_sq_of_compact {f : Space → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    Integrable (fun x => f x ^ 2) := by
  have hc2 : HasCompactSupport (fun x => f x ^ 2) := by
    rw [funext (fun x => pow_two (f x))]
    exact hs.mul_right (f' := f)
  exact (hf.pow 2).integrable_of_hasCompactSupport hc2

/-- Das triviale Profil: Feld und Gradient null, klassischer Gradient = schwacher Gradient. -/
def zeroProfile : RealProfile where
  f := fun _ => 0
  grad := fun _ _ => 0
  fL2 := MemLp.zero
  gradL2 := fun _ => MemLp.zero
  weak := by
    have h : WeakGradient (fun _ => (0 : ℝ)) (partialD (fun _ => (0 : ℝ))) :=
      classical_weak (by simpa using contDiff_const)
    have he : partialD (fun _ : Space => (0 : ℝ)) = fun _ _ => 0 := by
      funext i x
      simp [partialD_const]
    rw [he] at h
    exact h

/-- Ein glattes kompakt getragenes Materieprofil: reeller Teil `b` mit seinem klassischen
    Gradienten, imaginärer Teil 0. -/
def bumpMatter (b : Space → ℝ) (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) : MatterProfile :=
  ⟨smoothRealProfile b hb hs, zeroProfile⟩

theorem bumpMatter_density (b : Space → ℝ) (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) :
    density (bumpMatter b hb hs) = fun x => b x ^ 2 := by
  funext x
  simp [bumpMatter, smoothRealProfile, zeroProfile, density]

theorem bumpMatter_gradientSq (b : Space → ℝ) (hb : ContDiff ℝ ∞ b) (hs : HasCompactSupport b) :
    matterGradientSq (bumpMatter b hb hs) = fun x => ∑ i, (partialD b i x) ^ 2 := by
  funext x
  simp [matterGradientSq, bumpMatter, smoothRealProfile, zeroProfile]

/-- Zulässigkeit (FlatAdmissible) eines glatten kompakt getragenen Materieprofils. -/
theorem flatAdmissible_bump (p : Parameters) (b : Space → ℝ) (hb : ContDiff ℝ ∞ b)
    (hs : HasCompactSupport b) (hpos : 0 < ∫ x, b x ^ 2) : FlatAdmissible p (bumpMatter b hb hs) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normSq, bumpMatter_density]
    exact hpos
  · rw [bumpMatter_density]
    exact integrable_sq_of_compact hb.continuous hs
  · rw [bumpMatter_gradientSq]
    simp only [← Finset.sum_apply]
    exact integrable_finsetSum' Finset.univ (fun i _ => integrable_sq_of_compact (partial_cont hb i)
      (partial_hasCompactSupport hs i))
  · refine potential_integrable_of_bounded p ?_ ?_ ?_
    · rw [bumpMatter_density]
      exact hb.continuous.pow 2
    · intro x
      rw [bumpMatter_density]
      exact sq_nonneg _
    · rw [bumpMatter_density]
      exact integrable_sq_of_compact hb.continuous hs

/-- Die flache Domäne ist nicht leer (mit einem echten, nichttrivialen Profil). -/
theorem nonempty_flatDomain (p : Parameters) : Nonempty (FlatDomain p) := by
  obtain ⟨b, hb, hs, h1⟩ := bump_exists
  exact ⟨⟨bumpMatter b hb hs,
    flatAdmissible_bump p b hb hs (integral_square_pos hb.continuous hs h1)⟩⟩

/-- Die Gravitationsdomäne ist nicht leer: flaches Profil mit Vakuum-Segment. -/
theorem nonempty_gravityDomain (p : Parameters) : Nonempty (GravityDomain p) := by
  obtain ⟨f⟩ := nonempty_flatDomain p
  exact ⟨(f.1, vacuum), vacuum_gravity_admissible p f⟩

/-- Die Kappungsdomäne ist für jede Kappe `cap ≥ 0` nicht leer. -/
theorem nonempty_capDomain (p : Parameters) (cap : ℝ) (hc : 0 ≤ cap) :
    Nonempty (CapDomain p cap) := by
  obtain ⟨f⟩ := nonempty_flatDomain p
  exact ⟨flatToCap p cap hc f⟩

/-- Die quartische Domäne ist nicht leer. -/
theorem nonempty_quarticDomain (p : Parameters) : Nonempty (QuarticDomain p) := by
  obtain ⟨f⟩ := nonempty_flatDomain p
  exact ⟨flatToQuartic p f⟩

/-! ### 6. Folgen für die Funktionale: Nichtleerheit ist in der korrigierten Domäne bewiesen -/

theorem matterV_nonnegative (p : Parameters) (f : MatterProfile) : 0 ≤ matterV p f :=
  integral_nonneg fun x => concrete_potential_nonnegative p _ (density_nonnegative f x)

/-- Positive flache Energie für positive Ladung (ohne Zusatzvoraussetzung). -/
theorem flat_energy_strict_positive (p : Parameters) (Q : ℝ) (hQ : 0 < Q) (f : FlatDomain p) :
    0 < flatFunctional p Q f := by
  have hN := f.2.1
  have hK : 0 < Q^2/(4*normSq f.1) := by positivity
  unfold flatFunctional flatEnergy
  linarith [matterT_nonnegative f.1, matterV_nonnegative p f.1]

/-- Infimumzeuge für die flache Energie; die früher stets vorausgesetzte Nichtleerheit
    ist jetzt bewiesen. -/
theorem flat_infimum (p : Parameters) (Q : ℝ) :
    ∃ e ≥ mstar p*Q, SSZPaper.InfimumWitness (flatFunctional p Q) e :=
  flat_infimum_lower p Q (nonempty_flatDomain p)

/-- Infimumzeuge für die gekappte Energie; die Nichtleerheit ist bewiesen. -/
theorem capped_infimum (p : Parameters) (cap Q : ℝ) (hc : 0 ≤ cap) :
    ∃ e ≥ mstar p*Real.exp (-cap)*Q, SSZPaper.InfimumWitness (capFunctional p cap Q) e :=
  capped_infimum_lower p cap Q (nonempty_capDomain p cap hc)

end SSZ.M1

#print axioms SSZ.M1.codexWeakGradient_eq
#print axioms SSZ.M1.bump_exists
#print axioms SSZ.M1.analytic_compact_support_eq_zero
#print axioms SSZ.M1.test_class_nontrivial
#print axioms SSZ.M1.test_with_partial_derivative
#print axioms SSZ.M1.classical_weak
#print axioms SSZ.M1.integrable_mul_of_locallyIntegrable
#print axioms SSZ.M1.ae_eq_zero_of_forall_integral_mul_eq_zero
#print axioms SSZ.M1.ae_eq_of_forall_integral_mul_eq
#print axioms SSZ.M1.weakGradient_unique
#print axioms SSZ.M1.weakGradient_congr_ae
#print axioms SSZ.M1.partialD_const
#print axioms SSZ.M1.weakGradient_of_const
#print axioms SSZ.M1.realProfile_grad_unique
#print axioms SSZ.M1.segmentProfile_grad_unique
#print axioms SSZ.M1.integral_square_pos
#print axioms SSZ.M1.zero_gradient_rejected
#print axioms SSZ.M1.no_profile_with_false_gradient
#print axioms SSZ.M1.potential_cont_on_nonneg
#print axioms SSZ.M1.potential_integrable_of_bounded
#print axioms SSZ.M1.integrable_sq_of_compact
#print axioms SSZ.M1.flatAdmissible_bump
#print axioms SSZ.M1.nonempty_flatDomain
#print axioms SSZ.M1.nonempty_gravityDomain
#print axioms SSZ.M1.nonempty_capDomain
#print axioms SSZ.M1.nonempty_quarticDomain
#print axioms SSZ.M1.matterV_nonnegative
#print axioms SSZ.M1.flat_energy_strict_positive
#print axioms SSZ.M1.flat_infimum
#print axioms SSZ.M1.capped_infimum
