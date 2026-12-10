import SSZPaperAll

/-! T03 Beweisversuch 3 (Kategorie a, neuer Teilbeweis), Teil 1:
    Die eindimensionale Kernstufe auf dem Weg zu einem expliziten,
    schwach differenzierbaren Profil (Engpass fuer `Nonempty (FlatDomain p)`
    und damit fuer die Nichtleerheit von `CapDomain`):

      (Hilf)  Ableitung verschwindet außerhalb des abgeschlossenen Trägers;
      (L00)   stetig + kompakten Träger => integrabel;
      (L0)    ∫ h' = 0 ueber ganz ℝ (h' stetig, kompakten Trägers);
      (L1)    partielle Integration im Lebesgue-Sinn:
              ∫ φ·u' = -∫ φ'·u für glatte kompakt getragene u;
      (Konkret) φ := Mathlib-Bumpfunktion (glatt, kompakten Trägers),
                φ' := deriv φ, samt Stetigkeit und kompaktem Träger.

    Kein axiom, kein sorry, keine Zusatzvoraussetzungen. -/

set_option autoImplicit false

noncomputable section

namespace T03Profil

open MeasureTheory Set Filter
open scoped Topology

/- Membership in `Function.support` ist definitionsgleich `f x ≠ 0`. -/
theorem mem_support_eq {f : ℝ → ℝ} {x : ℝ} :
    x ∈ Function.support f ↔ f x ≠ 0 := Iff.rfl

/-! ### Hilfslemma: Ableitung außerhalb des abgeschlossenen Trägers -/

theorem deriv_eq_zero_outside_tsupport (f f' : ℝ → ℝ)
    (hf : ∀ x, HasDerivAt f (f' x) x) :
    ∀ x, x ∉ tsupport f → f' x = 0 := by
  intro x hx
  have hopen : (tsupport f)ᶜ ∈ 𝓝 x :=
    (isOpen_compl_iff.mpr (isClosed_tsupport f)).mem_nhds hx
  have hzero : f =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
    filter_upwards [hopen] with y hy
    by_contra hne
    exact absurd (image_eq_zero_of_notMem_tsupport hy) hne
  rw [← (hf x).deriv, hzero.deriv_eq]
  simp

/-! ### L00: stetig mit kompaktem Träger ist integrabel -/

theorem integrable_of_continuous_hasCompactSupport (f : ℝ → ℝ)
    (hc : Continuous f) (hcs : HasCompactSupport f) : Integrable f volume :=
  hc.integrable_of_hasCompactSupport hcs

/-! ### L0: Integral der Ableitung ueber ganz ℝ -/

theorem integral_deriv_eq_zero_of_hasCompactSupport
    (h h' : ℝ → ℝ) (hd : ∀ x, HasDerivAt h (h' x) x)
    (hc : Continuous h') (hcs : HasCompactSupport h) :
    ∫ x, h' x = 0 := by
  have hz := deriv_eq_zero_outside_tsupport h h' hd
  have hI : IsCompact (tsupport h) := HasCompactSupport.isCompact hcs
  -- h' verschwindet außerhalb des abgeschlossenen Trägers von h,
  -- also hat h' kompakten Träger.
  have hcs' : HasCompactSupport h' :=
    HasCompactSupport.intro' hI (isClosed_tsupport h) (fun x hx => hz x hx)
  have hint : Integrable h' volume :=
    integrable_of_continuous_hasCompactSupport h' hc hcs'
  obtain ⟨U, hU⟩ := hI.bddAbove
  obtain ⟨L, hL⟩ := hI.bddBelow
  have hmemL : ∀ x ∈ tsupport h, L ≤ x := fun x hx => hL hx
  have hmemU : ∀ x ∈ tsupport h, x ≤ U := fun x hx => hU hx
  -- Randwerte von h: a und b liegen außerhalb des abgeschlossenen Trägers.
  have hza : h (L - 1) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hmem => by linarith [hmemL _ hmem])
  have hzb : h (max U L + 1) = 0 :=
    image_eq_zero_of_notMem_tsupport (fun hmem => by
      linarith [hmemL _ hmem, hmemU _ hmem, le_max_left L U])
  have hout : ∀ x, x < L - 1 ∨ max U L + 1 < x → h' x = 0 := by
    rintro x (hx | hx)
    · exact hz x (fun hmem => by linarith [hmemL _ hmem])
    · exact hz x (fun hmem => by linarith [hmemU _ hmem])
  -- Zerlegung: ℝ = Icc (L-1) (max U L + 1) ⊔ Komplement.
  rw [← MeasureTheory.setIntegral_univ]
  rw [MeasureTheory.integral_add_compl (by simp) hint]
  have hcomp : (Icc (L - 1) (max U L + 1))ᶜ = Iio (L - 1) ∪ Ioi (max U L + 1) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ioi,
      Set.mem_union, not_and_or, not_lt]
    tauto
  rw [hcomp, MeasureTheory.setIntegral_union
    (show Disjoint (Iio (L - 1)) (Ioi (max U L + 1)) from by
      intro x h1 h2
      linarith)
    (by simp) hint.integrableOn hint.integrableOn,
    MeasureTheory.setIntegral_congr_ae (by simp)
      (Filter.Eventually.of_forall (fun x hx => hout x (Or.inl hx))),
    MeasureTheory.setIntegral_congr_ae (by simp)
      (Filter.Eventually.of_forall (fun x hx => hout x (Or.inr hx)))]
  simp only [integral_const, zero_add, add_zero]
  -- Der Icc-Anteil als Intervallintegral: h b - h a = 0.
  have hab : L - 1 < max U L + 1 := by linarith [le_max_left L U]
  have hset : Ioc (L - 1) (max U L + 1) ∪ {L - 1} =
      Icc (L - 1) (max U L + 1) := by
    ext x
    simp only [Set.mem_union, Set.mem_Ioc, Set.mem_singleton_iff, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | h1)
      · exact ⟨h1.le, h2⟩
      · exact ⟨by linarith, h2⟩
    · rintro ⟨h1, h2⟩
      rcases eq_or_lt_of_le h1 with heq | hlt
      · exact Or.inr heq
      · exact Or.inl ⟨hlt, h2⟩
  have hdisj : Disjoint (Ioc (L - 1) (max U L + 1)) {L - 1} := by
    intro x hx ha
    rw [ha] at hx
    exact absurd hx.1 (lt_irrefl x)
  have hintIcc : ∫ x in Icc (L - 1) (max U L + 1), h' x =
      ∫ x in Ioc (L - 1) (max U L + 1), h' x := by
    rw [← hset, MeasureTheory.setIntegral_union hdisj (by simp)
      hint.integrableOn hint.integrableOn,
      MeasureTheory.setIntegral_measure_zero h' (measure_singleton _), zero_add]
  rw [hintIcc, ← intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
      hc.intervalIntegrable, hza, hzb]
  simp only [sub_zero, integral_const, zero_add, add_zero]

/-! ### L1: Partielle Integration im Lebesgue-Sinn -/

theorem integral_mul_deriv_eq_neg
    (φ φ' u u' : ℝ → ℝ)
    (hφ : ∀ x, HasDerivAt φ (φ' x) x) (hcφ' : Continuous φ')
    (hu : ∀ x, HasDerivAt u (u' x) x) (hcu : Continuous u')
    (hcsu : HasCompactSupport u) :
    ∫ x, φ x * u' x = -(∫ x, φ' x * u x) := by
  have hcφ : Continuous φ := continuous_iff_continuousAt.mpr
    (fun x => (hφ x).continuousAt)
  -- h := φ·u ist überall differenzierbar, h' stetig mit kompaktem Träger.
  have hd : ∀ x, HasDerivAt (fun y => φ y * u y)
      (φ' x * u x + φ x * u' x) x := fun x => (hφ x).mul (hu x)
  have hc : Continuous (fun y => φ' y * u y + φ y * u' y) :=
    (hcφ'.mul hcu).add (hcφ.mul hcu)
  have huTsupp : IsCompact (tsupport u) := HasCompactSupport.isCompact hcsu
  have hcs : HasCompactSupport (fun y => φ y * u y) :=
    HasCompactSupport.intro' huTsupp (isClosed_tsupport u) (fun x hmem => by
      have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hmem
      simp [hu0])
  have h0 := integral_deriv_eq_zero_of_hasCompactSupport
    (fun y => φ y * u y) (fun y => φ' y * u y + φ y * u' y) hd hc hcs
  have h1 : Integrable (fun y => φ' y * u y) := by
    apply integrable_of_continuous_hasCompactSupport _ (hcφ'.mul hcu)
    exact HasCompactSupport.intro' huTsupp (isClosed_tsupport u)
      (fun x hmem => by
        have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hmem
        simp [hu0])
  have h2 : Integrable (fun y => φ y * u' y) := by
    apply integrable_of_continuous_hasCompactSupport _ (hcφ.mul hcu)
    exact HasCompactSupport.intro' huTsupp (isClosed_tsupport u)
      (fun x hmem => by
        have hu0 : u' x = 0 :=
          deriv_eq_zero_outside_tsupport u u' hu x hmem
        simp [hu0])
  rw [integral_add h1 h2] at h0
  linarith

/-! ### Konkretes Profil: Mathlib-Bumpfunktion -/

def bumpF : ContDiffBump (0 : ℝ) := ⟨2, 4, by norm_num, by norm_num⟩

def phi : ℝ → ℝ := bumpF

def dphi : ℝ → ℝ := fun x => deriv phi x

theorem phi_contDiff : ContDiff ℝ ⊤ phi := bumpF.contDiff

theorem phi_hasCompactSupport : HasCompactSupport phi :=
  ContDiffBump.hasCompactSupport bumpF

theorem dphi_hasDerivAt : ∀ x, HasDerivAt phi (dphi x) x := fun x =>
  phi_contDiff.differentiable le_top |>.differentiableHasDerivAt x

theorem dphi_continuous : Continuous dphi :=
  (phi_contDiff.deriv le_top).continuous

/-- Die konkrete 1D-Identität für das Bump-Profil: für jede glatte,
    kompakten Trägers getragene Funktion u gilt
    ∫ φ·u' = -∫ (deriv φ)·u. -/
theorem ibp_phi (u u' : ℝ → ℝ)
    (hu : ∀ x, HasDerivAt u (u' x) x) (hcu : Continuous u')
    (hcs : HasCompactSupport u) :
    ∫ x, phi x * u' x = -(∫ x, dphi x * u x) :=
  integral_mul_deriv_eq_neg phi dphi u u' dphi_hasDerivAt dphi_continuous
    hu hcu hcs

end T03Profil

#print axioms T03Profil.ibp_phi
