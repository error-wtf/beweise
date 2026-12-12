import korrektur.M1Morrey
import korrektur.M1Potential

/-! T06, Stufe N (Teil 2) und Stufe H-b: Gemischte Morrey-Abschätzung (O1), bedingungslos.

    Inhalt (Bausteine 01–10):
    1. Hölder auf Mengen, Newtonkern N(x) = |x|⁻² (euklidisch, `Esq`), Integrierbarkeit von ∫ N·|g|,
       Abschätzung von ∫ N·|g| durch die L²- und L⁴-Masse von |g| (`newton_estimate`).
    2. C¹-Abschneider η_R um x, Darstellungsformel mit Abschneider für den regularisierten Kegelkern
       κ_ε (korrektur.M1Potential): ∫ κ_ε(x−z)·u·η_R = Σ_i ∫ G_{ε,i}(x−z)·∂_i(u·η_R).
    3. Gradientenabschätzung |∇η_R| ≤ 3√2/R auf dem Ring, Fehlerterm der Skala R^{-1/2} (Hölder (2,2)).
    4. Satz N, Punktversion: 4π|u(x)| ≤ ∫ |x−z|⁻²|g(z)| dz für differenzierbares u ∈ L⁶.
    5. Mollifikation (Jensen): M_κ v ∈ L⁶, Σ_i (M_κ g_i)² ≤ M_κ(|g|²), L²- und L⁴-Schranken.
    6. Optimierung c ≤ a·s + b/s² ⟹ c³ ≤ (27/4)·a²·b; Konstante 81√3/(16π) als reelle Identität.
    7. Grenzübergang n → ∞ (Konvergenz im Maß auf Kugeln, Teilfolge): `morreyMixed`,
       und damit T06: `quartic_positive_infimum`.
    Herleitung: HERLEITUNGEN/M1_T06_StufeN2_Darstellungsformel.md (Schritte 1–4) und
    HERLEITUNGEN/M1_T06_StufeH_b_MorreyMixed.md (Schritte 5–7).
    Kein sorry, kein Axiom, keine Zusatzvoraussetzung. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology NNReal ENNReal

namespace SSZ.M1
/-! ### Hölder auf Mengen (Indikatorfassung) -/

theorem integrable_congr_pointwise {f g : Space → ℝ} (h : ∀ z, f z = g z) (hg : Integrable g) :
    Integrable f := (integrable_congr (Filter.Eventually.of_forall h)).mpr hg

theorem indicator_nonneg_of_nonneg {S : Set Space} {f : Space → ℝ} (hf : ∀ z, 0 ≤ f z) (z : Space) :
    0 ≤ S.indicator f z := by
  unfold Set.indicator
  split
  · exact hf z
  · simp

/-- Ein Mengenintegral einer nichtnegativen Funktion ist nichtnegativ. -/
theorem setIntegral_nonneg_of_nonneg {S : Set Space} (hS : MeasurableSet S) {f : Space → ℝ}
    (h : ∀ z, 0 ≤ f z) : 0 ≤ ∫ z in S, f z ∂volume :=
  MeasureTheory.setIntegral_nonneg hS (fun z _ => h z)

theorem indicator_rpow_eq (S : Set Space) (f : Space → ℝ) {p : ℝ} (hp : p ≠ 0) (z : Space) :
    (S.indicator f z) ^ p = S.indicator (fun z => f z ^ p) z := by
  unfold Set.indicator
  by_cases hz : z ∈ S <;> simp [hz, Real.zero_rpow hp]

/-- Indikator einer nichtnegativen Funktion unter punktweiser Gleichheit. -/
theorem indicator_congr_pointwise {S : Set Space} {f g : Space → ℝ} (h : ∀ z, f z = g z) (z : Space) :
    S.indicator f z = S.indicator g z := by
  unfold Set.indicator
  by_cases hz : z ∈ S
  · simp only [h z]
  · simp [hz]

/-- Integrierbarkeit einer Indikatorfunktion, wenn die p-te Potenz auf der Menge integrierbar ist. -/
theorem memLp_indicator_of_nonneg {S : Set Space} (hS : MeasurableSet S) {f : Space → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hfm : AEStronglyMeasurable f volume) {p : ℝ} (hp : 0 < p)
    (hint : Integrable (fun z => S.indicator (fun z => f z ^ p) z)) :
    MemLp (fun z => S.indicator f z) (ENNReal.ofReal p) volume := by
  have hm : AEStronglyMeasurable (fun z => S.indicator f z) volume := hfm.indicator hS
  have h2 : Integrable (fun z => ‖S.indicator f z‖ ^ (ENNReal.ofReal p).toReal) :=
    integrable_congr_pointwise (fun z => by
      rw [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs,
        abs_of_nonneg (indicator_nonneg_of_nonneg hf z), indicator_rpow_eq S f hp.ne' z]) hint
  exact (integrable_norm_rpow_iff hm (ENNReal.ofReal_ne_zero_iff.2 hp) ENNReal.ofReal_ne_top).mp h2

/-- Hölder auf einer Menge: ∫_S f·g ≤ (∫_S f^p)^{1/p}·(∫_S g^q)^{1/q} für nichtnegative messbare
    Funktionen und konjugierte Exponenten (Mathlib: `integral_mul_le_Lp_mul_Lq_of_nonneg`). -/
theorem holder_set {S : Set Space} (hS : MeasurableSet S) {f g : Space → ℝ} (hf : ∀ z, 0 ≤ f z)
    (hg : ∀ z, 0 ≤ g z) (hfm : AEStronglyMeasurable f volume) (hgm : AEStronglyMeasurable g volume)
    {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hpq : p.HolderConjugate q)
    (hfS : Integrable (fun z => S.indicator (fun z => f z ^ p) z))
    (hgS : Integrable (fun z => S.indicator (fun z => g z ^ q) z)) :
    ∫ z in S, f z * g z ∂volume ≤
      (∫ z in S, f z ^ p ∂volume) ^ (1 / p) * (∫ z in S, g z ^ q ∂volume) ^ (1 / q) := by
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (f := fun z => S.indicator f z) (g := fun z => S.indicator g z)
    (Filter.Eventually.of_forall fun z => indicator_nonneg_of_nonneg hf z)
    (Filter.Eventually.of_forall fun z => indicator_nonneg_of_nonneg hg z)
    (memLp_indicator_of_nonneg hS hf hfm hp hfS) (memLp_indicator_of_nonneg hS hg hgm hq hgS)
  have hprod : (∫ z, S.indicator f z * S.indicator g z ∂volume) = ∫ z in S, f z * g z ∂volume :=
    (integral_congr_ae (Filter.Eventually.of_forall fun z => by
      by_cases hz : z ∈ S
      · simp only [Set.indicator_of_mem hz]
      · simp only [Set.indicator_of_notMem hz, mul_zero])).trans
      (MeasureTheory.integral_indicator (f := fun z => f z * g z) hS)
  have hf' : (∫ z in S, f z ^ p ∂volume) = ∫ z, S.indicator f z ^ p ∂volume :=
    (MeasureTheory.integral_indicator (f := fun z => f z ^ p) hS).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun z => (indicator_rpow_eq S f hp.ne' z).symm))
  have hg' : (∫ z in S, g z ^ q ∂volume) = ∫ z, S.indicator g z ^ q ∂volume :=
    (MeasureTheory.integral_indicator (f := fun z => g z ^ q) hS).symm.trans
      (integral_congr_ae (Filter.Eventually.of_forall fun z => (indicator_rpow_eq S g hq.ne' z).symm))
  rw [hprod, ← hf', ← hg'] at h1
  exact h1

/-- Das Produkt ist auf S integrierbar (Mathlib: `MemLp.integrable_mul`). -/
theorem integrable_indicator_mul {S : Set Space} (hS : MeasurableSet S) {f g : Space → ℝ}
    (hf : ∀ z, 0 ≤ f z) (hg : ∀ z, 0 ≤ g z) (hfm : AEStronglyMeasurable f volume)
    (hgm : AEStronglyMeasurable g volume) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hfS : Integrable (fun z => S.indicator (fun z => f z ^ p) z))
    (hgS : Integrable (fun z => S.indicator (fun z => g z ^ q) z)) (hpq : p.HolderConjugate q) :
    Integrable (fun z => S.indicator (fun z => f z * g z) z) := by
  have hI : ENNReal.HolderTriple (ENNReal.ofReal p) (ENNReal.ofReal q) 1 := hpq.ennrealOfReal
  exact integrable_congr_pointwise (fun z => by
    by_cases hz : z ∈ S
    · simp only [Pi.mul_apply, Set.indicator_of_mem hz]
    · simp only [Pi.mul_apply, Set.indicator_of_notMem hz, mul_zero])
    (MeasureTheory.MemLp.integrable_mul
      (p := ENNReal.ofReal p) (q := ENNReal.ofReal q)
      (f := fun z => S.indicator f z) (g := fun z => S.indicator g z)
      (memLp_indicator_of_nonneg hS hf hfm hp hfS) (memLp_indicator_of_nonneg hS hg hgm hq hgS))

/-- Indikator einer nichtnegativen integrierbaren Funktion. -/
theorem integrable_indicator_of_integrable_nonneg {S : Set Space} (hS : MeasurableSet S)
    {F : Space → ℝ} (hFm : AEStronglyMeasurable F volume) (hF : ∀ z, 0 ≤ F z) (hint : Integrable F) :
    Integrable (fun z => S.indicator F z) :=
  integrable_of_abs_le (hFm.indicator hS) hint (fun z => by
    unfold Set.indicator
    split
    · exact (abs_of_nonneg (hF z)).le
    · simpa using hF z)

/-- Aus einem von Null verschiedenen Mengenintegral folgt die Integrierbarkeit der Indikatorfunktion. -/
theorem integrable_indicator_of_setIntegral_ne_zero {S : Set Space} (hS : MeasurableSet S)
    {f : Space → ℝ} (h : (∫ z in S, f z ∂volume) ≠ 0) : Integrable (fun z => S.indicator f z) :=
  Integrable.of_integral_ne_zero (by rw [MeasureTheory.integral_indicator (f := f) hS]; exact h)

/-! ### Newtonkern und Betrag des Gradientenfeldes -/

/-- Newtonkern N(y) = (|y|²)⁻¹ (rpow-Wert 0 im Ursprung; eine Stelle ist eine Nullmenge). -/
def Nk (y : Space) : ℝ := (Esq y) ^ (-(1:ℝ))

theorem Nk_nonneg (y : Space) : 0 ≤ Nk y := Real.rpow_nonneg (Esq_nonneg y) _

theorem measurable_Nk : Measurable (Nk : Space → ℝ) :=
  MeasurablePow.measurable_pow.comp (measurable_Esq.prodMk measurable_const)

theorem Nk_sq (y : Space) : (Nk y) ^ (2:ℝ) = (Esq y) ^ (-(2:ℝ)) := by
  unfold Nk
  rw [← Real.rpow_mul (Esq_nonneg y)]
  congr 1
  ring

theorem Nk_pow_four_thirds (y : Space) : (Nk y) ^ ((4:ℝ) / 3) = (Esq y) ^ (-((4:ℝ) / 3)) := by
  unfold Nk
  rw [← Real.rpow_mul (Esq_nonneg y)]
  congr 1
  ring

theorem Esq_sub_comm (a b : Space) : Esq (a - b) = Esq (b - a) :=
  Finset.sum_congr rfl fun i _ => by simp only [Pi.sub_apply]; ring

/-- Betrag des Gradientenfeldes (euklidisch). -/
def Gmag (g : Fin 3 → Space → ℝ) (z : Space) : ℝ := Real.sqrt (gnormSq g z)

theorem Gmag_sq (g : Fin 3 → Space → ℝ) (z : Space) : (Gmag g z) ^ 2 = gnormSq g z :=
  Real.sq_sqrt (gnormSq_nonneg g z)

theorem gnormSq_aestronglyMeasurable {g : Fin 3 → Space → ℝ}
    (hg : ∀ i, AEStronglyMeasurable (g i) volume) :
    AEStronglyMeasurable (fun z => gnormSq g z) volume :=
  (Finset.aestronglyMeasurable_sum Finset.univ (μ := volume) (f := fun i z => (g i z) ^ 2)
    (fun i _ => (hg i).pow 2)).congr (Filter.Eventually.of_forall fun z => by
      simp only [gnormSq, Finset.sum_apply])

/-! ### Hölder-Abschätzung des Newtonpotentials -/

theorem Gmag_pow_two_real (g : Fin 3 → Space → ℝ) (z : Space) : (Gmag g z) ^ (2:ℝ) = gnormSq g z := by
  rw [show (2:ℝ) = ((2:ℕ):ℝ) from rfl, Real.rpow_natCast]
  exact Gmag_sq g z

theorem Gmag_pow_four (g : Fin 3 → Space → ℝ) (z : Space) : (Gmag g z) ^ (4:ℝ) = (gnormSq g z) ^ 2 := by
  rw [show (4:ℝ) = ((4:ℕ):ℝ) from rfl, Real.rpow_natCast]
  show (Gmag g z) ^ ((2:ℕ) * 2) = (gnormSq g z) ^ 2
  rw [pow_mul, Gmag_sq]

theorem holderConjugate_four_thirds_four : ((4:ℝ) / 3).HolderConjugate 4 := by
  rw [Real.holderConjugate_iff]
  norm_num

theorem holderConjugate_two_two : (2:ℝ).HolderConjugate 2 := by
  rw [Real.holderConjugate_iff]
  norm_num

theorem aestronglyMeasurable_Nk_shift (x : Space) : AEStronglyMeasurable (fun z => Nk (x - z)) volume :=
  (measurable_Nk.comp (measurable_const.sub measurable_id)).aestronglyMeasurable

theorem aestronglyMeasurable_Gmag {g : Fin 3 → Space → ℝ} (hg : ∀ i, AEStronglyMeasurable (g i) volume) :
    AEStronglyMeasurable (fun z => Gmag g z) volume :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (gnormSq_aestronglyMeasurable hg)

theorem integrable_newton_ball_pow (x : Space) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => (EuBall x r).indicator (fun z => Nk (x - z) ^ ((4:ℝ) / 3)) z) := by
  have h0 : Integrable (fun z =>
      (EuBall x r).indicator (fun z => (Esq (z - x)) ^ (-((4:ℝ) / 3))) z) :=
    integrable_indicator_of_setIntegral_ne_zero (measurableSet_EuBall x r) (by
      rw [integral_EuBall_kernel x hr]
      positivity)
  refine integrable_congr_pointwise ?_ h0
  intro z
  exact indicator_congr_pointwise (fun w => by rw [Nk_pow_four_thirds, Esq_sub_comm]) z

theorem integrable_newton_compl_pow (x : Space) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => (EuBall x r)ᶜ.indicator (fun z => Nk (x - z) ^ (2:ℝ)) z) := by
  have h0 : Integrable (fun z =>
      (EuBall x r)ᶜ.indicator (fun z => (Esq (z - x)) ^ (-(2:ℝ))) z) :=
    integrable_indicator_of_setIntegral_ne_zero ((measurableSet_EuBall x r).compl) (by
      rw [integral_compl_EuBall_kernel x hr]
      positivity)
  refine integrable_congr_pointwise ?_ h0
  intro z
  exact indicator_congr_pointwise (fun w => by rw [Nk_sq, Esq_sub_comm]) z

theorem integrable_Gmag_ball_pow {g : Fin 3 → Space → ℝ} (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG4 : Integrable (fun z => (gnormSq g z) ^ 2)) (x : Space) (r : ℝ) :
    Integrable (fun z => (EuBall x r).indicator (fun z => Gmag g z ^ (4:ℝ)) z) :=
  integrable_indicator_of_integrable_nonneg (measurableSet_EuBall x r)
    ((gnormSq_aestronglyMeasurable hg).pow 2 |>.congr
      (Filter.Eventually.of_forall fun z => (Gmag_pow_four g z).symm))
    (fun z => Real.rpow_nonneg (Real.sqrt_nonneg (gnormSq g z)) _)
    (integrable_congr_pointwise (fun z => Gmag_pow_four g z) hG4)

theorem integrable_Gmag_compl_pow {g : Fin 3 → Space → ℝ} (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG2 : Integrable (fun z => gnormSq g z)) (x : Space) (r : ℝ) :
    Integrable (fun z => (EuBall x r)ᶜ.indicator (fun z => Gmag g z ^ (2:ℝ)) z) :=
  integrable_indicator_of_integrable_nonneg ((measurableSet_EuBall x r).compl)
    ((gnormSq_aestronglyMeasurable hg).congr
      (Filter.Eventually.of_forall fun z => (Gmag_pow_two_real g z).symm))
    (fun z => Real.rpow_nonneg (Real.sqrt_nonneg (gnormSq g z)) _)
    (integrable_congr_pointwise (fun z => Gmag_pow_two_real g z) hG2)

/-- Hölder (4/3, 4) auf der Kugel: ∫_B N(x−z)|g(z)| dz ≤ (12π r^{1/3})^{3/4}·J₄^{1/4}. -/
theorem newton_ball_estimate (x : Space) {r : ℝ} (hr : 0 < r) {g : Fin 3 → Space → ℝ}
    (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG4 : Integrable (fun z => (gnormSq g z) ^ 2)) :
    ∫ z in EuBall x r, Nk (x - z) * Gmag g z ∂volume ≤
      (12 * Real.pi * r ^ ((1:ℝ) / 3)) ^ ((3:ℝ) / 4) * (∫ z, (gnormSq g z) ^ 2 ∂volume) ^ ((1:ℝ) / 4) := by
  have hH := holder_set (measurableSet_EuBall x r) (fun z => Nk_nonneg (x - z))
    (fun z => Real.sqrt_nonneg _) (aestronglyMeasurable_Nk_shift x) (aestronglyMeasurable_Gmag hg)
    (by positivity) (by positivity) holderConjugate_four_thirds_four
    (integrable_newton_ball_pow x hr) (integrable_Gmag_ball_pow hg hG4 x r)
  have e1 : (∫ z in EuBall x r, Nk (x - z) ^ ((4:ℝ) / 3) ∂volume) =
      ∫ z in EuBall x r, (Esq (z - x)) ^ (-((4:ℝ) / 3)) ∂volume :=
    MeasureTheory.setIntegral_congr_ae (measurableSet_EuBall x r)
      (Filter.Eventually.of_forall fun z _ => by rw [Nk_pow_four_thirds, Esq_sub_comm])
  rw [e1, integral_EuBall_kernel x hr] at hH
  have e3 : (1:ℝ) / ((4:ℝ) / 3) = (3:ℝ) / 4 := by norm_num
  rw [e3] at hH
  refine le_trans hH (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))
  have e2 : (∫ z in EuBall x r, Gmag g z ^ (4:ℝ) ∂volume) ≤ ∫ z, (gnormSq g z) ^ 2 ∂volume :=
    le_trans (MeasureTheory.setIntegral_le_integral
      (integrable_congr_pointwise (fun z => Gmag_pow_four g z) hG4)
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (Real.sqrt_nonneg (gnormSq g z)) _))
      (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => Gmag_pow_four g z)))
  exact Real.rpow_le_rpow
    (setIntegral_nonneg_of_nonneg (measurableSet_EuBall x r)
      (fun z => Real.rpow_nonneg (Real.sqrt_nonneg _) _)) e2 (by norm_num)

/-- Hölder (2, 2) auf dem Komplement: ∫_{Bᶜ} N(x−z)|g(z)| dz ≤ (4π/r)^{1/2}·J₂^{1/2}. -/
theorem newton_compl_estimate (x : Space) {r : ℝ} (hr : 0 < r) {g : Fin 3 → Space → ℝ}
    (hg : ∀ i, AEStronglyMeasurable (g i) volume) (hG2 : Integrable (fun z => gnormSq g z)) :
    ∫ z in (EuBall x r)ᶜ, Nk (x - z) * Gmag g z ∂volume ≤
      (4 * Real.pi / r) ^ ((1:ℝ) / 2) * (∫ z, gnormSq g z ∂volume) ^ ((1:ℝ) / 2) := by
  have hH := holder_set ((measurableSet_EuBall x r).compl) (fun z => Nk_nonneg (x - z))
    (fun z => Real.sqrt_nonneg _) (aestronglyMeasurable_Nk_shift x) (aestronglyMeasurable_Gmag hg)
    (by norm_num) (by norm_num) holderConjugate_two_two
    (integrable_newton_compl_pow x hr) (integrable_Gmag_compl_pow hg hG2 x r)
  have e1 : (∫ z in (EuBall x r)ᶜ, Nk (x - z) ^ (2:ℝ) ∂volume) =
      ∫ z in (EuBall x r)ᶜ, (Esq (z - x)) ^ (-(2:ℝ)) ∂volume :=
    MeasureTheory.setIntegral_congr_ae ((measurableSet_EuBall x r).compl)
      (Filter.Eventually.of_forall fun z _ => by rw [Nk_sq, Esq_sub_comm])
  rw [e1, integral_compl_EuBall_kernel x hr] at hH
  refine le_trans hH (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by positivity) _))
  have e2 : (∫ z in (EuBall x r)ᶜ, Gmag g z ^ (2:ℝ) ∂volume) ≤ ∫ z, gnormSq g z ∂volume :=
    le_trans (MeasureTheory.setIntegral_le_integral
      (integrable_congr_pointwise (fun z => Gmag_pow_two_real g z) hG2)
      (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (Real.sqrt_nonneg (gnormSq g z)) _))
      (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall fun z => Gmag_pow_two_real g z)))
  exact Real.rpow_le_rpow
    (setIntegral_nonneg_of_nonneg ((measurableSet_EuBall x r).compl)
      (fun z => Real.rpow_nonneg (Real.sqrt_nonneg _) _)) e2 (by norm_num)

/-- Integrierbarkeit des Newtonpotentials von |g| (aus den beiden Hölder-Abschätzungen). -/
theorem integrable_newton_mul (x : Space) {r : ℝ} (hr : 0 < r) {g : Fin 3 → Space → ℝ}
    (hg : ∀ i, AEStronglyMeasurable (g i) volume) (hG2 : Integrable (fun z => gnormSq g z))
    (hG4 : Integrable (fun z => (gnormSq g z) ^ 2)) :
    Integrable (fun z => Nk (x - z) * Gmag g z) := by
  have hB := integrable_indicator_mul (measurableSet_EuBall x r) (fun z => Nk_nonneg (x - z))
    (fun z => Real.sqrt_nonneg _) (aestronglyMeasurable_Nk_shift x) (aestronglyMeasurable_Gmag hg)
    (by positivity) (by positivity)
    (integrable_newton_ball_pow x hr) (integrable_Gmag_ball_pow hg hG4 x r)
    holderConjugate_four_thirds_four
  have hC := integrable_indicator_mul ((measurableSet_EuBall x r).compl) (fun z => Nk_nonneg (x - z))
    (fun z => Real.sqrt_nonneg _) (aestronglyMeasurable_Nk_shift x) (aestronglyMeasurable_Gmag hg)
    (by norm_num) (by norm_num)
    (integrable_newton_compl_pow x hr) (integrable_Gmag_compl_pow hg hG2 x r)
    holderConjugate_two_two
  refine integrable_congr_pointwise ?_ (hB.add hC)
  intro z
  by_cases hz : z ∈ EuBall x r
  · simp only [Pi.add_apply, Set.indicator_of_mem hz, Gmag, add_zero,
      Set.indicator_of_notMem (fun h => (Set.mem_compl_iff _ _).1 h hz)]
  · simp only [Pi.add_apply, Set.indicator_of_notMem hz, Gmag, zero_add,
      Set.indicator_of_mem ((Set.mem_compl_iff _ _).2 hz)]

/-- **Stufe H-a.** Für jedes r > 0 ist das Newtonpotential von |g| endlich und
    Φ(x) = ∫ N(x−z)|g(z)| dz ≤ (12π r^{1/3})^{3/4} J₄^{1/4} + (4π/r)^{1/2} J₂^{1/2}
    mit J₂ = ∫|g|², J₄ = ∫|g|⁴ (Herleitung Abschnitt 4). -/
theorem newton_estimate (x : Space) {r : ℝ} (hr : 0 < r) {g : Fin 3 → Space → ℝ}
    (hg : ∀ i, AEStronglyMeasurable (g i) volume) (hG2 : Integrable (fun z => gnormSq g z))
    (hG4 : Integrable (fun z => (gnormSq g z) ^ 2)) :
    ∫ z, Nk (x - z) * Gmag g z ∂volume ≤
      (12 * Real.pi * r ^ ((1:ℝ) / 3)) ^ ((3:ℝ) / 4) * (∫ z, (gnormSq g z) ^ 2 ∂volume) ^ ((1:ℝ) / 4) +
      (4 * Real.pi / r) ^ ((1:ℝ) / 2) * (∫ z, gnormSq g z ∂volume) ^ ((1:ℝ) / 2) := by
  rw [← integral_add_compl (measurableSet_EuBall x r) (integrable_newton_mul x hr hg hG2 hG4)]
  exact add_le_add (newton_ball_estimate x hr hg hG4) (newton_compl_estimate x hr hg hG2)

/-! ### C¹-Abschneidfunktion (um x zentriert) -/

/-- θ(s) = 1 für s ≤ 1, θ(s) = (2−s)²(2s−1) für 1 ≤ s ≤ 2, θ(s) = 0 für s ≥ 2 (C¹). -/
def theta (s : ℝ) : ℝ := if s ≤ 1 then 1 else if s ≤ 2 then (2 - s) ^ 2 * (2 * s - 1) else 0

/-- Ableitung von θ: 0, dann 6(2−s)(1−s), dann 0 (an 1 und 2 stetig). -/
def thetaDer (s : ℝ) : ℝ := if s ≤ 1 then 0 else if s ≤ 2 then 6 * (2 - s) * (1 - s) else 0

theorem hasDerivAt_theta (s : ℝ) : HasDerivAt theta (thetaDer s) s := by
  have hpoly : ∀ t : ℝ,
      HasDerivAt (fun t => (2 - t) ^ 2 * (2 * t - 1)) (6 * (2 - t) * (1 - t)) t := by
    intro t
    have h := ((((hasDerivAt_const (c := (2:ℝ)) (x := t)).sub (hasDerivAt_id t)).pow 2).mul
      (((hasDerivAt_const (c := (2:ℝ)) (x := t)).mul (hasDerivAt_id t)).sub
        (hasDerivAt_const (c := (1:ℝ)) (x := t))))
    convert h.congr_of_eventuallyEq (f₁ := fun t => (2 - t) ^ 2 * (2 * t - 1))
      (Filter.Eventually.of_forall fun t => rfl) using 1
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, id_eq, Nat.reduceSub, pow_one]
    ring
  -- Auf dem Mittelstück stimmt das Polynom mit θ überein (an der Stelle 1 wegen θ(1) = 1 = (2−1)²(2·1−1)).
  have hmid : ∀ t : ℝ, t ∈ Ico (1:ℝ) 2 →
      (2 - t) ^ 2 * (2 * t - 1) =
        (if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0) := by
    intro t ht
    by_cases ht1 : t ≤ 1
    · have hte : t = 1 := le_antisymm ht1 (mem_Ico.1 ht).1
      rw [ite_eq_left ht1, hte]
      ring
    · rw [ite_eq_right ht1, ite_eq_left (mem_Ico.1 ht).2.le]
  have hpoly0 : HasDerivAt (fun t => (2 - t) ^ 2 * (2 * t - 1)) 0 (1:ℝ) := by
    convert hpoly (1:ℝ) using 1
    ring
  have hpoly2 : HasDerivAt (fun t => (2 - t) ^ 2 * (2 * t - 1)) 0 (2:ℝ) := by
    convert hpoly (2:ℝ) using 1
    ring
  show HasDerivAt (fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0)
    (if s ≤ 1 then 0 else if s ≤ 2 then 6 * (2 - s) * (1 - s) else 0) s
  rcases lt_trichotomy s 1 with h1 | h1 | h1
  · rw [ite_eq_left h1.le]
    refine (hasDerivAt_const (c := (1:ℝ)) (x := s)).congr_of_eventuallyEq
      (f₁ := fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0) ?_
    · filter_upwards [Iio_mem_nhds h1] with t ht
      simp only [ite_eq_left (mem_Iio.1 ht).le]
  · subst h1
    rw [ite_eq_left le_rfl]
    have hl : HasDerivWithinAt
        (fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0)
        0 (Iic (1:ℝ)) 1 :=
      (hasDerivAt_const (c := (1:ℝ)) (x := (1:ℝ))).hasDerivWithinAt.congr
        (f₁ := fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0)
        (fun t ht => ite_eq_left ht) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt
        (fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0)
        0 (Ico (1:ℝ) 2) 1 :=
      hpoly0.hasDerivWithinAt.congr
        (f₁ := fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0)
        (fun t ht => (hmid t ht).symm) (by rw [ite_eq_left le_rfl]; ring)
    have hsub : Iio (2:ℝ) ⊆ Iic (1:ℝ) ∪ Ico (1:ℝ) 2 := by
      intro t ht
      by_cases hle : t ≤ 1
      · exact Or.inl hle
      · exact Or.inr ((mem_Ico).2 ⟨(lt_of_not_ge hle).le, ht⟩)
    exact (hl.union hr).hasDerivAt (mem_of_superset (Iio_mem_nhds (by norm_num)) hsub)
  · rw [ite_eq_right (not_le.2 h1)]
    rcases lt_trichotomy s 2 with h2 | h2 | h2
    · rw [ite_eq_left h2.le]
      refine (hpoly s).congr_of_eventuallyEq
        (f₁ := fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0) ?_
      · filter_upwards [Ioo_mem_nhds h1 h2] with t ht
        simp only [ite_eq_right (not_le.2 (mem_Ioo.1 ht).1), ite_eq_left (mem_Ioo.1 ht).2.le]
    · subst h2
      rw [ite_eq_left le_rfl]
      have hzero : ∀ t : ℝ, 2 ≤ t →
          (if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0) = 0 := by
        intro t ht
        by_cases ht1 : t ≤ 1
        · exact absurd (ht.trans ht1) (by norm_num)
        · rw [ite_eq_right ht1]
          by_cases ht2 : t ≤ 2
          · rw [ite_eq_left ht2, show t = 2 from le_antisymm ht2 ht]
            ring
          · rw [ite_eq_right ht2]
      have hl : HasDerivWithinAt
          (fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0)
          0 (Ico (1:ℝ) 2) 2 :=
        hpoly2.hasDerivWithinAt.congr
          (f₁ := fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0)
          (fun t ht => (hmid t ht).symm)
          (by rw [ite_eq_right (by norm_num : ¬ (2:ℝ) ≤ 1), ite_eq_left le_rfl])
      have hr : HasDerivWithinAt
          (fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0)
          0 (Ici (2:ℝ)) 2 :=
        (hasDerivAt_const (c := (0:ℝ)) (x := (2:ℝ))).hasDerivWithinAt.congr
          (f₁ := fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0)
          (fun t ht => hzero t (mem_Ici.1 ht)) (hzero 2 le_rfl)
      have hsub : Ioi (1:ℝ) ⊆ Ico (1:ℝ) 2 ∪ Ici (2:ℝ) := by
        intro t ht
        by_cases hle : t < 2
        · exact Or.inl ((mem_Ico).2 ⟨ht.le, hle⟩)
        · exact Or.inr (not_lt.1 hle)
      convert (hl.union hr).hasDerivAt (mem_of_superset (Ioi_mem_nhds (by norm_num)) hsub) using 1
      ring
    · rw [ite_eq_right (not_le.2 h2)]
      refine (hasDerivAt_const (c := (0:ℝ)) (x := s)).congr_of_eventuallyEq
        (f₁ := fun t => if t ≤ 1 then 1 else if t ≤ 2 then (2 - t) ^ 2 * (2 * t - 1) else 0) ?_
      · filter_upwards [Ioi_mem_nhds h2] with t ht
        have ht2 : 2 < t := mem_Ioi.1 ht
        simp only [ite_eq_right (show ¬ t ≤ 1 by linarith), ite_eq_right (not_le.2 ht2)]

theorem continuous_theta : Continuous theta :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_theta s).continuousAt

theorem continuous_thetaDer : Continuous thetaDer := by
  have hgt : Continuous (fun s : ℝ => if s ≤ 2 then 6 * (2 - s) * (1 - s) else 0) := by
    refine Continuous.if (p := fun s => s ≤ 2) (f := fun s : ℝ => 6 * (2 - s) * (1 - s))
      (g := fun _ => (0:ℝ)) ?_ (by fun_prop) continuous_const
    intro s hs
    have hs2 : s = 2 := frontier_le_subset_eq continuous_id continuous_const hs
    subst hs2
    ring
  refine Continuous.if (p := fun s => s ≤ 1) (f := fun _ => (0:ℝ))
    (g := fun s : ℝ => if s ≤ 2 then 6 * (2 - s) * (1 - s) else 0) ?_ continuous_const hgt
  intro s hs
  have hs1 : s = 1 := frontier_le_subset_eq continuous_id continuous_const hs
  subst hs1
  rw [ite_eq_left (by norm_num)]
  ring

theorem theta_nonneg (s : ℝ) : 0 ≤ theta s := by
  unfold theta
  by_cases h1 : s ≤ 1
  · rw [ite_eq_left h1]
    norm_num
  · rw [ite_eq_right h1]
    by_cases h2 : s ≤ 2
    · rw [ite_eq_left h2]
      exact mul_nonneg (sq_nonneg (2 - s)) (by linarith)
    · rw [ite_eq_right h2]

theorem theta_le_one (s : ℝ) : theta s ≤ 1 := by
  unfold theta
  by_cases h1 : s ≤ 1
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : s ≤ 2
    · rw [ite_eq_left h2]
      have hId : (2 - s) ^ 2 * (2 * s - 1) = 1 + (s - 1) ^ 2 * (2 * s - 5) := by ring
      rw [hId]
      have hnn : 0 ≤ (s - 1) ^ 2 * (5 - 2 * s) :=
        mul_nonneg (sq_nonneg (s - 1)) (show 0 ≤ 5 - 2 * s by linarith)
      have hEq : (s - 1) ^ 2 * (2 * s - 5) = -((s - 1) ^ 2 * (5 - 2 * s)) := by ring
      rw [hEq]
      linarith
    · rw [ite_eq_right h2]
      norm_num

theorem theta_eq_one_of_le {s : ℝ} (h : s ≤ 1) : theta s = 1 := ite_eq_left h

theorem theta_eq_zero_of_two_le {s : ℝ} (h : 2 ≤ s) : theta s = 0 := by
  unfold theta
  by_cases h1 : s ≤ 1
  · exact absurd (h.trans h1) (by norm_num)
  · rw [ite_eq_right h1]
    by_cases h2 : s ≤ 2
    · rw [ite_eq_left h2, show s = 2 from le_antisymm h2 h]
      ring
    · rw [ite_eq_right h2]

theorem abs_thetaDer_le (s : ℝ) : |thetaDer s| ≤ 3 / 2 := by
  unfold thetaDer
  by_cases h1 : s ≤ 1
  · rw [ite_eq_left h1, abs_zero]
    norm_num
  · rw [ite_eq_right h1]
    by_cases h2 : s ≤ 2
    · rw [ite_eq_left h2]
      have hA : 0 ≤ 6 * (2 - s) * (s - 1) :=
        mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 h2)) (sub_nonneg.2 (lt_of_not_ge h1).le)
      rw [show 6 * (2 - s) * (1 - s) = -(6 * (2 - s) * (s - 1)) from by ring, abs_neg,
        abs_of_nonneg hA]
      have hId : (2 - s) * (s - 1) = 1 / 4 - (s - 3 / 2) ^ 2 := by ring
      have hc : 6 * (2 - s) * (s - 1) = 6 * ((2 - s) * (s - 1)) := by ring
      rw [hc, hId]
      linarith [sq_nonneg (s - 3 / 2)]
    · rw [ite_eq_right h2, abs_zero]
      norm_num

theorem thetaDer_eq_zero_of_le {s : ℝ} (h : s ≤ 1) : thetaDer s = 0 := by
  unfold thetaDer
  rw [ite_eq_left h]

theorem thetaDer_eq_zero_of_two_le {s : ℝ} (h : 2 ≤ s) : thetaDer s = 0 := by
  unfold thetaDer
  by_cases h1 : s ≤ 1
  · exact absurd (h.trans h1) (by norm_num)
  · rw [ite_eq_right h1]
    by_cases h2 : s ≤ 2
    · rw [ite_eq_left h2, show s = 2 from le_antisymm h2 h]
      ring
    · rw [ite_eq_right h2]

/-- Stetigkeit von ψ und ψ′ (ψ′ ist auf ℝ stetig, weil s ↦ s^{−5/2} nur für s ≥ 1 gebraucht wird). -/
theorem continuous_psi : Continuous psi :=
  continuous_iff_continuousAt.2 fun s => (hasDerivAt_psi s).continuousAt

theorem psiDer_eq (s : ℝ) : psiDer s = -((3:ℝ) / 2) * (max s 1) ^ (-((5:ℝ) / 2)) := by
  unfold psiDer
  by_cases h : s ≤ 1
  · rw [ite_eq_left h, max_eq_right h, Real.one_rpow]
    ring
  · rw [ite_eq_right h, max_eq_left (lt_of_not_ge h).le]

theorem continuous_psiDer : Continuous psiDer := by
  have h : Continuous (fun s : ℝ => (max s 1) ^ (-((5:ℝ) / 2))) := by
    refine continuous_iff_continuousAt.2 fun s => ?_
    have hg : ContinuousAt (fun s : ℝ => max s 1) s := continuousAt_id.max continuousAt_const
    have hf : ContinuousAt (fun y : ℝ => y ^ (-((5:ℝ) / 2))) (max s 1) :=
      Real.continuousAt_rpow_const (max s 1) (-((5:ℝ) / 2)) (Or.inl (by positivity : max s 1 ≠ 0))
    exact ContinuousAt.comp (g := fun y : ℝ => y ^ (-((5:ℝ) / 2)))
      (f := fun s : ℝ => max s 1) (x := s) hf hg
  convert continuous_const.mul h using 1
  funext s
  exact psiDer_eq s

/-- Die Ableitung `Grow ε i · v` ist stetig in y. -/
theorem continuous_Grow_apply (ε : ℝ) (i : Fin 3) (v : Space) : Continuous (fun y => Grow ε i y v) := by
  unfold Grow
  have h1 : Continuous (fun y => psi (EsqS ε y)) := continuous_psi.comp (continuous_EsqS ε)
  have h2 : Continuous (fun y => psiDer (EsqS ε y)) := continuous_psiDer.comp (continuous_EsqS ε)
  have h3 : Continuous (fun y : Space => ∑ j, 2 * y j * v j) := by
    refine continuous_finsetSum _ fun j _ => ?_
    fun_prop
  exact continuous_const.mul ((h1.mul continuous_const).add
    ((continuous_apply i).mul (h2.mul (continuous_const.mul h3))))

/-- Abschneidfunktion η_R(z) = θ(|z − x|²/R²): gleich 1 auf der euklidischen Kugel B(x,R),
    getragen im Abschluss von B(x,√2 R), Werte in [0,1]. -/
def cut (x : Space) (R : ℝ) (z : Space) : ℝ := theta (Esq (z - x) / R ^ 2)

theorem hasFDerivAt_cut (x : Space) (R : ℝ) (z : Space) :
    HasFDerivAt (cut x R)
      ((thetaDer (Esq (z - x) / R ^ 2) * (1 / R ^ 2)) •
        (∑ j, (2 * (z - x) j) • (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ))) z := by
  have hE := (hasFDerivAt_Esq (z - x)).comp z ((hasFDerivAt_id z).sub_const x)
  have hφ : HasFDerivAt (fun s => theta (s / R ^ 2))
      ((thetaDer (Esq (z - x) / R ^ 2) * (1 / R ^ 2)) • ContinuousLinearMap.id ℝ ℝ) (Esq (z - x)) := by
    refine (((hasDerivAt_theta (Esq (z - x) / R ^ 2)).comp (Esq (z - x))
      ((hasDerivAt_id (Esq (z - x))).div_const (R ^ 2))).hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro a
    simp
    ring
  have h := hφ.comp z hE
  refine h.congr_fderiv ?_ |>.congr_of_eventuallyEq (f₁ := cut x R)
    (Filter.Eventually.of_forall fun w => rfl)
  apply ContinuousLinearMap.ext
  intro v
  simp

theorem fderiv_cut_apply (x : Space) (R : ℝ) (z : Space) (i : Fin 3) :
    fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)) =
      thetaDer (Esq (z - x) / R ^ 2) * (1 / R ^ 2) * (2 * (z - x) i) := by
  rw [(hasFDerivAt_cut x R z).fderiv, clm_smul_apply, clm_projSum_apply]
  have h : ∀ j : Fin 3,
      (2 * (z - x) j) * (Pi.single i (1:ℝ) : Space) j = if j = i then 2 * (z - x) j else 0 := by
    intro j
    simp only [Pi.single_apply]
    by_cases hij : j = i
    · simp only [ite_eq_left hij, mul_one]
    · simp only [ite_eq_right hij, mul_zero]
  rw [Finset.sum_congr rfl (fun j _ => h j), Finset.sum_ite_eq' Finset.univ i (fun j => 2 * (z - x) j)]
  simp only [Finset.mem_univ, ite_true]

theorem cut_nonneg (x : Space) (R : ℝ) (z : Space) : 0 ≤ cut x R z := theta_nonneg _

theorem cut_le_one (x : Space) (R : ℝ) (z : Space) : cut x R z ≤ 1 := theta_le_one _

theorem differentiable_cut (x : Space) (R : ℝ) : Differentiable ℝ (cut x R) :=
  fun z => (hasFDerivAt_cut x R z).differentiableAt

theorem continuous_cut (x : Space) (R : ℝ) : Continuous (cut x R) := (differentiable_cut x R).continuous

theorem cut_eq_one_of_le {x : Space} {R : ℝ} (hR : 0 < R) {z : Space}
    (h : Esq (z - x) ≤ R ^ 2) : cut x R z = 1 :=
  theta_eq_one_of_le ((div_le_one (sq_pos_of_pos hR)).2 h)

theorem cut_vanishes_of_not_mem_closedBall (x : Space) {R : ℝ} (hR : 0 < R) {z : Space}
    (hz : z ∉ closedBall x (Real.sqrt 2 * R)) (i : Fin 3) :
    cut x R z = 0 ∧ fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)) = 0 := by
  have hnorm : Real.sqrt 2 * R < ‖z - x‖ := by
    simpa only [norm_sub_rev] using norm_sub_lt_of_not_mem_closedBall hz
  have hEsq : 2 * R ^ 2 < Esq (z - x) := by
    have hlt : |Real.sqrt 2 * R| < ‖z - x‖ := by
      rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hR.le)]
      exact hnorm
    have h2 : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2 by norm_num)]
    rw [← h2]
    exact esq_gt_of_norm_gt hlt
  have hs : 2 ≤ Esq (z - x) / R ^ 2 := (le_div_iff₀ (sq_pos_of_pos hR)).2 (by linarith)
  refine ⟨?_, ?_⟩
  · show theta (Esq (z - x) / R ^ 2) = 0
    exact theta_eq_zero_of_two_le hs
  · rw [fderiv_cut_apply, thetaDer_eq_zero_of_two_le hs, zero_mul, zero_mul]

theorem cut_hasCompactSupport (x : Space) {R : ℝ} (hR : 0 < R) : HasCompactSupport (cut x R) :=
  HasCompactSupport.intro' (isCompact_closedBall x (Real.sqrt 2 * R)) isClosed_closedBall
    (fun _ hz => (cut_vanishes_of_not_mem_closedBall x hR hz 0).1)

theorem partial_cut_hasCompactSupport (x : Space) {R : ℝ} (hR : 0 < R) (i : Fin 3) :
    HasCompactSupport (fun z => fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :=
  HasCompactSupport.intro' (isCompact_closedBall x (Real.sqrt 2 * R)) isClosed_closedBall
    (fun _ hz => (cut_vanishes_of_not_mem_closedBall x hR hz i).2)

theorem continuous_partial_cut (x : Space) (R : ℝ) (i : Fin 3) :
    Continuous (fun z => fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) := by
  have hI : Continuous (fun z : Space => z - x) := continuous_id.sub continuous_const
  have hS : Continuous (fun z => Esq (z - x) / R ^ 2) := (continuous_Esq.comp hI).div_const _
  simp only [fderiv_cut_apply]
  exact ((continuous_thetaDer.comp hS).mul continuous_const).mul
    ((continuous_const.mul (continuous_apply i)).comp hI)

/-! ### Träger und Integrierbarkeit für die Darstellungsformel -/

/-- Produkt mit einem kompakt getragenen rechten Faktor. -/
theorem hasCompactSupport_mul_right {F φ : Space → ℝ} (hφ : HasCompactSupport φ) :
    HasCompactSupport (fun z => F z * φ z) :=
  HasCompactSupport.intro' hφ.isCompact (isClosed_tsupport φ)
    (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, mul_zero])

/-- Stetiger Faktor mal integrierbare kompakt getragene Funktion (der stetige Faktor ist auf dem
    kompakten Träger beschränkt; Mathlib: `IsCompact.bddAbove_image`). -/
theorem integrable_bdd_on_compactSupport {F : Space → ℝ} (hF : Integrable F)
    (hFs : HasCompactSupport F) {b : Space → ℝ} (hb : Continuous b) :
    Integrable (fun z => b z * F z) := by
  obtain ⟨C, hC⟩ := hFs.isCompact.bddAbove_image (f := fun z => |b z|) hb.abs.continuousOn
  have hCz : ∀ z ∈ tsupport F, |b z| ≤ C := fun z hz => hC ⟨z, hz, rfl⟩
  have hbF : AEStronglyMeasurable (fun z => b z * F z) volume :=
    hb.measurable.aestronglyMeasurable.mul hF.aestronglyMeasurable
  refine integrable_of_abs_le hbF (hF.abs.const_mul C) ?_
  intro z
  by_cases hz : z ∈ tsupport F
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hCz z hz) (abs_nonneg (F z))
  · rw [image_eq_zero_of_notMem_tsupport hz]
    simp

/-- Charakterisierung von ≤ durch ε-Abstand (eigene Aussage: in dieser Mathlib-Version nur für
    ℝ≥0∞ unter dem Namen vorhanden). -/
theorem le_of_forall_pos_le_add' {a b : ℝ} (h : ∀ η : ℝ, 0 < η → a ≤ b + η) : a ≤ b := by
  by_contra hcon
  have hlt : b < a := lt_of_not_ge hcon
  have := h ((a - b) / 2) (by linarith)
  linarith

/-! ### Euklidischer Betrag eines Vektors und Skalarprodukt mit dem Feld -/

/-- Euklidischer Betrag |h| = (Σ hᵢ²)^{1/2}. -/
def emag (h : Space) : ℝ := Real.sqrt (∑ i, (h i) ^ 2)

theorem emag_nonneg (h : Space) : 0 ≤ emag h := Real.sqrt_nonneg _

theorem emag_sq (h : Space) : (emag h) ^ 2 = ∑ i, (h i) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem emag_grad (g : Fin 3 → Space → ℝ) (z : Space) : emag (fun i => g i z) = Gmag g z := rfl

/-- |x| = √(x²) (aus `Real.sqrt_sq` und `sq_abs`). -/
theorem sqrt_sq_eq_abs (x : ℝ) : Real.sqrt (x ^ 2) = |x| := by
  rw [← sq_abs x]
  exact Real.sqrt_sq (abs_nonneg x)

/-- Cauchy–Schwarz für endliche Summen (Mathlib: `Finset.sum_mul_sq_le_sq_mul_sq`). -/
theorem abs_sum_mul_le (G h : Space) : |∑ i, G i * h i| ≤ emag G * emag h := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ G h
  have hn : 0 ≤ ∑ i, (G i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc |∑ i, G i * h i| = Real.sqrt ((∑ i, G i * h i) ^ 2) := (sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ i, (G i) ^ 2) * ∑ i, (h i) ^ 2) := Real.sqrt_le_sqrt h1
    _ = emag G * emag h := by rw [Real.sqrt_mul hn]; rfl

theorem emag_smul (c : ℝ) (h : Space) : emag (fun i => c * h i) = |c| * emag h := by
  have e : (∑ i, (c * h i) ^ 2) = c ^ 2 * ∑ i, (h i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]
  show Real.sqrt (∑ i, (c * h i) ^ 2) = |c| * Real.sqrt (∑ i, (h i) ^ 2)
  rw [e, Real.sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs]

/-- Skalarprodukt mit dem Feld G_ε: |⟨G_ε(y), h⟩| ≤ (1/4π)·|y|⁻²·|h|
    (Cauchy–Schwarz und `Gpot_sq_mul`). -/
theorem abs_dotG_le (ε : ℝ) (hε : 0 < ε) (y h : Space) :
    |∑ i, Gpot ε i y * h i| ≤ (1 / (4 * Real.pi)) * Nk y * emag h := by
  calc |∑ i, Gpot ε i y * h i| ≤ emag (fun i => Gpot ε i y) * emag h := abs_sum_mul_le _ _
    _ ≤ (1 / (4 * Real.pi)) * Nk y * emag h := by
        refine mul_le_mul_of_nonneg_right ?_ (emag_nonneg h)
        by_cases hy : Esq y = 0
        · have h0 : ∀ i, y i = 0 := by
            intro i
            have hs := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (y j))).mp hy
            exact sq_eq_zero_iff.mp (hs i (Finset.mem_univ i))
          have hsum : (∑ i, (Gpot ε i y) ^ 2) = 0 := by
            refine Finset.sum_eq_zero fun i _ => ?_
            unfold Gpot
            rw [h0 i]
            ring
          show Real.sqrt (∑ i, (Gpot ε i y) ^ 2) ≤ (1 / (4 * Real.pi)) * Nk y
          rw [hsum, Real.sqrt_zero, Nk, hy, Real.zero_rpow (by norm_num : -(1:ℝ) ≠ 0), mul_zero]
        · have hpos : 0 < Esq y := lt_of_le_of_ne (Esq_nonneg y) (Ne.symm hy)
          have h1 : (∑ i, (Gpot ε i y) ^ 2) ≤ ((1 / (4 * Real.pi)) * (Esq y)⁻¹) ^ 2 := by
            rw [mul_pow, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hpos)]
            exact Gpot_sq_mul ε hε y
          show Real.sqrt (∑ i, (Gpot ε i y) ^ 2) ≤ (1 / (4 * Real.pi)) * Nk y
          rw [Nk, Real.rpow_neg_one]
          calc Real.sqrt (∑ i, (Gpot ε i y) ^ 2)
              ≤ Real.sqrt (((1 / (4 * Real.pi)) * (Esq y)⁻¹) ^ 2) := Real.sqrt_le_sqrt h1
            _ = (1 / (4 * Real.pi)) * (Esq y)⁻¹ := Real.sqrt_sq (by positivity)

/-- Ableitung des gespiegelten Feldes: ∂ᵥ[G_{ε,i}(x − z)] = −Grow ε i (x − z) v. -/
theorem fderiv_reflected_Gpot (ε : ℝ) (i : Fin 3) (x z v : Space) :
    fderiv ℝ (fun z => Gpot ε i (x - z)) z v = - Grow ε i (x - z) v := by
  have h : HasFDerivAt (fun z => Gpot ε i (x - z))
      ((GrowCLM ε i (x - z)).comp (0 - ContinuousLinearMap.id ℝ Space)) z :=
    (hasFDerivAt_Gpot ε i (x - z)).comp z ((hasFDerivAt_const x z).sub (hasFDerivAt_id z))
  have e : (0 - ContinuousLinearMap.id ℝ Space) v = -v := by simp
  rw [h.fderiv]
  show GrowCLM ε i (x - z) ((0 - ContinuousLinearMap.id ℝ Space) v) = - Grow ε i (x - z) v
  rw [e, map_neg, GrowCLM_apply]

/-- Produktregel für w = u·η_R. -/
theorem fderiv_w_apply {u : Space → ℝ} (hdu : Differentiable ℝ u) (x : Space) (R : ℝ) (i : Fin 3)
    (z : Space) :
    fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      fderiv ℝ u z (Pi.single i (1:ℝ)) * cut x R z +
        u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)) := by
  have h : HasFDerivAt (fun z => u z * cut x R z)
      (u z • fderiv ℝ (cut x R) z + cut x R z • fderiv ℝ u z) z :=
    ((hdu z).hasFDerivAt.mul (hasFDerivAt_cut x R z)).congr_fderiv
      (by rw [(hasFDerivAt_cut x R z).fderiv])
  rw [h.fderiv]
  simp only [clm_add_apply, clm_smul_apply]
  ring

/-! ### Integrierbarkeit der auftretenden Produkte -/

theorem integrable_u_cut {u : Space → ℝ} (hu : MemLp u 6 volume) (x : Space) {R : ℝ}
    (hR : 0 < R) : Integrable (fun z => u z * cut x R z) :=
  integrable_memLp_six_mul_compact hu (continuous_cut x R) (cut_hasCompactSupport x hR)

theorem integrable_g_cut {g : Fin 3 → Space → ℝ} (hg2 : ∀ i, MemLp (g i) 2 volume) (x : Space)
    {R : ℝ} (hR : 0 < R) (i : Fin 3) : Integrable (fun z => g i z * cut x R z) :=
  integrable_mul_test (hg2 i) (continuous_cut x R) (cut_hasCompactSupport x hR)

theorem integrable_u_partial_cut {u : Space → ℝ} (hu : MemLp u 6 volume) (x : Space) {R : ℝ}
    (hR : 0 < R) (i : Fin 3) :
    Integrable (fun z => u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :=
  integrable_memLp_six_mul_compact hu (continuous_partial_cut x R i)
    (partial_cut_hasCompactSupport x hR i)

/-- Die i-te Ableitung von w = u·η_R ist integrierbar (Produktregel). -/
theorem integrable_partial_w {u : Space → ℝ} {g : Fin 3 → Space → ℝ} (hu : MemLp u 6 volume)
    (hg2 : ∀ i, MemLp (g i) 2 volume) (x : Space) {R : ℝ} (hR : 0 < R) (i : Fin 3)
    (h : ∀ z, fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      g i z * cut x R z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :
    Integrable (fun z => fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))) := by
  refine integrable_congr_pointwise h ?_
  rw [← Pi.add_def]
  exact (integrable_g_cut hg2 x hR i).add (integrable_u_partial_cut hu x hR i)

/-- Grow ε i (x − ·) eᵢ mal w = u·η_R ist integrierbar (beschränkter Faktor auf dem Träger). -/
theorem integrable_grow_w {u : Space → ℝ} (hu : MemLp u 6 volume) (x : Space) (ε : ℝ) {R : ℝ}
    (hR : 0 < R) (i : Fin 3) :
    Integrable (fun z => Grow ε i (x - z) (Pi.single i (1:ℝ)) * (u z * cut x R z)) :=
  integrable_bdd_on_compactSupport (integrable_u_cut hu x hR)
    (hasCompactSupport_mul_right (cut_hasCompactSupport x hR))
    ((continuous_Grow_apply ε i (Pi.single i (1:ℝ))).comp (continuous_const.sub continuous_id))

/-- G_{ε,i}(x − ·) mal ∂ᵢ(u·η_R) ist integrierbar (beschränkter Faktor auf dem Träger). -/
theorem integrable_gpot_w {u : Space → ℝ} {g : Fin 3 → Space → ℝ} (hu : MemLp u 6 volume)
    (hg2 : ∀ i, MemLp (g i) 2 volume) (x : Space) (ε : ℝ) {R : ℝ} (hR : 0 < R) (i : Fin 3)
    (h : ∀ z, fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      g i z * cut x R z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :
    Integrable (fun z => Gpot ε i (x - z) * fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))) :=
  integrable_bdd_on_compactSupport (integrable_partial_w hu hg2 x hR i h)
    ((hasCompactSupport_mul_right (cut_hasCompactSupport x hR)).fderiv_apply ℝ (Pi.single i (1:ℝ)))
    ((differentiable_Gpot ε i).continuous.comp (continuous_const.sub continuous_id))

/-- **Satz N mit Abschneider.** Partielle Integration (Mathlib:
    `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) für f = G_{ε,i}(x − ·) und g = u·η_R;
    die Integrierbarkeitsbedingungen folgen aus dem kompakten Träger von η_R. -/
theorem repr_cut {u : Space → ℝ} {g : Fin 3 → Space → ℝ} (hu : MemLp u 6 volume)
    (hdu : Differentiable ℝ u) (hg2 : ∀ i, MemLp (g i) 2 volume) (x : Space) (ε : ℝ)
    {R : ℝ} (hR : 0 < R) (i : Fin 3)
    (h : ∀ z, fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      g i z * cut x R z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :
    ∫ z, Gpot ε i (x - z) * fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) ∂volume =
      ∫ z, Grow ε i (x - z) (Pi.single i (1:ℝ)) * (u z * cut x R z) ∂volume := by
  have hA := integrable_u_cut hu x hR
  have hEc : Continuous (fun z => Gpot ε i (x - z)) :=
    (differentiable_Gpot ε i).continuous.comp (continuous_const.sub continuous_id)
  have hE := integrable_gpot_w hu hg2 x ε hR i h
  have hF0 := integrable_grow_w hu x ε hR i
  have hF : Integrable (fun z =>
      fderiv ℝ (fun z => Gpot ε i (x - z)) z (Pi.single i (1:ℝ)) * (u z * cut x R z)) := by
    have hn : Integrable (fun z =>
        -(Grow ε i (x - z) (Pi.single i (1:ℝ)) * (u z * cut x R z))) := hF0.neg
    refine integrable_congr_pointwise ?_ hn
    intro z
    rw [fderiv_reflected_Gpot]
    exact neg_mul _ _
  have hG : Integrable (fun z => Gpot ε i (x - z) * (u z * cut x R z)) :=
    integrable_bdd_on_compactSupport hA
      (hasCompactSupport_mul_right (cut_hasCompactSupport x hR)) hEc
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hF hE hG
      (fun z _ => (differentiable_Gpot ε i (x - z)).comp z
        (((hasFDerivAt_const x z).sub (hasFDerivAt_id z)).differentiableAt))
      (fun z _ => ((hdu z).hasFDerivAt.mul (hasFDerivAt_cut x R z)).differentiableAt),
    integral_congr_ae (Filter.Eventually.of_forall fun z => show
      fderiv ℝ (fun z => Gpot ε i (x - z)) z (Pi.single i (1:ℝ)) * (u z * cut x R z) =
        -(Grow ε i (x - z) (Pi.single i (1:ℝ)) * (u z * cut x R z)) by
      rw [fderiv_reflected_Gpot, neg_mul]),
    integral_neg, neg_neg]

/-- Summierte Darstellungsformel: ∫ κ_ε(x−z)·u·η_R = Σᵢ ∫ ⟨G_ε, ∂ᵢ(u·η_R)⟩. -/
theorem repr_cut_sum {u : Space → ℝ} {g : Fin 3 → Space → ℝ} (hu : MemLp u 6 volume)
    (hdu : Differentiable ℝ u) (hg2 : ∀ i, MemLp (g i) 2 volume) (x : Space) {ε : ℝ}
    (hε : 0 < ε) {R : ℝ} (hR : 0 < R)
    (h : ∀ (i : Fin 3) (z : Space), fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      g i z * cut x R z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :
    ∫ z, coneK ε (x - z) * (u z * cut x R z) ∂volume =
      ∑ i, ∫ z, Gpot ε i (x - z) *
        fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) ∂volume := by
  have key : ∀ i : Fin 3, ∫ z, Gpot ε i (x - z) *
        fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) ∂volume =
      ∫ z, Grow ε i (x - z) (Pi.single i (1:ℝ)) * (u z * cut x R z) ∂volume :=
    fun i => repr_cut hu hdu hg2 x ε hR i (h i)
  rw [Finset.sum_congr rfl fun i _ => key i,
    ← integral_finsetSum Finset.univ (fun i _ => integrable_grow_w hu x ε hR i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show coneK ε (x - z) * (u z * cut x R z) =
    ∑ i, Grow ε i (x - z) (Pi.single i (1:ℝ)) * (u z * cut x R z)
  rw [← Finset.sum_mul,
    Finset.sum_congr rfl (fun i _ => (fderiv_Gpot ε i (x - z) (Pi.single i (1:ℝ))).symm),
    div_Gpot ε hε (x - z)]

/-! ### Linke Seite: der Abschneider schneidet auf dem Träger von κ_ε nichts ab -/

theorem integrable_u_coneK {u : Space → ℝ} (hu : MemLp u 6 volume) (x : Space) {ε : ℝ}
    (hε : 0 < ε) : Integrable (fun z => u z * coneK ε (x - z)) :=
  integrable_memLp_six_mul_compact hu
    ((continuous_coneK ε hε).comp (continuous_const.sub continuous_id))
    (kern_shift_hasCompactSupport (r := ε) (fun _z hz => coneK_eq_zero_of_norm_gt hε hz) x)

/-- Für R ≥ ε gilt ∫ κ_ε(x−z)·u(z)·η_R(z) dz = ∫ κ_ε(x−z)·u(z) dz exakt. -/
theorem integral_coneK_cut {u : Space → ℝ} (x : Space) {ε : ℝ} (hε : 0 < ε) {R : ℝ}
    (hR : ε ≤ R) :
    ∫ z, coneK ε (x - z) * (u z * cut x R z) ∂volume = ∫ z, u z * coneK ε (x - z) ∂volume := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show coneK ε (x - z) * (u z * cut x R z) = u z * coneK ε (x - z)
  by_cases hz : coneK ε (x - z) = 0
  · rw [hz]
    ring
  · have h1 : Esq (x - z) ≤ ε ^ 2 := by
      by_contra hcon
      refine hz ?_
      show (if EsqS ε (x - z) ≤ 1 then _ else 0) = 0
      rw [ite_eq_right (fun hle : EsqS ε (x - z) ≤ 1 => by
        rw [EsqS_eq ε (x - z)] at hle
        exact hcon ((div_le_one (sq_pos_of_pos hε)).mp hle))]
    have h2 : Esq (z - x) ≤ R ^ 2 := by
      rw [Esq_sub_comm]
      exact h1.trans ((sq_le_sq₀ hε.le (lt_of_lt_of_le hε hR).le).2 hR)
    rw [cut_eq_one_of_le (lt_of_lt_of_le hε hR) h2]
    ring

/-! ### Gradient des Abschneiders -/

/-- Gradient von η_R als Vektor. -/
def gradCut (x : Space) (R : ℝ) (z : Space) : Space :=
  fun i => fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))

theorem emag_eq_zero {v : Space} (h : ∀ i, v i = 0) : emag v = 0 := by
  show Real.sqrt (∑ i, (v i) ^ 2) = 0
  rw [Finset.sum_eq_zero fun i _ => by rw [h i]; simp]
  exact Real.sqrt_zero

theorem emag_gradCut (x : Space) (R : ℝ) (z : Space) :
    emag (gradCut x R z) =
      |thetaDer (Esq (z - x) / R ^ 2) * (1 / R ^ 2)| * (2 * emag (z - x)) := by
  have e : gradCut x R z = fun i =>
      (thetaDer (Esq (z - x) / R ^ 2) * (1 / R ^ 2)) * (2 * (z - x) i) := by
    funext i
    show fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)) = _
    rw [fderiv_cut_apply]
  rw [e, emag_smul, emag_smul, abs_two]

theorem abs_thetaDer_inv_sq_le (x : Space) {R : ℝ} (hR : 0 < R) (z : Space) :
    |thetaDer (Esq (z - x) / R ^ 2) * (1 / R ^ 2)| ≤ (3 / 2) * (1 / R ^ 2) := by
  rw [abs_mul, abs_of_pos (one_div_pos.mpr (sq_pos_of_pos hR))]
  exact mul_le_mul_of_nonneg_right (abs_thetaDer_le _) (one_div_pos.mpr (sq_pos_of_pos hR)).le

/-- |∇η_R(z)| ≤ 3√2/R (auf dem Träger von ∇η_R ist |z − x|² < 2R²). -/
theorem emag_gradCut_le (x : Space) {R : ℝ} (hR : 0 < R) (z : Space) :
    emag (gradCut x R z) ≤ 3 * Real.sqrt 2 / R := by
  rw [emag_gradCut]
  by_cases hz : thetaDer (Esq (z - x) / R ^ 2) = 0
  · rw [hz]
    simp
    positivity
  · have hlt : Esq (z - x) / R ^ 2 < 2 := by
      by_contra hcon
      exact hz (thetaDer_eq_zero_of_two_le (not_lt.mp hcon))
    have h1 : Esq (z - x) < 2 * R ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hR)).mp hlt
    have h2 : emag (z - x) ≤ Real.sqrt 2 * R := by
      show Real.sqrt (∑ i, ((z - x) i) ^ 2) ≤ Real.sqrt 2 * R
      calc Real.sqrt (∑ i, ((z - x) i) ^ 2) = Real.sqrt (Esq (z - x)) := rfl
        _ ≤ Real.sqrt (2 * R ^ 2) := Real.sqrt_le_sqrt h1.le
        _ = Real.sqrt 2 * R := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hR.le]
    calc |thetaDer (Esq (z - x) / R ^ 2) * (1 / R ^ 2)| * (2 * emag (z - x))
        ≤ |thetaDer (Esq (z - x) / R ^ 2) * (1 / R ^ 2)| * (2 * (Real.sqrt 2 * R)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (show 0 ≤ (2:ℝ) by norm_num)) (abs_nonneg _)
      _ ≤ ((3 / 2) * (1 / R ^ 2)) * (2 * (Real.sqrt 2 * R)) :=
          mul_le_mul_of_nonneg_right (abs_thetaDer_inv_sq_le x hR z)
            (show 0 ≤ 2 * (Real.sqrt 2 * R) by positivity)
      _ = 3 * Real.sqrt 2 / R := by field_simp [hR.ne']

theorem gradCut_eq_zero_of_mem (x : Space) {R : ℝ} (hR : 0 < R) {z : Space}
    (h : Esq (z - x) < R ^ 2) (i : Fin 3) :
    fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)) = 0 := by
  rw [fderiv_cut_apply, thetaDer_eq_zero_of_le ((div_le_one (sq_pos_of_pos hR)).2 h.le), zero_mul,
    zero_mul]

theorem gradCut_eq_zero_of_two_le (x : Space) {R : ℝ} (hR : 0 < R) {z : Space}
    (h : 2 * R ^ 2 ≤ Esq (z - x)) (i : Fin 3) :
    fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)) = 0 := by
  rw [fderiv_cut_apply, thetaDer_eq_zero_of_two_le ((le_div_iff₀ (sq_pos_of_pos hR)).2 h), zero_mul,
    zero_mul]

/-- Übergangsring von η_R: außerhalb der euklidischen Kugel B(x,R), innerhalb von B(x,√2 R). -/
def EuRing (x : Space) (R : ℝ) : Set Space :=
  (EuBall x R)ᶜ ∩ EuBall x (Real.sqrt 2 * R)

theorem emag_gradCut_le_indicator (x : Space) {R : ℝ} (hR : 0 < R) (z : Space) :
    emag (gradCut x R z) ≤ (3 * Real.sqrt 2 / R) * (EuRing x R).indicator (fun _ => (1:ℝ)) z := by
  by_cases hz : z ∈ EuRing x R
  · rw [Set.indicator_of_mem hz, mul_one]
    exact emag_gradCut_le x hR z
  · have hz0 : ∀ i, fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)) = 0 := by
      intro i
      rcases not_and_or.1 hz with hb | hb
      · have hmem : z ∈ EuBall x R := not_not.mp ((Set.mem_compl_iff (EuBall x R) z).not.mp hb)
        exact gradCut_eq_zero_of_mem x hR hmem i
      · have h2 : (Real.sqrt 2 * R) ^ 2 = 2 * R ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (show 0 ≤ 2 by norm_num)]
        have hle : 2 * R ^ 2 ≤ Esq (z - x) := by
          refine le_of_not_gt ?_
          rw [← h2]
          exact hb
        exact gradCut_eq_zero_of_two_le x hR hle i
    have h0 : emag (gradCut x R z) = 0 := emag_eq_zero hz0
    rw [h0]
    refine mul_nonneg (by positivity) ?_
    unfold Set.indicator
    split
    · norm_num
    · norm_num

/-! ### Lokale L²-Abschätzung aus L⁶ (Hölder (3, 3/2)) -/

theorem holderConjugate_three_half : (3:ℝ).HolderConjugate ((3:ℝ) / 2) := by
  rw [Real.holderConjugate_iff]
  norm_num

theorem integrable_pow_six_of_memLp_six {u : Space → ℝ} (hu : MemLp u 6 volume) :
    Integrable (fun z => (u z) ^ 6) := by
  have h0 := (integrable_norm_rpow_iff hu.aestronglyMeasurable (by simp) (by simp)).mpr hu
  norm_num at h0
  have hpt : ∀ z : Space, u z ^ 6 = |u z| ^ 6 := by
    intro z
    calc u z ^ 6 = ((u z) ^ 2) ^ 3 := by rw [← pow_mul]
      _ = (|u z| ^ 2) ^ 3 := by rw [sq_abs]
      _ = |u z| ^ 6 := by rw [← pow_mul]
  exact integrable_congr_pointwise (fun z => hpt z) h0

theorem integrable_indicator_one_of_ne_top {S : Set Space} (hS : MeasurableSet S)
    (h : volume S ≠ (⊤ : ℝ≥0∞)) : Integrable (fun z => S.indicator (fun _ => (1:ℝ)) z) := by
  have hfin : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 h
  have h1 : IntegrableOn (fun _ : Space => (1:ℝ)) S volume := MeasureTheory.integrable_const (1:ℝ)
  exact h1.integrable_indicator hS

theorem integrable_indicator_sq_of_memLp_six {u : Space → ℝ} (hu : MemLp u 6 volume) {S : Set Space}
    (hS : MeasurableSet S) (hvol : volume S ≠ (⊤ : ℝ≥0∞)) :
    Integrable (fun z => S.indicator (fun z => (u z) ^ 2) z) := by
  have hI := integrable_indicator_mul hS (f := fun z => (u z) ^ 2) (g := fun _ => (1:ℝ))
    (fun z => sq_nonneg (u z)) (fun _ => zero_le_one)
    (hu.aestronglyMeasurable.pow 2) aestronglyMeasurable_const
    (p := (3:ℝ)) (q := ((3:ℝ) / 2)) (by norm_num) (by norm_num) ?_ ?_ holderConjugate_three_half
  · refine integrable_congr_pointwise ?_ hI
    intro z
    by_cases hz : z ∈ S
    · simp only [Set.indicator_of_mem hz, mul_one]
    · simp only [Set.indicator_of_notMem hz]
  · have h6 : Integrable (fun z => ((u z) ^ 2) ^ (3:ℝ)) := by
      refine integrable_congr_pointwise ?_ (integrable_pow_six_of_memLp_six hu)
      intro z
      show ((u z) ^ 2) ^ ((3:ℕ):ℝ) = (u z) ^ 6
      rw [Real.rpow_natCast, ← pow_mul]
    exact integrable_indicator_of_integrable_nonneg hS h6.aestronglyMeasurable
      (fun z => Real.rpow_nonneg (sq_nonneg (u z)) _) h6
  · refine integrable_congr_pointwise ?_ (integrable_indicator_one_of_ne_top hS hvol)
    intro z
    rw [Real.one_rpow]

/-- L⁶ ⇒ lokal L² mit Wachstum: ∫_S u² ≤ (∫ u⁶)^{1/3}·(∫_S 1)^{2/3} (Hölder (3, 3/2)). -/
theorem integral_sq_le_of_memLp_six {u : Space → ℝ} (hu : MemLp u 6 volume) {S : Set Space}
    (hS : MeasurableSet S) (hvol : volume S ≠ (⊤ : ℝ≥0∞)) :
    ∫ z in S, (u z) ^ 2 ∂volume ≤
      (∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 3) * (∫ _z in S, (1:ℝ) ∂volume) ^ ((2:ℝ) / 3) := by
  have hI := integrable_indicator_sq_of_memLp_six hu hS hvol
  have hfS : Integrable (fun z => S.indicator (fun z => ((u z) ^ 2) ^ (3:ℝ)) z) := by
    have h6 : Integrable (fun z => ((u z) ^ 2) ^ (3:ℝ)) := by
      refine integrable_congr_pointwise ?_ (integrable_pow_six_of_memLp_six hu)
      intro z
      show ((u z) ^ 2) ^ ((3:ℕ):ℝ) = (u z) ^ 6
      rw [Real.rpow_natCast, ← pow_mul]
    exact integrable_indicator_of_integrable_nonneg hS h6.aestronglyMeasurable
      (fun z => Real.rpow_nonneg (sq_nonneg (u z)) _) h6
  have hgS : Integrable (fun z => S.indicator (fun z => (1:ℝ) ^ (((3:ℝ) / 2))) z) := by
    refine integrable_congr_pointwise ?_ (integrable_indicator_one_of_ne_top hS hvol)
    intro z
    rw [Real.one_rpow]
  have hH := holder_set hS (f := fun z => (u z) ^ 2) (g := fun _ => (1:ℝ))
    (fun z => sq_nonneg (u z)) (fun _ => zero_le_one)
    (hu.aestronglyMeasurable.pow 2) aestronglyMeasurable_const
    (p := (3:ℝ)) (q := ((3:ℝ) / 2)) (by norm_num) (by norm_num) holderConjugate_three_half
    hfS hgS
  have e1 : (∫ z in S, (u z) ^ 2 * 1 ∂volume) = ∫ z in S, (u z) ^ 2 ∂volume := by
    refine MeasureTheory.setIntegral_congr_ae hS (Eventually.of_forall fun z _ => ?_)
    ring
  have e2 : (∫ z in S, ((u z) ^ 2) ^ (3:ℝ) ∂volume) = ∫ z in S, (u z) ^ 6 ∂volume := by
    refine MeasureTheory.setIntegral_congr_ae hS (Eventually.of_forall fun z _ => ?_)
    show ((u z) ^ 2) ^ ((3:ℕ):ℝ) = (u z) ^ 6
    rw [Real.rpow_natCast, ← pow_mul]
  have e3 : (∫ z in S, (1:ℝ) ^ ((3:ℝ) / 2) ∂volume) = ∫ _z in S, (1:ℝ) ∂volume := by
    refine MeasureTheory.setIntegral_congr_ae hS (Eventually.of_forall fun z _ => ?_)
    rw [Real.one_rpow]
  have e4 : (∫ z in S, (u z) ^ 6 ∂volume) ≤ ∫ z, (u z) ^ 6 ∂volume :=
    MeasureTheory.setIntegral_le_integral (integrable_pow_six_of_memLp_six hu)
      (Eventually.of_forall fun z => show 0 ≤ u z ^ 6 by positivity)
  have e5 : ((1:ℝ) / ((3:ℝ) / 2)) = ((2:ℝ) / 3) := by ring
  rw [e1, e2, e3, e5] at hH
  refine hH.trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg (setIntegral_nonneg_of_nonneg hS (fun _ => zero_le_one)) _))
  exact Real.rpow_le_rpow
    (setIntegral_nonneg_of_nonneg hS (fun z => show 0 ≤ u z ^ 6 by positivity)) e4 (by norm_num)

/-- Die euklidische Kugel liegt in der Kugel der Raumnorm; ihr Maß ist endlich. -/
theorem norm_le_emag (h : Space) : ‖h‖ ≤ emag h := by
  refine (pi_norm_le_iff_of_nonneg (emag_nonneg h)).2 fun i => ?_
  have h1 : (h i) ^ 2 ≤ ∑ j, (h j) ^ 2 := Finset.single_le_sum (fun j _ => sq_nonneg (h j))
    (Finset.mem_univ i)
  show ‖h i‖ ≤ Real.sqrt (∑ j, (h j) ^ 2)
  rw [Real.le_sqrt (norm_nonneg _) (Finset.sum_nonneg (fun j _ => sq_nonneg (h j)))]
  simpa only [Real.norm_eq_abs, sq_abs] using h1

theorem volume_EuBall_lt_top (c : Space) {r : ℝ} (hr : 0 < r) : volume (EuBall c r) < ⊤ := by
  have hsub : EuBall c r ⊆ Metric.ball c r := by
    intro z hz
    have hlt : Esq (z - c) < r ^ 2 := hz
    have h1 : ‖z - c‖ ^ 2 < r ^ 2 := by
      calc ‖z - c‖ ^ 2 ≤ (emag (z - c)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_le_emag (z - c)) 2
        _ = Esq (z - c) := emag_sq _
        _ < r ^ 2 := hlt
    refine Metric.mem_ball.mpr ?_
    rw [dist_eq_norm]
    exact (sq_lt_sq₀ (norm_nonneg _) hr.le).mp h1
  exact (measure_mono hsub).trans_lt (measure_ball_lt_top : volume (Metric.ball c r) < ⊤)

/-! ### Volumen der euklidischen Kugel, Übergangsring, Hölder auf dem Ring -/

/-- Volumen von B(c,r): ∫ 1 = 4πr³/3 (aus `integral_EuBall_radial_mul` und `integral_rpow`). -/
theorem integral_one_EuBall (c : Space) {r : ℝ} (hr : 0 < r) :
    ∫ _z in EuBall c r, (1:ℝ) ∂volume = 4 * Real.pi * r ^ 3 / 3 := by
  have h := integral_EuBall_radial_mul c hr (fun _ : ℝ => (1:ℝ))
  have e1 : (∫ z in EuBall c r, (fun _ : ℝ => (1:ℝ)) (Real.sqrt (Esq (z - c))) ∂volume) =
      ∫ _z in EuBall c r, (1:ℝ) ∂volume :=
    MeasureTheory.setIntegral_congr_ae (measurableSet_EuBall c r) (Eventually.of_forall fun _ _ => rfl)
  have e2 : (∫ t in Ioo (0:ℝ) r, t ^ (2:ℝ) * (fun _ : ℝ => (1:ℝ)) t ∂volume) =
      ∫ t in Ioo (0:ℝ) r, t ^ (2:ℝ) ∂volume :=
    MeasureTheory.setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t _ => mul_one _)
  have e3 : (∫ t in Ioo (0:ℝ) r, t ^ (2:ℝ) ∂volume) = r ^ 3 / 3 := by
    calc ∫ t in Ioo (0:ℝ) r, t ^ (2:ℝ) ∂volume = ∫ t in (0:ℝ)..r, t ^ (2:ℝ) ∂volume :=
        (intervalIntegral_eq_integral_Ioo hr).symm
      _ = r ^ 3 / 3 := by
          rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero,
            show ((2:ℝ) + 1) = ((3:ℕ):ℝ) from by norm_num, Real.rpow_natCast]
          norm_num
  rw [← e1, h, e2, e3]
  ring

theorem measurableSet_EuRing (x : Space) (R : ℝ) : MeasurableSet (EuRing x R) :=
  ((measurableSet_EuBall x R).compl).inter (measurableSet_EuBall x (Real.sqrt 2 * R))

theorem EuRing_subset_EuBall (x : Space) (R : ℝ) : EuRing x R ⊆ EuBall x (Real.sqrt 2 * R) :=
  fun _ hz => hz.2

theorem EuRing_subset_compl (x : Space) (R : ℝ) : EuRing x R ⊆ (EuBall x R)ᶜ :=
  fun _ hz => hz.1

theorem volume_EuRing_lt_top (x : Space) {R : ℝ} (hR : 0 < R) : volume (EuRing x R) < ⊤ :=
  (measure_mono (EuRing_subset_EuBall x R)).trans_lt
    (volume_EuBall_lt_top x (mul_pos (Real.sqrt_pos.2 (show 0 < 2 by norm_num)) hR))

theorem rpow_cube_two_thirds {a : ℝ} (ha : 0 ≤ a) : (a ^ 3) ^ ((2:ℝ) / 3) = a ^ 2 := by
  rw [show (a ^ 3) = a ^ ((3:ℕ):ℝ) from (Real.rpow_natCast a 3).symm, ← Real.rpow_mul ha,
    show ((3:ℕ):ℝ) * ((2:ℝ) / 3) = ((2:ℕ):ℝ) from by norm_num, Real.rpow_natCast]

theorem rpow_sq_half {a : ℝ} (ha : 0 ≤ a) : (a ^ 2) ^ ((1:ℝ) / 2) = a := by
  rw [show (a ^ 2) = a ^ ((2:ℕ):ℝ) from (Real.rpow_natCast a 2).symm, ← Real.rpow_mul ha,
    show ((2:ℕ):ℝ) * ((1:ℝ) / 2) = 1 from by norm_num, Real.rpow_one]

/-- Lokales L²-Wachstum auf der Kugel vom Radius √2·R:
    ∫ u² ≤ (∫u⁶)^{1/3}·(4π/3)^{2/3}·2·R². -/
theorem integral_sq_le_EuBall {u : Space → ℝ} (hu : MemLp u 6 volume) (x : Space) {R : ℝ} (hR : 0 < R) :
    ∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume ≤
      (∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 3) * (4 * Real.pi / 3) ^ ((2:ℝ) / 3) * (Real.sqrt 2) ^ 2 * R ^ 2 := by
  have hhr : 0 < Real.sqrt 2 * R := mul_pos (Real.sqrt_pos.2 (show 0 < 2 by norm_num)) hR
  have h := integral_sq_le_of_memLp_six hu (measurableSet_EuBall x (Real.sqrt 2 * R))
    (volume_EuBall_lt_top x hhr).ne
  rw [integral_one_EuBall x hhr] at h
  refine h.trans (le_of_eq ?_)
  have hpi : (0:ℝ) ≤ 4 * Real.pi / 3 := by positivity
  have h2 : (0:ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have e0 : 4 * Real.pi * (Real.sqrt 2 * R) ^ 3 / 3 =
      ((4 * Real.pi / 3) * (Real.sqrt 2) ^ 3) * R ^ 3 := by
    rw [mul_pow]
    ring
  have e1 : (((4 * Real.pi / 3) * (Real.sqrt 2) ^ 3) * R ^ 3) ^ ((2:ℝ) / 3) =
      ((4 * Real.pi / 3) * (Real.sqrt 2) ^ 3) ^ ((2:ℝ) / 3) * (R ^ 3) ^ ((2:ℝ) / 3) :=
    Real.mul_rpow (by positivity) (pow_nonneg hR.le 3)
  have e2 : ((4 * Real.pi / 3) * (Real.sqrt 2) ^ 3) ^ ((2:ℝ) / 3) =
      (4 * Real.pi / 3) ^ ((2:ℝ) / 3) * ((Real.sqrt 2) ^ 3) ^ ((2:ℝ) / 3) :=
    Real.mul_rpow hpi (pow_nonneg h2 3)
  rw [e0, e1, rpow_cube_two_thirds hR.le, e2, rpow_cube_two_thirds h2]
  ring

theorem rpow_third_half {X : ℝ} (hX : 0 ≤ X) : (X ^ ((1:ℝ) / 3)) ^ ((1:ℝ) / 2) = X ^ ((1:ℝ) / 6) := by
  rw [← Real.rpow_mul hX]
  congr 1
  ring

theorem rpow_twothird_half {X : ℝ} (hX : 0 ≤ X) : (X ^ ((2:ℝ) / 3)) ^ ((1:ℝ) / 2) = X ^ ((1:ℝ) / 3) := by
  rw [← Real.rpow_mul hX]
  congr 1
  ring

/-- Wurzelfassung des lokalen L²-Wachstums: (∫_{B(x,√2R)} u²)^{1/2} ≤ K·R mit
    K = (∫u⁶)^{1/6}·(4π/3)^{1/3}·√2. -/
theorem sqrt_integral_sq_le {u : Space → ℝ} (hu : MemLp u 6 volume) (x : Space) {R : ℝ} (hR : 0 < R) :
    Real.sqrt (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) ≤
      (∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 6) * (4 * Real.pi / 3) ^ ((1:ℝ) / 3) * Real.sqrt 2 * R := by
  have hT : (0:ℝ) ≤ ∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume :=
    setIntegral_nonneg_of_nonneg (measurableSet_EuBall x (Real.sqrt 2 * R)) (fun z => sq_nonneg (u z))
  have hU : (0:ℝ) ≤ ∫ z, (u z) ^ 6 ∂volume := integral_nonneg fun z => show 0 ≤ u z ^ 6 by positivity
  have hpi : (0:ℝ) ≤ 4 * Real.pi / 3 := by positivity
  have hU3 : (0:ℝ) ≤ (∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 3) := Real.rpow_nonneg hU _
  have hP2 : (0:ℝ) ≤ (4 * Real.pi / 3) ^ ((2:ℝ) / 3) := Real.rpow_nonneg hpi _
  have hA1 := mul_nonneg hU3 hP2
  have hA := mul_nonneg hA1 (sq_nonneg (Real.sqrt 2))
  have eA : ((∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 3) * (4 * Real.pi / 3) ^ ((2:ℝ) / 3)) ^ ((1:ℝ) / 2) =
      (∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 6) * (4 * Real.pi / 3) ^ ((1:ℝ) / 3) := by
    rw [Real.mul_rpow hU3 hP2, rpow_third_half hU, rpow_twothird_half hpi]
  rw [show Real.sqrt (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) =
      (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) ^ ((1:ℝ) / 2) from
      Real.sqrt_eq_rpow _]
  calc (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) ^ ((1:ℝ) / 2)
      ≤ (((∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 3) * (4 * Real.pi / 3) ^ ((2:ℝ) / 3) *
            (Real.sqrt 2) ^ 2) * R ^ 2) ^ ((1:ℝ) / 2) :=
        Real.rpow_le_rpow hT (integral_sq_le_EuBall hu x hR) (by norm_num)
    _ = (((∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 3) * (4 * Real.pi / 3) ^ ((2:ℝ) / 3)) ^ ((1:ℝ) / 2) *
          (((Real.sqrt 2) ^ 2) ^ ((1:ℝ) / 2))) * (R ^ 2) ^ ((1:ℝ) / 2) := by
        rw [Real.mul_rpow hA (sq_nonneg R), Real.mul_rpow hA1 (sq_nonneg (Real.sqrt 2))]
    _ = (∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 6) * (4 * Real.pi / 3) ^ ((1:ℝ) / 3) * Real.sqrt 2 * R := by
        rw [eA, rpow_sq_half (Real.sqrt_nonneg 2), rpow_sq_half hR.le]

/-- Monotonie des Mengenintegrals bei nichtnegativem Integranden (Indikatorfassung). -/
theorem setIntegral_le_setIntegral_of_subset {F : Space → ℝ} {S T : Set Space}
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hsub : S ⊆ T) (hF : ∀ z, 0 ≤ F z)
    (hFm : AEStronglyMeasurable F volume) (hI : Integrable (fun z => T.indicator F z)) :
    ∫ z in S, F z ∂volume ≤ ∫ z in T, F z ∂volume := by
  have hpa : ∀ z : Space, |S.indicator F z| ≤ T.indicator F z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hsub hz), abs_of_nonneg (hF z)]
    · rw [Set.indicator_of_notMem hz]
      simpa using Set.indicator_nonneg (fun w _ => hF w) z
  have hpt : ∀ z : Space, S.indicator F z ≤ T.indicator F z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hsub hz)]
    · rw [Set.indicator_of_notMem hz]
      by_cases hz' : z ∈ T
      · rw [Set.indicator_of_mem hz']
        exact hF z
      · rw [Set.indicator_of_notMem hz']
  have hIS : Integrable (fun z => S.indicator F z) :=
    hI.mono' (hFm.indicator hS) (Eventually.of_forall hpa)
  rw [← MeasureTheory.integral_indicator (f := F) hS, ← MeasureTheory.integral_indicator (f := F) hT]
  exact integral_mono_ae hIS hI (Eventually.of_forall hpt)

theorem aestronglyMeasurable_newton_sq_shift (x : Space) :
    AEStronglyMeasurable (fun z => Nk (x - z) ^ (2:ℝ)) volume :=
  (Real.continuous_rpow_const (q := (2:ℝ)) (by norm_num)).comp_aestronglyMeasurable
    (aestronglyMeasurable_Nk_shift x)

theorem aestronglyMeasurable_abs {u : Space → ℝ} (hu : MemLp u 6 volume) :
    AEStronglyMeasurable (fun z => |u z|) volume :=
  (continuous_abs : Continuous (fun y : ℝ => |y|)).comp_aestronglyMeasurable hu.aestronglyMeasurable

theorem aestronglyMeasurable_abs_sq {u : Space → ℝ} (hu : MemLp u 6 volume) :
    AEStronglyMeasurable (fun z => |u z| ^ (2:ℝ)) volume :=
  (Real.continuous_rpow_const (q := (2:ℝ)) (by norm_num)).comp_aestronglyMeasurable
    (aestronglyMeasurable_abs hu)

theorem integrable_ring_newton_sq (x : Space) {R : ℝ} (hR : 0 < R) :
    Integrable (fun z => (EuRing x R).indicator (fun z => Nk (x - z) ^ (2:ℝ)) z) :=
  (integrable_newton_compl_pow x hR).mono'
    ((aestronglyMeasurable_newton_sq_shift x).indicator (measurableSet_EuRing x R))
    (Eventually.of_forall fun z => by
      by_cases hz : z ∈ EuRing x R
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (EuRing_subset_compl x R hz)]
        exact (abs_of_nonneg (Real.rpow_nonneg (Nk_nonneg (x - z)) _)).le
      · rw [Set.indicator_of_notMem hz]
        simpa using Set.indicator_nonneg
          (fun w _ => Real.rpow_nonneg (Nk_nonneg (x - w)) (2:ℝ)) z)

theorem integrable_ring_abs_sq {u : Space → ℝ} (hu : MemLp u 6 volume) (x : Space) {R : ℝ} (hR : 0 < R) :
    Integrable (fun z => (EuRing x R).indicator (fun z => |u z| ^ (2:ℝ)) z) := by
  refine integrable_congr_pointwise ?_ (integrable_indicator_sq_of_memLp_six hu
    (measurableSet_EuRing x R) (volume_EuRing_lt_top x hR).ne)
  intro z
  by_cases hz : z ∈ EuRing x R
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.rpow_two, sq_abs]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]

theorem integrable_ring_newton_abs {u : Space → ℝ} (hu : MemLp u 6 volume) (x : Space) {R : ℝ} (hR : 0 < R) :
    Integrable (fun z => (EuRing x R).indicator (fun z => Nk (x - z) * |u z|) z) :=
  integrable_indicator_mul (measurableSet_EuRing x R) (f := fun z => Nk (x - z)) (g := fun z => |u z|)
    (fun z => Nk_nonneg (x - z)) (fun z => abs_nonneg (u z)) (aestronglyMeasurable_Nk_shift x)
    (aestronglyMeasurable_abs hu) (by norm_num) (by norm_num) (integrable_ring_newton_sq x hR)
    (integrable_ring_abs_sq hu x hR) holderConjugate_two_two

/-- Hölder (2,2) auf dem Ring: ∫_{Ring} N(x−z)|u(z)| dz ≤ (4π/R)^{1/2}·(∫_{B(x,√2R)} u²)^{1/2}. -/
theorem integral_newton_abs_le_ring {u : Space → ℝ} (hu : MemLp u 6 volume) (x : Space) {R : ℝ} (hR : 0 < R) :
    ∫ z in EuRing x R, Nk (x - z) * |u z| ∂volume ≤
      (4 * Real.pi / R) ^ ((1:ℝ) / 2) * Real.sqrt (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) := by
  have hS := measurableSet_EuRing x R
  have hSB := measurableSet_EuBall x (Real.sqrt 2 * R)
  have hhr : 0 < Real.sqrt 2 * R := mul_pos (Real.sqrt_pos.2 (show 0 < 2 by norm_num)) hR
  have hIU : Integrable (fun z => (EuBall x (Real.sqrt 2 * R)).indicator (fun z => |u z| ^ (2:ℝ)) z) := by
    refine integrable_congr_pointwise ?_ (integrable_indicator_sq_of_memLp_six hu
      hSB (volume_EuBall_lt_top x hhr).ne)
    intro z
    by_cases hz : z ∈ EuBall x (Real.sqrt 2 * R)
    · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, Real.rpow_two, sq_abs]
    · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz]
  have eBall : (∫ z in EuBall x (Real.sqrt 2 * R), |u z| ^ (2:ℝ) ∂volume) =
      ∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume :=
    MeasureTheory.setIntegral_congr_ae hSB (Eventually.of_forall fun z _ => by
      rw [Real.rpow_two, sq_abs])
  have b1 : (∫ z in EuRing x R, Nk (x - z) ^ (2:ℝ) ∂volume) ≤ 4 * Real.pi / R := by
    refine le_trans (setIntegral_le_setIntegral_of_subset hS ((measurableSet_EuBall x R).compl)
      (EuRing_subset_compl x R) (fun z => Real.rpow_nonneg (Nk_nonneg (x - z)) _)
      (aestronglyMeasurable_newton_sq_shift x) (integrable_newton_compl_pow x hR)) ?_
    rw [show (∫ z in (EuBall x R)ᶜ, Nk (x - z) ^ (2:ℝ) ∂volume) =
      ∫ z in (EuBall x R)ᶜ, (Esq (z - x)) ^ (-(2:ℝ)) ∂volume from
      MeasureTheory.setIntegral_congr_ae ((measurableSet_EuBall x R).compl)
        (Eventually.of_forall fun z _ => by rw [Nk_sq, Esq_sub_comm])]
    exact (integral_compl_EuBall_kernel x hR).le
  have b2 : (∫ z in EuRing x R, |u z| ^ (2:ℝ) ∂volume) ≤
      ∫ z in EuBall x (Real.sqrt 2 * R), |u z| ^ (2:ℝ) ∂volume :=
    setIntegral_le_setIntegral_of_subset hS hSB (EuRing_subset_EuBall x R)
      (fun z => Real.rpow_nonneg (abs_nonneg (u z)) _) (aestronglyMeasurable_abs_sq hu) hIU
  have hH := holder_set hS (f := fun z => Nk (x - z)) (g := fun z => |u z|)
    (fun z => Nk_nonneg (x - z)) (fun z => abs_nonneg (u z)) (aestronglyMeasurable_Nk_shift x)
    (aestronglyMeasurable_abs hu) (by norm_num) (by norm_num) holderConjugate_two_two
    (integrable_ring_newton_sq x hR) (integrable_ring_abs_sq hu x hR)
  have hN0 : (0:ℝ) ≤ ∫ z in EuRing x R, Nk (x - z) ^ (2:ℝ) ∂volume :=
    setIntegral_nonneg_of_nonneg hS (fun z => Real.rpow_nonneg (Nk_nonneg (x - z)) _)
  have hU0 : (0:ℝ) ≤ ∫ z in EuRing x R, |u z| ^ (2:ℝ) ∂volume :=
    setIntegral_nonneg_of_nonneg hS (fun z => Real.rpow_nonneg (abs_nonneg (u z)) _)
  refine le_trans hH ?_
  have h1 : (∫ z in EuRing x R, Nk (x - z) ^ (2:ℝ) ∂volume) ^ ((1:ℝ) / 2) ≤
      (4 * Real.pi / R) ^ ((1:ℝ) / 2) := Real.rpow_le_rpow hN0 b1 (by norm_num)
  have h2 : (∫ z in EuRing x R, |u z| ^ (2:ℝ) ∂volume) ^ ((1:ℝ) / 2) ≤
      (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) ^ ((1:ℝ) / 2) :=
    (Real.rpow_le_rpow hU0 b2 (by norm_num)).trans
      (le_of_eq (congrArg (fun t : ℝ => t ^ ((1:ℝ) / 2)) eBall))
  calc (∫ z in EuRing x R, Nk (x - z) ^ (2:ℝ) ∂volume) ^ ((1:ℝ) / 2) *
        (∫ z in EuRing x R, |u z| ^ (2:ℝ) ∂volume) ^ ((1:ℝ) / 2)
      ≤ (4 * Real.pi / R) ^ ((1:ℝ) / 2) *
        (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) ^ ((1:ℝ) / 2) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hU0 _) (by positivity)
    _ = (4 * Real.pi / R) ^ ((1:ℝ) / 2) *
        Real.sqrt (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) := by
        rw [show Real.sqrt (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) =
          (∫ z in EuBall x (Real.sqrt 2 * R), (u z) ^ 2 ∂volume) ^ ((1:ℝ) / 2) from
          Real.sqrt_eq_rpow _]

/-! ### Dreiecksungleichung für emag, Majorante der Darstellungsformel -/

theorem Gmag_nonneg (g : Fin 3 → Space → ℝ) (z : Space) : 0 ≤ Gmag g z := Real.sqrt_nonneg _

theorem emag_mul_const (c : ℝ) (g : Fin 3 → ℝ) : emag (fun i => g i * c) = |c| * emag g := by
  have e : (∑ i, (g i * c) ^ 2) = c ^ 2 * ∑ i, (g i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_pow]; ring
  show Real.sqrt (∑ i, (g i * c) ^ 2) = |c| * Real.sqrt (∑ i, (g i) ^ 2)
  rw [e, Real.sqrt_mul (sq_nonneg c), sqrt_sq_eq_abs]

/-- Dreiecksungleichung für den euklidischen Betrag (Cauchy–Schwarz, `abs_sum_mul_le`). -/
theorem emag_add_le (a b : Space) : emag (fun i => a i + b i) ≤ emag a + emag b := by
  have hS : (0:ℝ) ≤ emag a + emag b := add_nonneg (emag_nonneg a) (emag_nonneg b)
  have hsum : (0:ℝ) ≤ ∑ i, (a i + b i) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  show Real.sqrt (∑ i, (a i + b i) ^ 2) ≤ emag a + emag b
  refine (Real.sqrt_le_left hS).2 ?_
  have hCS : (∑ i, a i * b i) ≤ emag a * emag b := le_trans (le_abs_self _) (abs_sum_mul_le a b)
  have eR : (∑ i, (a i + b i) ^ 2) = (∑ i, (a i) ^ 2) + 2 * (∑ i, a i * b i) + (∑ i, (b i) ^ 2) := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  have eL : (emag a + emag b) ^ 2 = (∑ i, (a i) ^ 2) + 2 * (emag a * emag b) + (∑ i, (b i) ^ 2) := by
    calc (emag a + emag b) ^ 2 = (emag a) ^ 2 + 2 * (emag a * emag b) + (emag b) ^ 2 := by ring
      _ = _ := by rw [emag_sq, emag_sq]
  rw [eL, eR]
  linarith [mul_le_mul_of_nonneg_left hCS (show (0:ℝ) ≤ 2 by norm_num)]

/-- Produktregel und Abschätzung: |∇(u·η_R)(z)| ≤ |g(z)| + |u(z)|·(3√2/R)·1_Ring(z). -/
theorem emag_grad_w_le (x : Space) {R : ℝ} (hR : 0 < R) (z : Space) {g : Fin 3 → Space → ℝ}
    {u : Space → ℝ}
    (h : ∀ (i : Fin 3) (z : Space), fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      g i z * cut x R z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :
    emag (fun i => fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))) ≤
      Gmag g z + |u z| * ((3 * Real.sqrt 2 / R) * (EuRing x R).indicator (fun _ => (1:ℝ)) z) := by
  have e : (fun i => fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))) =
      fun i => cut x R z * g i z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)) := by
    funext i
    show fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      cut x R z * g i z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))
    rw [h i z]
    ring
  rw [e]
  calc emag (fun i => cut x R z * g i z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)))
      ≤ emag (fun i => cut x R z * g i z) +
          emag (fun i => u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :=
        emag_add_le _ _
    _ = |cut x R z| * Gmag g z + |u z| * emag (gradCut x R z) := by
        show emag (fun i => cut x R z * g i z) +
            emag (fun i => u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) =
          |cut x R z| * Gmag g z +
            |u z| * emag (fun i => fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)))
        rw [emag_smul, emag_smul, emag_grad]
    _ ≤ Gmag g z + |u z| * ((3 * Real.sqrt 2 / R) * (EuRing x R).indicator (fun _ => (1:ℝ)) z) := by
        refine add_le_add ?_
          (mul_le_mul_of_nonneg_left (emag_gradCut_le_indicator x hR z) (abs_nonneg (u z)))
        rw [abs_of_nonneg (cut_nonneg x R z)]
        simpa using mul_le_mul_of_nonneg_right (cut_le_one x R z) (Gmag_nonneg g z)

theorem indicator_newton_abs_eq (x : Space) (R : ℝ) {u : Space → ℝ} (z : Space) :
    (EuRing x R).indicator (fun _ => (1:ℝ)) z * (Nk (x - z) * |u z|) =
      (EuRing x R).indicator (fun z => Nk (x - z) * |u z|) z := by
  by_cases hz : z ∈ EuRing x R
  · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, one_mul]
  · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul]

/-- **Abschätzung der Darstellungsformel.** Für R ≥ ε > 0:
    |∫ κ_ε(x−z)·u·η_R| ≤ (1/4π)·(∫ N(x−z)|g| + (3√2/R)·∫_Ring N(x−z)|u|). -/
theorem abs_repr_le {u : Space → ℝ} {g : Fin 3 → Space → ℝ} (hu : MemLp u 6 volume)
    (hdu : Differentiable ℝ u) (hg2 : ∀ i, MemLp (g i) 2 volume) (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG2 : Integrable (fun z => gnormSq g z)) (hG4 : Integrable (fun z => (gnormSq g z) ^ 2))
    (x : Space) {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : ε ≤ R)
    (h : ∀ (i : Fin 3) (z : Space), fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      g i z * cut x R z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :
    |∫ z, coneK ε (x - z) * (u z * cut x R z) ∂volume| ≤
      (1 / (4 * Real.pi)) * ∫ z, Nk (x - z) * Gmag g z ∂volume +
      (1 / (4 * Real.pi)) * ((3 * Real.sqrt 2 / R) * ∫ z in EuRing x R, Nk (x - z) * |u z| ∂volume) := by
  have hR0 : 0 < R := lt_of_lt_of_le hε hR
  have hPt : ∀ z : Space,
      |∑ i, Gpot ε i (x - z) * fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))| ≤
        (1 / (4 * Real.pi)) * (Nk (x - z) * Gmag g z) +
        (1 / (4 * Real.pi)) * ((3 * Real.sqrt 2 / R) *
          ((EuRing x R).indicator (fun z => Nk (x - z) * |u z|) z)) := by
    intro z
    calc |∑ i, Gpot ε i (x - z) * fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))|
        ≤ (1 / (4 * Real.pi)) * Nk (x - z) *
            emag (fun i => fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))) :=
          abs_dotG_le ε hε (x - z)
            (fun i => fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)))
      _ ≤ (1 / (4 * Real.pi)) * Nk (x - z) *
            (Gmag g z + |u z| * ((3 * Real.sqrt 2 / R) * (EuRing x R).indicator (fun _ => (1:ℝ)) z)) :=
          mul_le_mul_of_nonneg_left (emag_grad_w_le x hR0 z h)
            (mul_nonneg (by positivity) (Nk_nonneg (x - z)))
      _ = (1 / (4 * Real.pi)) * (Nk (x - z) * Gmag g z) +
            (1 / (4 * Real.pi)) * ((3 * Real.sqrt 2 / R) *
              ((EuRing x R).indicator (fun z => Nk (x - z) * |u z|) z)) := by
            rw [← indicator_newton_abs_eq x R z]
            ring
  have hPhi : Integrable (fun z => Nk (x - z) * Gmag g z) :=
    integrable_newton_mul x (r := 1) (by norm_num) hg hG2 hG4
  have hRingI : Integrable (fun z => (EuRing x R).indicator (fun z => Nk (x - z) * |u z|) z) :=
    integrable_ring_newton_abs hu x hR0
  have hM : Integrable (fun z => (1 / (4 * Real.pi)) * (Nk (x - z) * Gmag g z) +
      (1 / (4 * Real.pi)) * ((3 * Real.sqrt 2 / R) *
        ((EuRing x R).indicator (fun z => Nk (x - z) * |u z|) z))) :=
    (hPhi.const_mul (1 / (4 * Real.pi))).add
      ((hRingI.const_mul (3 * Real.sqrt 2 / R)).const_mul (1 / (4 * Real.pi)))
  have hDint : Integrable (fun z => ∑ i, Gpot ε i (x - z) *
      fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))) :=
    integrable_finsetSum Finset.univ (fun i _ => integrable_gpot_w hu hg2 x ε hR0 i (h i))
  have hMono : (∫ z, |∑ i, Gpot ε i (x - z) *
        fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))| ∂volume) ≤
      ∫ z, (1 / (4 * Real.pi)) * (Nk (x - z) * Gmag g z) +
        (1 / (4 * Real.pi)) * ((3 * Real.sqrt 2 / R) *
          ((EuRing x R).indicator (fun z => Nk (x - z) * |u z|) z)) ∂volume :=
    integral_mono_ae hDint.abs hM (Eventually.of_forall hPt)
  have hEq : (∫ z, (1 / (4 * Real.pi)) * (Nk (x - z) * Gmag g z) +
        (1 / (4 * Real.pi)) * ((3 * Real.sqrt 2 / R) *
          ((EuRing x R).indicator (fun z => Nk (x - z) * |u z|) z)) ∂volume) =
      (1 / (4 * Real.pi)) * ∫ z, Nk (x - z) * Gmag g z ∂volume +
      (1 / (4 * Real.pi)) * ((3 * Real.sqrt 2 / R) * ∫ z in EuRing x R, Nk (x - z) * |u z| ∂volume) := by
    rw [integral_add (hPhi.const_mul (1 / (4 * Real.pi)))
        ((hRingI.const_mul (3 * Real.sqrt 2 / R)).const_mul (1 / (4 * Real.pi))),
      integral_const_mul, integral_const_mul, integral_const_mul,
      ← MeasureTheory.integral_indicator (f := fun z => Nk (x - z) * |u z|) (measurableSet_EuRing x R)]
  rw [repr_cut_sum hu hdu hg2 x hε hR0 h,
    ← integral_finsetSum Finset.univ (fun i _ => integrable_gpot_w hu hg2 x ε hR0 i (h i))]
  calc |∫ z, ∑ i, Gpot ε i (x - z) * fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) ∂volume|
      ≤ ∫ z, |∑ i, Gpot ε i (x - z) * fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))| ∂volume := by
        have hN : ‖∫ z, ∑ i, Gpot ε i (x - z) *
            fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) ∂volume‖ ≤
            ∫ z, ‖∑ i, Gpot ε i (x - z) *
              fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ))‖ ∂volume :=
          norm_integral_le_integral_norm (fun z => ∑ i, Gpot ε i (x - z) *
            fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)))
        simpa only [Real.norm_eq_abs] using hN
    _ ≤ _ := hMono
    _ = _ := hEq

/-! ### Schritt R und Schritt ε: 4π|u(x)| ≤ ∫ N(x−z)|g(z)| dz -/

theorem le_sqrt_of_sq_le {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 ≤ b) : a ≤ Real.sqrt b :=
  (Real.le_sqrt ha (h.trans' (sq_nonneg a))).2 h

/-- Der Fehlerterm E(R) = (3√2/R)·(4π/R)^{1/2}·K·R wird für große R beliebig klein (K ≥ 0). -/
theorem exists_cut_radius {K : ℝ} (hK : 0 ≤ K) {ε : ℝ} {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ε ≤ R ∧ 1 ≤ R ∧
      (3 * Real.sqrt 2 / R) * (Real.sqrt (4 * Real.pi / R) * (K * R)) ≤ η := by
  set C : ℝ := (3 * Real.sqrt 2) * (Real.sqrt (4 * Real.pi) * K) with hCdef
  set Rm : ℝ := max ε (max 1 ((C / η) ^ 2)) with hRm
  have hRε : ε ≤ Rm := le_max_left ε (max 1 ((C / η) ^ 2))
  have hR1 : (1:ℝ) ≤ Rm :=
    le_trans (le_max_left 1 ((C / η) ^ 2)) (le_max_right ε (max 1 ((C / η) ^ 2)))
  refine ⟨Rm, hRε, hR1, ?_⟩
  have hRpos : 0 < Rm := lt_of_lt_of_le (by norm_num) hR1
  have hsq : C / η ≤ Real.sqrt Rm :=
    le_sqrt_of_sq_le (div_nonneg (by positivity) hη.le)
      ((le_max_right (1:ℝ) ((C / η) ^ 2)).trans (le_max_right ε (max 1 ((C / η) ^ 2))))
  rw [Real.sqrt_div (by positivity : (0:ℝ) ≤ 4 * Real.pi)]
  have e : (3 * Real.sqrt 2 / Rm) * (Real.sqrt (4 * Real.pi) / Real.sqrt Rm * (K * Rm)) =
      C / Real.sqrt Rm := by
    rw [hCdef]
    field_simp [hRpos.ne']
  rw [e, div_le_iff₀ (Real.sqrt_pos.2 hRpos)]
  calc C = η * (C / η) := by field_simp
    _ ≤ η * Real.sqrt Rm := mul_le_mul_of_nonneg_left hsq hη.le

/-- Schritt R mit explizitem Fehlerterm: für R ≥ ε > 0 ist
    4π|moll u κ_ε x| ≤ Φ(x) + (3√2/R)·(4π/R)^{1/2}·K·R  mit K = (4π/3)^{1/3}·√2·(∫u⁶)^{1/6}. -/
theorem four_pi_moll_le_with_error {u : Space → ℝ} {g : Fin 3 → Space → ℝ} (hu : MemLp u 6 volume)
    (hdu : Differentiable ℝ u) (hg2 : ∀ i, MemLp (g i) 2 volume) (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG2 : Integrable (fun z => gnormSq g z)) (hG4 : Integrable (fun z => (gnormSq g z) ^ 2))
    (x : Space) {ε : ℝ} (hε : 0 < ε) {R : ℝ} (hR : ε ≤ R)
    (h : ∀ (i : Fin 3) (z : Space), fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      g i z * cut x R z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ))) :
    4 * Real.pi * |moll u (coneK ε) x| ≤ ∫ z, Nk (x - z) * Gmag g z ∂volume +
      (3 * Real.sqrt 2 / R) * (Real.sqrt (4 * Real.pi / R) *
        ((∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 6) * (4 * Real.pi / 3) ^ ((1:ℝ) / 3) * Real.sqrt 2 * R)) := by
  have hR0 : 0 < R := lt_of_lt_of_le hε hR
  have hm : moll u (coneK ε) x = ∫ z, coneK ε (x - z) * (u z * cut x R z) ∂volume := by
    show (∫ z, u z * coneK ε (x - z) ∂volume) = _
    rw [integral_coneK_cut x hε hR]
  rw [hm]
  have hA := abs_repr_le hu hdu hg2 hg hG2 hG4 x hε hR h
  have hJ := integral_newton_abs_le_ring hu x hR0
  have hK := sqrt_integral_sq_le hu x hR0
  have hU : (0:ℝ) ≤ ∫ z, (u z) ^ 6 ∂volume := integral_nonneg fun z => show 0 ≤ u z ^ 6 by positivity
  have hS0 : (0:ℝ) ≤ Real.sqrt (4 * Real.pi / R) := Real.sqrt_nonneg _
  have hJ' : (∫ z in EuRing x R, Nk (x - z) * |u z| ∂volume) ≤
      Real.sqrt (4 * Real.pi / R) *
        ((∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 6) * (4 * Real.pi / 3) ^ ((1:ℝ) / 3) * Real.sqrt 2 * R) := by
    refine hJ.trans ?_
    rw [show (4 * Real.pi / R) ^ ((1:ℝ) / 2) = Real.sqrt (4 * Real.pi / R) from
      (Real.sqrt_eq_rpow _).symm]
    exact mul_le_mul_of_nonneg_left hK hS0
  calc 4 * Real.pi * |∫ z, coneK ε (x - z) * (u z * cut x R z) ∂volume|
      ≤ 4 * Real.pi * ((1 / (4 * Real.pi)) * ∫ z, Nk (x - z) * Gmag g z ∂volume +
        (1 / (4 * Real.pi)) * ((3 * Real.sqrt 2 / R) * ∫ z in EuRing x R, Nk (x - z) * |u z| ∂volume)) :=
        mul_le_mul_of_nonneg_left hA (by positivity)
    _ = ∫ z, Nk (x - z) * Gmag g z ∂volume +
        (3 * Real.sqrt 2 / R) * ∫ z in EuRing x R, Nk (x - z) * |u z| ∂volume := by
        have hpi : (4:ℝ) * Real.pi ≠ 0 := by positivity
        field_simp [hpi, hR0.ne']
    _ ≤ ∫ z, Nk (x - z) * Gmag g z ∂volume +
        (3 * Real.sqrt 2 / R) * (Real.sqrt (4 * Real.pi / R) *
          ((∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 6) * (4 * Real.pi / 3) ^ ((1:ℝ) / 3) * Real.sqrt 2 * R)) :=
        add_le_add (le_refl _)
          (mul_le_mul_of_nonneg_left hJ' (show (0:ℝ) ≤ 3 * Real.sqrt 2 / R by positivity))

/-- Schritt R: der Fehlerterm fällt weg; für jedes ε > 0 ist 4π|moll u κ_ε x| ≤ Φ(x). -/
theorem four_pi_moll_le_newton {u : Space → ℝ} {g : Fin 3 → Space → ℝ} (hu : MemLp u 6 volume)
    (hdu : Differentiable ℝ u) (hgu : ∀ (i : Fin 3) (z : Space), fderiv ℝ u z (Pi.single i (1:ℝ)) = g i z)
    (hg2 : ∀ i, MemLp (g i) 2 volume) (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG2 : Integrable (fun z => gnormSq g z)) (hG4 : Integrable (fun z => (gnormSq g z) ^ 2))
    (x : Space) {ε : ℝ} (hε : 0 < ε) :
    4 * Real.pi * |moll u (coneK ε) x| ≤ ∫ z, Nk (x - z) * Gmag g z ∂volume := by
  have hU : (0:ℝ) ≤ ∫ z, (u z) ^ 6 ∂volume := integral_nonneg fun z => show 0 ≤ u z ^ 6 by positivity
  have hK0 : (0:ℝ) ≤ (∫ z, (u z) ^ 6 ∂volume) ^ ((1:ℝ) / 6) * (4 * Real.pi / 3) ^ ((1:ℝ) / 3) * Real.sqrt 2 := by
    positivity
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  obtain ⟨R, hRε, _hR1, hRη⟩ := exists_cut_radius (ε := ε) hK0 hη
  have hprod : ∀ (i : Fin 3) (z : Space), fderiv ℝ (fun z => u z * cut x R z) z (Pi.single i (1:ℝ)) =
      g i z * cut x R z + u z * fderiv ℝ (cut x R) z (Pi.single i (1:ℝ)) := by
    intro i z
    rw [fderiv_w_apply hdu x R i z, hgu i z]
  have hmain := four_pi_moll_le_with_error hu hdu hg2 hg hG2 hG4 x hε hRε hprod
  linarith

/-- Schritt ε: für stetiges u und jedes δ > 0 gibt es ε > 0 mit |moll u κ_ε x − u(x)| ≤ δ. -/
theorem exists_cone_tol {u : Space → ℝ} (hu : MemLp u 6 volume) (hdu : Differentiable ℝ u) (x : Space)
    {δ : ℝ} (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ |moll u (coneK ε) x - u x| ≤ δ := by
  obtain ⟨ρ, hρ, hρu⟩ := Metric.continuousAt_iff.mp (hdu x).continuousAt δ hδ
  refine ⟨ρ / 2, by positivity, ?_⟩
  refine abs_moll_sub_le_of_memLp_six (continuous_coneK (ρ / 2) (by positivity))
    (coneK_hasCompactSupport (ρ / 2) (by positivity))
    (coneK_nonneg (ρ / 2) (by positivity)) (integral_coneK (ρ / 2) (by positivity))
    (r := ρ / 2) (fun z hz => coneK_eq_zero_of_norm_gt (by positivity) hz) hu x ?_
  intro y hy
  have hdist : dist y x < ρ := by
    rw [dist_comm y x, dist_eq_norm]
    linarith
  have h1 := hρu hdist
  rw [Real.dist_eq] at h1
  exact h1.le

/-- **Satz N (Punktversion).** Für differenzierbares u ∈ L⁶ mit klassischem Gradienten g
    (gᵢ ∈ L², |g| ∈ L² ∩ L⁴) gilt in jedem Punkt x: 4π|u(x)| ≤ ∫ N(x−z)|g(z)| dz. -/
theorem four_pi_abs_le_newton {u : Space → ℝ} {g : Fin 3 → Space → ℝ} (hu : MemLp u 6 volume)
    (hdu : Differentiable ℝ u) (hgu : ∀ (i : Fin 3) (z : Space), fderiv ℝ u z (Pi.single i (1:ℝ)) = g i z)
    (hg2 : ∀ i, MemLp (g i) 2 volume) (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG2 : Integrable (fun z => gnormSq g z)) (hG4 : Integrable (fun z => (gnormSq g z) ^ 2))
    (x : Space) : 4 * Real.pi * |u x| ≤ ∫ z, Nk (x - z) * Gmag g z ∂volume := by
  refine le_of_forall_pos_le_add (fun η hη => ?_)
  obtain ⟨ε, hε, hδε⟩ := exists_cone_tol hu hdu x (δ := η / (4 * Real.pi)) (by positivity)
  have hstep := four_pi_moll_le_newton hu hdu hgu hg2 hg hG2 hG4 x hε
  have h1 : |u x| ≤ |moll u (coneK ε) x| + |moll u (coneK ε) x - u x| := by
    have h := abs_sub (moll u (coneK ε) x) (moll u (coneK ε) x - u x)
    rwa [sub_sub_cancel] at h
  have h2 : 4 * Real.pi * |u x| ≤
      4 * Real.pi * |moll u (coneK ε) x| + 4 * Real.pi * |moll u (coneK ε) x - u x| := by
    calc 4 * Real.pi * |u x| ≤ 4 * Real.pi * (|moll u (coneK ε) x| + |moll u (coneK ε) x - u x|) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have h3 : 4 * Real.pi * |moll u (coneK ε) x - u x| ≤ 4 * Real.pi * (η / (4 * Real.pi)) :=
    mul_le_mul_of_nonneg_left hδε (by positivity)
  have h4 : 4 * Real.pi * (η / (4 * Real.pi)) = η := by field_simp
  linarith

/-! ### Stufe H-b, Teil 1: Mollifikation (Jensen für gerade Potenzen, L⁶-Erhalt, Vektor-Jensen) -/

/-- **Punktweises Jensen für die Mollifikation.** Ist `n` gerade, der Kern stetig, nichtnegativ,
    außerhalb einer Kugel null und von Masse 1, und sind `f·κ(x − ·)` sowie `fⁿ·κ(x − ·)`
    integrierbar, so gilt `(M_κ f)(x)ⁿ ≤ M_κ (fⁿ)(x)` – auf dem Wahrscheinlichkeitsmaß mit
    Dichte `κ(x − ·)` (Mathlib: `ConvexOn.map_integral_le`, `Even.convexOn_pow`). -/
theorem moll_pow_le (n : ℕ) (hn : Even n) {κ : Space → ℝ} (hκc : Continuous κ)
    {r : ℝ} (hr : ∀ z, r < ‖z‖ → κ z = 0) (hκn : ∀ z, 0 ≤ κ z)
    (hint : ∫ z, κ z ∂volume = 1) (f : Space → ℝ) (x : Space)
    (hB : Integrable (fun z => f z * κ (x - z)))
    (hA : Integrable (fun z => (f z) ^ n * κ (x - z))) :
    (moll f κ x) ^ n ≤ moll (fun z => (f z) ^ n) κ x := by
  have hkin : Integrable (fun z => κ (x - z)) :=
    (kern_shift_continuous hκc x).integrable_of_hasCompactSupport (kern_shift_hasCompactSupport hr x)
  have hdenm : AEMeasurable (fun z => ENNReal.ofReal (κ (x - z))) volume :=
    ((kern_shift_continuous hκc x).measurable.ennreal_ofReal).aemeasurable
  have hdenlt : ∀ᵐ z ∂volume, ENNReal.ofReal (κ (x - z)) < (⊤ : ℝ≥0∞) :=
    Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top
  have htoR : ∀ z, (ENNReal.ofReal (κ (x - z))).toReal = κ (x - z) :=
    fun z => ENNReal.toReal_ofReal (hκn (x - z))
  have hintw : ∫ z, κ (x - z) ∂volume = 1 := by rw [integral_sub_left_eq x κ]; exact hint
  -- Wahrscheinlichkeitsmaß mit Dichte z ↦ κ(x − z)
  set ν : MeasureTheory.Measure Space := volume.withDensity (fun z => ENNReal.ofReal (κ (x - z))) with hν
  have hprob : MeasureTheory.IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    show ν Set.univ = 1
    rw [hν, MeasureTheory.withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hkin
        (Filter.Eventually.of_forall fun z => hκn (x - z)), hintw, ENNReal.ofReal_one]
  have hBν : Integrable (fun z => f z) ν := by
    rw [hν, MeasureTheory.integrable_withDensity_iff_integrable_smul₀' hdenm hdenlt]
    refine (integrable_congr (Filter.Eventually.of_forall fun z => ?_)).mp hB
    simp only [htoR, smul_eq_mul]
    ring
  have hAν : Integrable (fun z => (f z) ^ n) ν := by
    rw [hν, MeasureTheory.integrable_withDensity_iff_integrable_smul₀' hdenm hdenlt]
    refine (integrable_congr (Filter.Eventually.of_forall fun z => ?_)).mp hA
    simp only [htoR, smul_eq_mul]
    ring
  -- Jensen für die konvexe Funktion t ↦ tⁿ
  have hj := (Even.convexOn_pow (n := n) hn : ConvexOn ℝ (Set.univ : Set ℝ) fun t : ℝ => t ^ n)
    |>.map_integral_le (μ := ν) (f := f) (continuous_id.pow n).continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun z => Set.mem_univ _) hBν hAν
  have heq1 : (∫ z, f z ∂ν) = moll f κ x := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hdenm hdenlt f]
    unfold moll
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
      simp only [htoR, smul_eq_mul]; ring)
  have heq2 : (∫ z, (f z) ^ n ∂ν) = moll (fun z => (f z) ^ n) κ x := by
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hdenm hdenlt (fun z => (f z) ^ n)]
    unfold moll
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
      simp only [htoR, smul_eq_mul]; ring)
  rw [heq1, heq2] at hj
  exact hj

/-- Aus ∫|v|⁶ < ∞ und Messbarkeit folgt v ∈ L⁶ (Umrechnung `Real.rpow_natCast`). -/
theorem memLp_six_of_integrable {v : Space → ℝ} (hv : AEStronglyMeasurable v volume)
    (h6 : Integrable (fun x => |v x| ^ 6)) : MemLp v 6 volume := by
  have h0 : Integrable (fun x => ‖v x‖ ^ ((6 : ℝ≥0∞)).toReal) := by
    norm_num
    exact h6
  exact (integrable_norm_rpow_iff hv (by simp) (by simp)).mp h0

/-- **L⁶-Erhalt der Mollifikation (Young (6,1)).** Für v ∈ L⁶ liegt M_κ v wieder in L⁶, und
    ∫ (M_κ v)⁶ ≤ ∫ v⁶. Beweis: punktweites Jensen (n = 6), dann Fubini (`integral_moll_eq`). -/
theorem memLp_six_moll {v : Space → ℝ} {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hks : HasCompactSupport κ) (hκn : ∀ z, 0 ≤ κ z) (hint : ∫ z, κ z ∂volume = 1)
    (hv : MemLp v 6 volume) :
    MemLp (moll v κ) 6 volume ∧ ∫ x, (moll v κ x) ^ 6 ∂volume ≤ ∫ x, (v x) ^ 6 ∂volume := by
  obtain ⟨r, hr⟩ := exists_radius_of_compactSupport hks
  have hκc : Continuous κ := hκ.continuous
  have hv6 : Integrable (fun z => (v z) ^ 6) := integrable_pow_six_of_memLp_six hv
  obtain ⟨hMint, hMeq⟩ := integral_moll_eq hκc hks hκn hint hv6
  have hP : ∀ x : Space, (moll v κ x) ^ 6 ≤ moll (fun z => (v z) ^ 6) κ x := by
    intro x
    exact moll_pow_le 6 (by decide) hκc hr hκn hint v x
      (integrable_memLp_six_mul_compact hv (kern_shift_continuous hκc x)
        (kern_shift_hasCompactSupport hr x))
      ((memLp_one_iff_integrable).mpr hv6 |>.integrable_mul
        (continuous_memLp_of_compact (kern_shift_continuous hκc x)
          (kern_shift_hasCompactSupport hr x) ⊤))
  have hgloc : LocallyIntegrable v volume := hv.locallyIntegrable (by norm_num)
  have hcont : Continuous (moll v κ) := continuous_moll hκ hks hgloc
  have hint6 : Integrable (fun x => (moll v κ x) ^ 6) := by
    refine Integrable.mono' hMint ((hcont.pow 6).aestronglyMeasurable) ?_
    filter_upwards [Filter.Eventually.of_forall hP] with x hx
    rw [Real.norm_eq_abs, abs_pow, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (moll v κ x) ^ 6)]
    exact hx
  refine ⟨memLp_six_of_integrable hcont.aestronglyMeasurable ?_, ?_⟩
  · exact integrable_congr_pointwise (fun x => abs_pow_six (moll v κ x)) hint6
  · rw [← hMeq]
    exact integral_mono_ae hint6 hMint (Filter.Eventually.of_forall hP)

/-- **Vektor-Jensen.** Für gᵢ ∈ L² ist punktweise Σᵢ (M_κ gᵢ)(x)² ≤ M_κ (Σᵢ gᵢ²)(x). -/
theorem gnormSq_moll_le {g : Fin 3 → Space → ℝ} {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hks : HasCompactSupport κ) (hκn : ∀ z, 0 ≤ κ z) (hint : ∫ z, κ z ∂volume = 1)
    (hg2 : ∀ i, MemLp (g i) 2 volume) (x : Space) :
    gnormSq (fun i => moll (g i) κ) x ≤ moll (gnormSq g) κ x := by
  obtain ⟨r, hr⟩ := exists_radius_of_compactSupport hks
  have hκc : Continuous κ := hκ.continuous
  have hκx2 : MemLp (fun z => κ (x - z)) 2 volume :=
    continuous_memLp_of_compact (kern_shift_continuous hκc x) (kern_shift_hasCompactSupport hr x) 2
  have hκxT : MemLp (fun z => κ (x - z)) ⊤ volume :=
    continuous_memLp_of_compact (kern_shift_continuous hκc x) (kern_shift_hasCompactSupport hr x) ⊤
  have hsq : ∀ i, Integrable (fun z => (g i z) ^ 2) :=
    fun i => (memLp_two_iff_integrable_sq (hg2 i).aestronglyMeasurable).mp (hg2 i)
  show (∑ i, (moll (g i) κ x) ^ 2) ≤ ∫ z, gnormSq g z * κ (x - z) ∂volume
  calc (∑ i, (moll (g i) κ x) ^ 2)
      ≤ ∑ i, moll (fun z => (g i z) ^ 2) κ x := by
        refine Finset.sum_le_sum fun i _ =>
          moll_pow_le 2 (by decide) hκc hr hκn hint (g i) x ((hg2 i).integrable_mul hκx2)
            ((memLp_one_iff_integrable).mpr (hsq i) |>.integrable_mul hκxT)
    _ = ∑ i, ∫ z, (g i z) ^ 2 * κ (x - z) ∂volume := rfl
    _ = ∫ z, (∑ i, (g i z) ^ 2) * κ (x - z) ∂volume := by
        simp only [Finset.sum_mul]
        have hint : ∀ i ∈ Finset.univ, Integrable (fun z => (g i z) ^ 2 * κ (x - z)) :=
          fun i _ => (memLp_one_iff_integrable).mpr (hsq i) |>.integrable_mul hκxT
        exact (integral_finsetSum Finset.univ
          (f := fun (i : Fin 3) (z : Space) => (g i z) ^ 2 * κ (x - z)) hint).symm
    _ = _ := rfl

/-- **L²- und L⁴-Schranke für die mollifizierte Gradientenlänge.** Mit M := M_κ (|g|²) ist
    0 ≤ Σᵢ (M_κ gᵢ)² ≤ M, also ∫ Σᵢ (M_κ gᵢ)² ≤ ∫|g|² (`integral_moll_eq`) und
    ∫ (Σᵢ (M_κ gᵢ)²)² ≤ ∫ M² ≤ ∫|g|⁴ (`integral_moll_sq_le`). -/
theorem gnormSq_moll_bounds {g : Fin 3 → Space → ℝ} {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hks : HasCompactSupport κ) (hκn : ∀ z, 0 ≤ κ z) (hint : ∫ z, κ z ∂volume = 1)
    (hg2 : ∀ i, MemLp (g i) 2 volume) (hG2 : Integrable (fun z => gnormSq g z))
    (hG4 : Integrable (fun z => (gnormSq g z) ^ 2)) :
    Integrable (fun x => gnormSq (fun i => moll (g i) κ) x) ∧
      (∫ x, gnormSq (fun i => moll (g i) κ) x ∂volume ≤ ∫ z, gnormSq g z ∂volume) ∧
      Integrable (fun x => (gnormSq (fun i => moll (g i) κ) x) ^ 2) ∧
      (∫ x, (gnormSq (fun i => moll (g i) κ) x) ^ 2 ∂volume ≤ ∫ z, (gnormSq g z) ^ 2 ∂volume) := by
  have hκc : Continuous κ := hκ.continuous
  have hG2ae : AEStronglyMeasurable (gnormSq g) volume :=
    Finset.aestronglyMeasurable_sum (s := Finset.univ)
      (f := fun (i : Fin 3) (z : Space) => (g i z) ^ 2) (fun i _ => (hg2 i).aestronglyMeasurable.pow 2)
  have hG2Lp : MemLp (gnormSq g) 2 volume := (memLp_two_iff_integrable_sq hG2ae).mpr hG4
  obtain ⟨hMint, hMeq⟩ := integral_moll_eq hκc hks hκn hint hG2
  obtain ⟨hM2int, hM2⟩ := integral_moll_sq_le hκ hks hκn hint hG2Lp
  have hcont : ∀ i, Continuous (moll (g i) κ) := fun i =>
    continuous_moll hκ hks ((hg2 i).locallyIntegrable (by norm_num))
  have hae : AEStronglyMeasurable (fun x => gnormSq (fun i => moll (g i) κ) x) volume :=
    Finset.aestronglyMeasurable_sum (s := Finset.univ)
      (f := fun (i : Fin 3) (x : Space) => (moll (g i) κ x) ^ 2)
      (fun i _ => (hcont i).aestronglyMeasurable.pow 2)
  have hpt : ∀ x : Space, gnormSq (fun i => moll (g i) κ) x ≤ moll (gnormSq g) κ x :=
    fun x => gnormSq_moll_le hκ hks hκn hint hg2 x
  have hI1 : Integrable (fun x => gnormSq (fun i => moll (g i) κ) x) := by
    refine hMint.mono' hae ?_
    filter_upwards [Filter.Eventually.of_forall hpt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (gnormSq_nonneg _ x)]
    exact hx
  have hI2 : Integrable (fun x => (gnormSq (fun i => moll (g i) κ) x) ^ 2) := by
    refine hM2int.mono' (hae.pow 2) ?_
    filter_upwards [Filter.Eventually.of_forall hpt] with x hx
    simp only [Real.norm_eq_abs, abs_pow, sq_abs]
    exact pow_le_pow_left₀ (gnormSq_nonneg _ x) hx 2
  refine ⟨hI1, ?_, hI2, ?_⟩
  · rw [← hMeq]
    exact integral_mono_ae hI1 hMint (Filter.Eventually.of_forall hpt)
  · calc ∫ x, (gnormSq (fun i => moll (g i) κ) x) ^ 2 ∂volume
        ≤ ∫ x, (moll (gnormSq g) κ x) ^ 2 ∂volume :=
          integral_mono_ae hI2 hM2int (Filter.Eventually.of_forall fun x =>
            pow_le_pow_left₀ (gnormSq_nonneg _ x) (hpt x) 2)
      _ ≤ ∫ x, (gnormSq g x) ^ 2 ∂volume := hM2

/-- Umrechnung `eLpNorm` (Exponent 2) ↔ Integral des Quadrats, für ein beliebiges Maß
    (Verallgemeinerung von `eLpNorm_two_sq` aus korrektur.M1Moll auf `μ`;
    fremd: `eLpNorm_nnreal_pow_eq_lintegral`). -/
theorem eLpNorm_two_sq_gen {f : Space → ℝ} {μ : Measure Space}
    (hf : AEStronglyMeasurable f μ) (hint : Integrable (fun x => (f x) ^ 2) μ) :
    (eLpNorm f 2 μ) ^ 2 = ENNReal.ofReal (∫ x, (f x) ^ 2 ∂μ) := by
  have h1 : eLpNorm f ((2 : ℝ≥0) : ℝ≥0∞) μ ^ ((2 : ℝ≥0) : ℝ) =
      ∫⁻ x, ‖f x‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂μ :=
    eLpNorm_nnreal_pow_eq_lintegral two_ne_zero hf
  have h0 : eLpNorm f 2 μ = eLpNorm f ((2 : ℝ≥0) : ℝ≥0∞) μ := by congr 2
  have h2 : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have h3 : ∀ x : Space, (‖f x‖ₑ) ^ 2 = ENNReal.ofReal ((f x) ^ 2) := fun x => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  rw [h2, ENNReal.rpow_natCast] at h1
  simp only [ENNReal.rpow_natCast, h3] at h1
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => sq_nonneg (f x))] at h1
  rw [h0, h1]

/-! ### Stufe H-b, Teil 2: Optimierung, Konstante, Morrey-Abschätzung für die Mollifikation -/

/-- `(x^{1/4})² = √x` für x ≥ 0 (reelle Potenzrechnung, ohne Kubikwurzeln). -/
theorem rpow_quarter_sq {x : ℝ} (hx : 0 ≤ x) : (x ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt x := by
  rw [show (x ^ ((1 : ℝ) / 4)) ^ 2 = (x ^ ((1 : ℝ) / 4)) ^ ((2 : ℕ) : ℝ) from
      (Real.rpow_natCast _ 2).symm, ← Real.rpow_mul hx]
  rw [show ((1 : ℝ) / 4) * ((2 : ℕ) : ℝ) = (1 : ℝ) / 2 from by norm_num]
  exact (Real.sqrt_eq_rpow x).symm

/-- `(x^{3/4})² = x·√x` für x ≥ 0. -/
theorem rpow_three_quarter_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((3 : ℝ) / 4)) ^ 2 = x * Real.sqrt x := by
  rw [show (x ^ ((3 : ℝ) / 4)) ^ 2 = (x ^ ((3 : ℝ) / 4)) ^ ((2 : ℕ) : ℝ) from
      (Real.rpow_natCast _ 2).symm, ← Real.rpow_mul hx]
  rw [show ((3 : ℝ) / 4) * ((2 : ℕ) : ℝ) = (1 : ℝ) + (1 : ℝ) / 2 from by norm_num]
  rw [Real.rpow_add' hx (by norm_num), Real.rpow_one]
  rw [show x ^ ((1 : ℝ) / 2) = Real.sqrt x from (Real.sqrt_eq_rpow x).symm]

/-- **Optimierungslemma.** Sind a, b, c ≥ 0 und c ≤ a·s + b/s² für alle s > 0, so ist
    c³ ≤ (27/4)·a²·b. (Minimum von a·s + b/s²; für a > 0 wird s = 2c/(3a) gewählt.) -/
theorem cube_le_of_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → c ≤ a * s + b / s ^ 2) : c ^ 3 ≤ (27 / 4) * a ^ 2 * b := by
  rcases hc.eq_or_lt with rfl | hc0
  · have hz : (0 : ℝ) ^ 3 = 0 := by simp
    rw [hz]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg a)) hb
  rcases ha.eq_or_lt with rfl | ha0
  · have hcle : c ≤ 0 := by
      refine le_of_forall_pos_le_add (fun η hη => ?_)
      have hs0 : (0 : ℝ) < Real.sqrt (b / η) + 1 := by positivity
      have hsq : b / η ≤ (Real.sqrt (b / η) + 1) ^ 2 := by
        have h1 := Real.sq_sqrt (div_nonneg hb hη.le)
        have h2 := Real.sqrt_nonneg (b / η)
        nlinarith
      have hb2 : b ≤ (Real.sqrt (b / η) + 1) ^ 2 * η := (div_le_iff₀ hη).mp hsq
      have hble : b / (Real.sqrt (b / η) + 1) ^ 2 ≤ η :=
        (div_le_iff₀ (sq_pos_of_pos hs0)).2 (by rw [mul_comm]; exact hb2)
      have h0 := h (Real.sqrt (b / η) + 1) hs0
      simp only [zero_mul, zero_add] at h0
      linarith
    have hc3 : c ^ 3 ≤ (0 : ℝ) := by
      nlinarith [mul_nonneg (sq_nonneg c) (neg_nonneg.mpr hcle)]
    have hz : (0 : ℝ) ≤ (27 / 4) * (0 : ℝ) ^ 2 * b := by positivity
    linarith
  · have hs : (0 : ℝ) < 2 * c / (3 * a) := by positivity
    have h1 := h (2 * c / (3 * a)) hs
    have e1 : a * (2 * c / (3 * a)) = 2 * c / 3 := by field_simp [ne_of_gt ha0]
    rw [e1] at h1
    have h2 : c / 3 ≤ b / (2 * c / (3 * a)) ^ 2 := by linarith
    have h3 : c / 3 * (2 * c / (3 * a)) ^ 2 ≤ b := by
      have hd : (0 : ℝ) < (2 * c / (3 * a)) ^ 2 := sq_pos_of_pos hs
      calc c / 3 * (2 * c / (3 * a)) ^ 2 ≤ b / (2 * c / (3 * a)) ^ 2 * (2 * c / (3 * a)) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 hd.le
        _ = b := by exact div_mul_cancel₀ b hd.ne'
    have e2 : c / 3 * (2 * c / (3 * a)) ^ 2 = 4 * c ^ 3 / (27 * a ^ 2) := by
      field_simp [ne_of_gt ha0]
      ring
    rw [e2] at h3
    have h4 : 4 * c ^ 3 ≤ b * (27 * a ^ 2) :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < 27 * a ^ 2)).mp h3
    have h5 : c ^ 3 * 4 ≤ 27 * a ^ 2 * b := by nlinarith
    have h6 : c ^ 3 ≤ 27 * a ^ 2 * b / 4 := (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).2 h5
    rw [show (27 / 4 : ℝ) * a ^ 2 * b = 27 * a ^ 2 * b / 4 from by ring]
    exact h6

/-- **Konstante der gemischten Morrey-Abschätzung** (reelle Identität, J₂, J₄ ≥ 0):
    (27/4)·((12π)^{3/4}·J₄^{1/4})²·((4π)^{1/2}·J₂^{1/2})/(4π)³ = (81√3/(16π))·√J₂·√J₄. -/
theorem morrey_const_identity {J2 J4 : ℝ} (_hJ2 : 0 ≤ J2) (hJ4 : 0 ≤ J4) :
    (27 / 4) * ((12 * Real.pi) ^ ((3 : ℝ) / 4) * J4 ^ ((1 : ℝ) / 4)) ^ 2 *
        ((4 * Real.pi) ^ ((1 : ℝ) / 2) * J2 ^ ((1 : ℝ) / 2)) / (4 * Real.pi) ^ 3 =
      morreyK * Real.sqrt J2 * Real.sqrt J4 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hX : (0 : ℝ) ≤ 12 * Real.pi := by positivity
  have h48 : Real.sqrt 48 = 4 * Real.sqrt 3 := by
    have h := Real.sqrt_mul (show (0 : ℝ) ≤ 4 ^ 2 by norm_num) 3
    rw [Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num)] at h
    norm_num at h ⊢
    exact h
  -- (1) Die reine Konstante
  have hK : (27 / 4) * ((12 * Real.pi) ^ ((3 : ℝ) / 4)) ^ 2 * (4 * Real.pi) ^ ((1 : ℝ) / 2) /
      (4 * Real.pi) ^ 3 = morreyK := by
    rw [rpow_three_quarter_sq hX,
      show (4 * Real.pi) ^ ((1 : ℝ) / 2) = Real.sqrt (4 * Real.pi) from (Real.sqrt_eq_rpow _).symm]
    have e0 : (27 / 4) * (12 * Real.pi * Real.sqrt (12 * Real.pi)) * Real.sqrt (4 * Real.pi) /
        (4 * Real.pi) ^ 3 =
        (27 / 4) * (12 * Real.pi) * (Real.sqrt (12 * Real.pi) * Real.sqrt (4 * Real.pi)) /
          (4 * Real.pi) ^ 3 := by ring
    rw [e0, ← Real.sqrt_mul hX]
    have eXY : 12 * Real.pi * (4 * Real.pi) = 48 * Real.pi ^ 2 := by ring
    rw [eXY, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 48), Real.sqrt_sq hpi.le, h48]
    unfold morreyK
    have hne : (4 : ℝ) * Real.pi ≠ 0 := by positivity
    have hpi' : Real.pi ≠ 0 := hpi.ne'
    field_simp
    ring
  -- (2) Aufspaltung in Konstante und die Faktoren J₄^{1/4}·J₄^{1/4}, J₂^{1/2}
  have e : (27 / 4) * ((12 * Real.pi) ^ ((3 : ℝ) / 4) * J4 ^ ((1 : ℝ) / 4)) ^ 2 *
        ((4 * Real.pi) ^ ((1 : ℝ) / 2) * J2 ^ ((1 : ℝ) / 2)) / (4 * Real.pi) ^ 3 =
      ((27 / 4) * ((12 * Real.pi) ^ ((3 : ℝ) / 4)) ^ 2 * (4 * Real.pi) ^ ((1 : ℝ) / 2) /
          (4 * Real.pi) ^ 3) * (J4 ^ ((1 : ℝ) / 4)) ^ 2 * J2 ^ ((1 : ℝ) / 2) := by ring
  rw [e, hK, rpow_quarter_sq hJ4, show J2 ^ ((1 : ℝ) / 2) = Real.sqrt J2 from (Real.sqrt_eq_rpow _).symm]
  ring

/-- **Schlussstein der Konstantenrechnung.** Ist c ≥ 0 mit c ≤ a·s + b/s² (alle s > 0) für
    a = (12π)^{3/4}·J₄^{1/4}, b = (4π)^{1/2}·J₂^{1/2}, so ist (c/4π)³ ≤ morreyK·√J₂·√J₄. -/
theorem morrey_cube_of_newton {c J2 J4 : ℝ} (hJ2 : 0 ≤ J2) (hJ4 : 0 ≤ J4) (hc : 0 ≤ c)
    (h : ∀ s : ℝ, 0 < s → c ≤
      ((12 * Real.pi) ^ ((3 : ℝ) / 4) * J4 ^ ((1 : ℝ) / 4)) * s +
      ((4 * Real.pi) ^ ((1 : ℝ) / 2) * J2 ^ ((1 : ℝ) / 2)) / s ^ 2) :
    (c / (4 * Real.pi)) ^ 3 ≤ morreyK * Real.sqrt J2 * Real.sqrt J4 := by
  have ha0 : (0 : ℝ) ≤ (12 * Real.pi) ^ ((3 : ℝ) / 4) * J4 ^ ((1 : ℝ) / 4) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hJ4 _)
  have hb0 : (0 : ℝ) ≤ (4 * Real.pi) ^ ((1 : ℝ) / 2) * J2 ^ ((1 : ℝ) / 2) :=
    mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hJ2 _)
  have hopt := cube_le_of_le ha0 hb0 hc h
  have hid := morrey_const_identity hJ2 hJ4
  have hle : c ^ 3 / (4 * Real.pi) ^ 3 ≤ morreyK * Real.sqrt J2 * Real.sqrt J4 := by
    rw [← hid]
    exact div_le_div_of_nonneg_right hopt (by positivity : (0 : ℝ) ≤ (4 * Real.pi) ^ 3)
  rwa [← div_pow] at hle

/-- `newton_estimate` mit r = s⁴: Φ(x) ≤ a·s + b/s²  mit a = (12π)^{3/4}·J₄^{1/4}, b = (4π)^{1/2}·J₂^{1/2}. -/
theorem newton_estimate_pow_four (x : Space) {s : ℝ} (hs : 0 < s) {g : Fin 3 → Space → ℝ}
    (hg : ∀ i, AEStronglyMeasurable (g i) volume) (hG2 : Integrable (fun z => gnormSq g z))
    (hG4 : Integrable (fun z => (gnormSq g z) ^ 2)) :
    ∫ z, Nk (x - z) * Gmag g z ∂volume ≤
      ((12 * Real.pi) ^ ((3 : ℝ) / 4) * (∫ z, (gnormSq g z) ^ 2 ∂volume) ^ ((1 : ℝ) / 4)) * s +
      ((4 * Real.pi) ^ ((1 : ℝ) / 2) * (∫ z, gnormSq g z ∂volume) ^ ((1 : ℝ) / 2)) / s ^ 2 := by
  have hs4 : (0 : ℝ) ≤ s ^ 4 := pow_nonneg hs.le 4
  have h := newton_estimate x (r := s ^ 4) (pow_pos hs 4) hg hG2 hG4
  have e1 : (12 * Real.pi * (s ^ 4) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) =
      (12 * Real.pi) ^ ((3 : ℝ) / 4) * s := by
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs4 _)]
    congr 1
    rw [← Real.rpow_mul hs4, show ((1 : ℝ) / 3) * ((3 : ℝ) / 4) = (1 : ℝ) / 4 from by norm_num,
      show s ^ 4 = s ^ (((4 : ℕ) : ℝ)) from (Real.rpow_natCast s 4).symm, ← Real.rpow_mul hs.le,
      show (((4 : ℕ) : ℝ) * ((1 : ℝ) / 4)) = (1 : ℝ) from by norm_num, Real.rpow_one]
  have e2 : (4 * Real.pi / (s ^ 4)) ^ ((1 : ℝ) / 2) =
      (4 * Real.pi) ^ ((1 : ℝ) / 2) / s ^ 2 := by
    rw [Real.div_rpow (by positivity) hs4]
    congr 1
    rw [show s ^ 4 = s ^ (((4 : ℕ) : ℝ)) from (Real.rpow_natCast s 4).symm, ← Real.rpow_mul hs.le,
      show (((4 : ℕ) : ℝ) * ((1 : ℝ) / 2)) = ((2 : ℕ) : ℝ) from by norm_num, Real.rpow_natCast]
  calc ∫ z, Nk (x - z) * Gmag g z ∂volume
      ≤ (12 * Real.pi * (s ^ 4) ^ ((1 : ℝ) / 3)) ^ ((3 : ℝ) / 4) *
          (∫ z, (gnormSq g z) ^ 2 ∂volume) ^ ((1 : ℝ) / 4) +
          (4 * Real.pi / (s ^ 4)) ^ ((1 : ℝ) / 2) * (∫ z, gnormSq g z ∂volume) ^ ((1 : ℝ) / 2) := h
    _ = _ := by rw [e1, e2]; ring

/-- **Gemischte Morrey-Abschätzung für die gemäßigten Funktionen, in jedem Punkt.** Für v ∈ L⁶ mit
    schwachem Gradient g (gᵢ ∈ L², |g| ∈ L² ∩ L⁴) und n ∈ ℕ gilt für alle x:
    |M_{κₙ} v (x)|³ ≤ morreyK·√J₂·√J₄  mit J₂ = ∫|g|², J₄ = ∫|g|⁴. -/
theorem morrey_cube_moll {v : Space → ℝ} {g : Fin 3 → Space → ℝ} (hv : MemLp v 6 volume)
    (hg2 : ∀ i, MemLp (g i) 2 volume) (_hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG2 : Integrable (fun z => gnormSq g z)) (hG4 : Integrable (fun z => (gnormSq g z) ^ 2))
    (hw : WeakGradient v g) (n : ℕ) (x : Space) :
    |moll v ((kern n).normed volume) x| ^ 3 ≤
      morreyK * Real.sqrt (∫ z, gnormSq g z ∂volume) * Real.sqrt (∫ z, (gnormSq g z) ^ 2 ∂volume) := by
  have hs : ContDiff ℝ ∞ ((kern n).normed volume) := kern_smooth n
  have hcs : HasCompactSupport ((kern n).normed volume) := kern_compact n
  have hnn : ∀ z, 0 ≤ (kern n).normed volume z := fun z => (kern n).nonneg_normed z
  have hin : ∫ z, (kern n).normed volume z ∂volume = 1 := (kern n).integral_normed
  have hvloc : LocallyIntegrable v volume := hv.locallyIntegrable (by norm_num)
  have hv6m : MemLp (moll v ((kern n).normed volume)) 6 volume := (memLp_six_moll hs hcs hnn hin hv).1
  have hdu : Differentiable ℝ (moll v ((kern n).normed volume)) :=
    fun z => (hasFDerivAt_moll hs hcs hvloc z).1.differentiableAt
  have hgu : ∀ (i : Fin 3) (z : Space),
      fderiv ℝ (moll v ((kern n).normed volume)) z (Pi.single i (1 : ℝ)) =
        moll (g i) ((kern n).normed volume) z := by
    intro i z
    rw [(hasFDerivAt_moll hs hcs hvloc z).1.fderiv]
    exact moll_weak_commute hs hcs hvloc hw z i
  have hg2m : ∀ i, MemLp (moll (g i) ((kern n).normed volume)) 2 volume := fun i => memLp_two_moll n (hg2 i)
  have hgm : ∀ i, AEStronglyMeasurable (moll (g i) ((kern n).normed volume)) volume := fun i =>
    (continuous_moll hs hcs ((hg2 i).locallyIntegrable (by norm_num))).aestronglyMeasurable
  obtain ⟨hG2m, hI2, hG4m, hI4⟩ := gnormSq_moll_bounds (g := g) hs hcs hnn hin hg2 hG2 hG4
  have hJ2 : (0 : ℝ) ≤ ∫ z, gnormSq g z ∂volume := integral_nonneg (gnormSq_nonneg g)
  have hJ4 : (0 : ℝ) ≤ ∫ z, (gnormSq g z) ^ 2 ∂volume := integral_nonneg fun z => sq_nonneg (gnormSq g z)
  have hJ2n : (0 : ℝ) ≤ ∫ z, gnormSq (fun i => moll (g i) ((kern n).normed volume)) z ∂volume :=
    integral_nonneg (gnormSq_nonneg _)
  have hJ4n : (0 : ℝ) ≤ ∫ z, (gnormSq (fun i => moll (g i) ((kern n).normed volume)) z) ^ 2 ∂volume :=
    integral_nonneg fun z => sq_nonneg _
  have hmon1 : (∫ z, (gnormSq (fun i => moll (g i) ((kern n).normed volume)) z) ^ 2 ∂volume) ^ ((1 : ℝ) / 4) ≤
      (∫ z, (gnormSq g z) ^ 2 ∂volume) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow hJ4n hI4 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
  have hmon2 : (∫ z, gnormSq (fun i => moll (g i) ((kern n).normed volume)) z ∂volume) ^ ((1 : ℝ) / 2) ≤
      (∫ z, gnormSq g z ∂volume) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow hJ2n hI2 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2)
  -- Satz N und die Newton-Abschätzung für das Paar (M_κ v, M_κ g)
  have hstep : ∀ s : ℝ, 0 < s →
      4 * Real.pi * |moll v ((kern n).normed volume) x| ≤
        ((12 * Real.pi) ^ ((3 : ℝ) / 4) * (∫ z, (gnormSq g z) ^ 2 ∂volume) ^ ((1 : ℝ) / 4)) * s +
        ((4 * Real.pi) ^ ((1 : ℝ) / 2) * (∫ z, gnormSq g z ∂volume) ^ ((1 : ℝ) / 2)) / s ^ 2 := by
    intro s hs0
    have h1 := four_pi_abs_le_newton (u := moll v ((kern n).normed volume))
      (g := fun i => moll (g i) ((kern n).normed volume)) hv6m hdu hgu hg2m hgm hG2m hG4m x
    have h2 := newton_estimate_pow_four x hs0 hgm hG2m hG4m
    have hA : ((12 * Real.pi) ^ ((3 : ℝ) / 4) *
        (∫ z, (gnormSq (fun i => moll (g i) ((kern n).normed volume)) z) ^ 2 ∂volume) ^ ((1 : ℝ) / 4)) ≤
        (12 * Real.pi) ^ ((3 : ℝ) / 4) * (∫ z, (gnormSq g z) ^ 2 ∂volume) ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hmon1 (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 12 * Real.pi) _)
    have hB : ((4 * Real.pi) ^ ((1 : ℝ) / 2) *
        (∫ z, gnormSq (fun i => moll (g i) ((kern n).normed volume)) z ∂volume) ^ ((1 : ℝ) / 2)) ≤
        (4 * Real.pi) ^ ((1 : ℝ) / 2) * (∫ z, gnormSq g z ∂volume) ^ ((1 : ℝ) / 2) :=
      mul_le_mul_of_nonneg_left hmon2 (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 4 * Real.pi) _)
    exact h1.trans (h2.trans (add_le_add (mul_le_mul_of_nonneg_right hA hs0.le)
      (div_le_div_of_nonneg_right hB (sq_nonneg s))))
  have hc0 : (0 : ℝ) ≤ 4 * Real.pi * |moll v ((kern n).normed volume) x| := by positivity
  have hfin := morrey_cube_of_newton hJ2 hJ4 hc0 hstep
  have hne : (4 : ℝ) * Real.pi ≠ 0 := by positivity
  have e : 4 * Real.pi * |moll v ((kern n).normed volume) x| / (4 * Real.pi) =
      |moll v ((kern n).normed volume) x| := by
    exact (div_eq_iff hne).2 (by ring)
  rw [e] at hfin
  exact hfin

/-! ### Stufe H-b, Teil 3: Grenzübergang n → ∞ -/

/-- **Konvergenz im Maß auf einer kompakten Umgebung.** Für v ∈ L⁶ und eine abgeschlossene Menge
    K ⊆ B̄(0,R₀) konvergiert M_{κₙ} v auf K (Maß `volume.restrict K`) im Maß gegen v.
    Beweis: Abschneiden (auf K ist M_{κₙ} v = M_{κₙ}(v·1_B)), L²-Konvergenz aus korrektur.M1Moll,
    Umrechnung in `eLpNorm` (Mathlib: `tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top`). -/
theorem tendstoInMeasure_moll_restrict {v : Space → ℝ} (hv : MemLp v 6 volume) {K : Set Space} {R₀ : ℝ}
    (hK : ∀ x ∈ K, ‖x‖ ≤ R₀) (hKm : MeasurableSet K) :
    TendstoInMeasure (volume.restrict K) (fun n => moll v ((kern n).normed volume)) atTop v := by
  have hs : ∀ n, ContDiff ℝ ∞ ((kern n).normed volume) := fun n => kern_smooth n
  have hcs : ∀ n, HasCompactSupport ((kern n).normed volume) := fun n => kern_compact n
  have hvloc : LocallyIntegrable v volume := hv.locallyIntegrable (by norm_num)
  have hf2 : MemLp (cutBall v (R₀ + 2)) 2 volume := memLp_two_cut_ball v (R₀ + 2) hv
  have hfloc : LocallyIntegrable (cutBall v (R₀ + 2)) volume := hf2.locallyIntegrable (by norm_num)
  have hconv : Tendsto (fun n => ∫ x, (moll (cutBall v (R₀ + 2)) ((kern n).normed volume) x -
      cutBall v (R₀ + 2) x) ^ 2 ∂volume) atTop (𝓝 0) :=
    tendsto_integral_sq_moll_sub hf2
  have hPm : ∀ n, AEStronglyMeasurable
      (fun x => moll (cutBall v (R₀ + 2)) ((kern n).normed volume) x - cutBall v (R₀ + 2) x) volume :=
    fun n => ((continuous_moll (hs n) (hcs n) hfloc).aestronglyMeasurable).sub hf2.aestronglyMeasurable
  have hP2 : ∀ n, Integrable (fun x => (moll (cutBall v (R₀ + 2)) ((kern n).normed volume) x -
      cutBall v (R₀ + 2) x) ^ 2) volume :=
    fun n => (memLp_two_iff_integrable_sq (hPm n)).mp ((memLp_two_moll n hf2).sub hf2)
  have hFm : ∀ n, AEStronglyMeasurable
      (fun x => moll v ((kern n).normed volume) x - v x) (volume.restrict K) := fun n =>
    (((continuous_moll (hs n) (hcs n) hvloc).aestronglyMeasurable).sub hv.aestronglyMeasurable).mono_measure
      Measure.restrict_le_self
  have hEq : ∀ n, ∀ᵐ x ∂volume, x ∈ K →
      (moll (cutBall v (R₀ + 2)) ((kern n).normed volume) x - cutBall v (R₀ + 2) x) ^ 2 =
        (moll v ((kern n).normed volume) x - v x) ^ 2 := by
    intro n
    filter_upwards
    intro x hx
    rw [moll_eq_moll_cut (u := v) hK n hx, cutBall_eq (u := v) (hK x hx)]
  have hEqK : ∀ n, (fun x => (moll (cutBall v (R₀ + 2)) ((kern n).normed volume) x -
      cutBall v (R₀ + 2) x) ^ 2) =ᵐ[volume.restrict K]
      (fun x => (moll v ((kern n).normed volume) x - v x) ^ 2) :=
    fun n => (MeasureTheory.ae_restrict_iff'₀ hKm.nullMeasurableSet).mpr (hEq n)
  have hI : ∀ n, Integrable
      (fun x => (moll v ((kern n).normed volume) x - v x) ^ 2) (volume.restrict K) := fun n =>
    IntegrableOn.congr_fun_ae ((hP2 n).restrict (s := K)) (hEqK n)
  -- Konvergenz der Integrale über K
  have hIconv : Tendsto (fun n => ∫ x in K, (moll v ((kern n).normed volume) x - v x) ^ 2 ∂volume)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_const_nhds (x := (0 : ℝ))) hconv ?_ ?_
    · intro n
      exact integral_nonneg fun x => sq_nonneg _
    · intro n
      have hEq' : ∀ᵐ x ∂volume, x ∈ K →
          (moll v ((kern n).normed volume) x - v x) ^ 2 =
            (moll (cutBall v (R₀ + 2)) ((kern n).normed volume) x - cutBall v (R₀ + 2) x) ^ 2 :=
        (hEq n).mono (fun x hx hxK => (hx hxK).symm)
      have h1 : (∫ x in K, (moll v ((kern n).normed volume) x - v x) ^ 2 ∂volume) =
          ∫ x in K, (moll (cutBall v (R₀ + 2)) ((kern n).normed volume) x -
            cutBall v (R₀ + 2) x) ^ 2 ∂volume :=
        setIntegral_congr_ae hKm hEq'
      show (∫ x in K, (moll v ((kern n).normed volume) x - v x) ^ 2 ∂volume) ≤
        (∫ x, (moll (cutBall v (R₀ + 2)) ((kern n).normed volume) x - cutBall v (R₀ + 2) x) ^ 2 ∂volume)
      rw [h1]
      exact setIntegral_le_integral (hP2 n) (Filter.Eventually.of_forall fun x => sq_nonneg _)
  -- Umrechnung in eLpNorm
  have hEN : Tendsto (fun n => eLpNorm (fun x => moll v ((kern n).normed volume) x - v x) 2
      (volume.restrict K)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ENNReal.ofReal
        (∫ x in K, (moll v ((kern n).normed volume) x - v x) ^ 2 ∂volume)) atTop (𝓝 0) := by
      have h1' := (ENNReal.continuous_ofReal.tendsto (0 : ℝ)).comp hIconv
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using h1'
    have h2 := Tendsto.ennrpow_const ((1 : ℝ) / 2) h1
    have h0 : ((0 : ℝ≥0∞)) ^ ((1 : ℝ) / 2) = 0 := by simp
    rw [h0] at h2
    have hEqE : (fun n => eLpNorm (fun x => moll v ((kern n).normed volume) x - v x) 2 (volume.restrict K)) =
        fun n => (ENNReal.ofReal (∫ x in K, (moll v ((kern n).normed volume) x - v x) ^ 2 ∂volume)) ^ ((1 : ℝ) / 2) := by
      funext n
      have hsq := eLpNorm_two_sq_gen (hFm n) (hI n)
      calc eLpNorm (fun x => moll v ((kern n).normed volume) x - v x) 2 (volume.restrict K)
        = (eLpNorm (fun x => moll v ((kern n).normed volume) x - v x) 2 (volume.restrict K)) ^ (1 : ℝ) :=
          (ENNReal.rpow_one _).symm
      _ = ((eLpNorm (fun x => moll v ((kern n).normed volume) x - v x) 2 (volume.restrict K)) ^
            (((2 : ℕ) : ℝ))) ^ ((1 : ℝ) / 2) := by
          rw [← ENNReal.rpow_mul, show (((2 : ℕ) : ℝ) * ((1 : ℝ) / 2)) = (1 : ℝ) from by norm_num]
      _ = ((eLpNorm (fun x => moll v ((kern n).normed volume) x - v x) 2 (volume.restrict K)) ^ 2) ^
            ((1 : ℝ) / 2) := by rw [ENNReal.rpow_natCast]
      _ = (ENNReal.ofReal (∫ x in K, (moll v ((kern n).normed volume) x - v x) ^ 2 ∂volume)) ^ ((1 : ℝ) / 2) := by
          rw [hsq]
    rw [hEqE]
    exact h2
  exact tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top (p := 2) (by norm_num) (by norm_num) hEN

/-- **Gemischte Morrey-Abschätzung für v auf der Kugel B̄(0, m+1), fast überall.** Beweis: Konvergenz
    im Maß, Teilfolge mit fast überall Konvergenz (Mathlib: `TendstoInMeasure.exists_seq_tendsto_ae`),
    Grenzübergang in der punktweisen Abschätzung für die Mollifikationen. -/
theorem morrey_cube_ae_on_closedBall {v : Space → ℝ} {g : Fin 3 → Space → ℝ} (hv : MemLp v 6 volume)
    (hg2 : ∀ i, MemLp (g i) 2 volume) (hg : ∀ i, AEStronglyMeasurable (g i) volume)
    (hG2 : Integrable (fun z => gnormSq g z)) (hG4 : Integrable (fun z => (gnormSq g z) ^ 2))
    (hw : WeakGradient v g) (m : ℕ) :
    ∀ᵐ x ∂volume, x ∈ closedBall (0 : Space) ((m : ℝ) + 1) →
      |v x| ^ 3 ≤ morreyK * Real.sqrt (∫ z, gnormSq g z ∂volume) * Real.sqrt (∫ z, (gnormSq g z) ^ 2 ∂volume) := by
  have hKm : MeasurableSet (closedBall (0 : Space) ((m : ℝ) + 1)) := isClosed_closedBall.measurableSet
  have hKsub : ∀ x ∈ closedBall (0 : Space) ((m : ℝ) + 1), ‖x‖ ≤ (m : ℝ) + 1 := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    exact hx
  obtain ⟨ns, hns, hconv⟩ :=
    (tendstoInMeasure_moll_restrict hv hKsub hKm).exists_seq_tendsto_ae
  have hbound : ∀ (k : ℕ) (x : Space), |moll v ((kern (ns k)).normed volume) x| ^ 3 ≤
      morreyK * Real.sqrt (∫ z, gnormSq g z ∂volume) * Real.sqrt (∫ z, (gnormSq g z) ^ 2 ∂volume) :=
    fun k x => morrey_cube_moll hv hg2 hg hG2 hG4 hw (ns k) x
  refine MeasureTheory.ae_imp_of_ae_restrict ?_
  filter_upwards [hconv] with x hx
  exact le_of_tendsto' (((continuous_abs.pow 3).continuousAt).tendsto.comp hx) (fun k => hbound k x)

/-- **(O1) Gemischte Morrey-Abschätzung, bedingungslos.** `MorreyMixed v g` für alle v, g:
    Für messbares v ∈ L⁶ mit schwachem Gradient g, |g| ∈ L² ∩ L⁴, gilt fast überall
    |v|³ ≤ (81√3/(16π))·√(∫|g|²)·√(∫|g|⁴).
    Beweis: Abschätzung für die Mollifikationen (in jedem Punkt), auf jeder Kugel fast überall
    Grenzübergang, Abzählbarkeit der Kugeln B̄(0, m+1). -/
theorem morreyMixed : ∀ v g, MorreyMixed v g := by
  intro v g hv hg h6 hG2 hG4 hw
  have hv6 : MemLp v 6 volume := memLp_six_of_integrable hv h6
  have hg2 : ∀ i, MemLp (g i) 2 volume := by
    intro i
    refine (memLp_two_iff_integrable_sq (hg i)).mpr (hG2.mono' ((hg i).pow 2) ?_)
    filter_upwards with z
    have hle : (g i z) ^ 2 ≤ gnormSq g z :=
      Finset.single_le_sum (s := Finset.univ) (f := fun j => (g j z) ^ 2) (fun j _ => sq_nonneg (g j z))
        (Finset.mem_univ i)
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using hle
  have hex := morrey_cube_ae_on_closedBall hv6 hg2 hg hG2 hG4 hw
  have hae : ∀ᵐ x ∂volume, ∀ m : ℕ, x ∈ closedBall (0 : Space) ((m : ℝ) + 1) →
      |v x| ^ 3 ≤ morreyK * Real.sqrt (∫ z, gnormSq g z ∂volume) * Real.sqrt (∫ z, (gnormSq g z) ^ 2 ∂volume) :=
    MeasureTheory.ae_all_iff.mpr hex
  filter_upwards [hae] with x hx
  have hmem : x ∈ closedBall (0 : Space) (((Nat.ceil ‖x‖ : ℕ) : ℝ) + 1) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hceil := Nat.le_ceil ‖x‖
    linarith
  exact hx (Nat.ceil ‖x‖) hmem

/-- **T06 (P2).** Die Würfelabschätzung für jedes zugelassene quartische Profil, ohne offene Prämisse:
    QuarticPositiveInfimumTarget p folgt aus (O1) und (O2). -/
theorem quartic_positive_infimum (p : Parameters) : QuarticPositiveInfimumTarget p :=
  quartic_positive_infimum_of_morrey_mixed p morreyMixed

end SSZ.M1

#print axioms SSZ.M1.integrable_congr_pointwise
#print axioms SSZ.M1.indicator_nonneg_of_nonneg
#print axioms SSZ.M1.setIntegral_nonneg_of_nonneg
#print axioms SSZ.M1.indicator_rpow_eq
#print axioms SSZ.M1.indicator_congr_pointwise
#print axioms SSZ.M1.memLp_indicator_of_nonneg
#print axioms SSZ.M1.holder_set
#print axioms SSZ.M1.integrable_indicator_mul
#print axioms SSZ.M1.integrable_indicator_of_integrable_nonneg
#print axioms SSZ.M1.integrable_indicator_of_setIntegral_ne_zero
#print axioms SSZ.M1.Nk_nonneg
#print axioms SSZ.M1.measurable_Nk
#print axioms SSZ.M1.Nk_sq
#print axioms SSZ.M1.Nk_pow_four_thirds
#print axioms SSZ.M1.Esq_sub_comm
#print axioms SSZ.M1.Gmag_sq
#print axioms SSZ.M1.gnormSq_aestronglyMeasurable
#print axioms SSZ.M1.Gmag_pow_two_real
#print axioms SSZ.M1.Gmag_pow_four
#print axioms SSZ.M1.holderConjugate_four_thirds_four
#print axioms SSZ.M1.holderConjugate_two_two
#print axioms SSZ.M1.aestronglyMeasurable_Nk_shift
#print axioms SSZ.M1.aestronglyMeasurable_Gmag
#print axioms SSZ.M1.integrable_newton_ball_pow
#print axioms SSZ.M1.integrable_newton_compl_pow
#print axioms SSZ.M1.integrable_Gmag_ball_pow
#print axioms SSZ.M1.integrable_Gmag_compl_pow
#print axioms SSZ.M1.newton_ball_estimate
#print axioms SSZ.M1.newton_compl_estimate
#print axioms SSZ.M1.integrable_newton_mul
#print axioms SSZ.M1.newton_estimate
#print axioms SSZ.M1.hasDerivAt_theta
#print axioms SSZ.M1.continuous_theta
#print axioms SSZ.M1.continuous_thetaDer
#print axioms SSZ.M1.theta_nonneg
#print axioms SSZ.M1.theta_le_one
#print axioms SSZ.M1.theta_eq_one_of_le
#print axioms SSZ.M1.theta_eq_zero_of_two_le
#print axioms SSZ.M1.abs_thetaDer_le
#print axioms SSZ.M1.thetaDer_eq_zero_of_le
#print axioms SSZ.M1.thetaDer_eq_zero_of_two_le
#print axioms SSZ.M1.continuous_psi
#print axioms SSZ.M1.psiDer_eq
#print axioms SSZ.M1.continuous_psiDer
#print axioms SSZ.M1.continuous_Grow_apply
#print axioms SSZ.M1.hasFDerivAt_cut
#print axioms SSZ.M1.fderiv_cut_apply
#print axioms SSZ.M1.cut_nonneg
#print axioms SSZ.M1.cut_le_one
#print axioms SSZ.M1.differentiable_cut
#print axioms SSZ.M1.continuous_cut
#print axioms SSZ.M1.cut_eq_one_of_le
#print axioms SSZ.M1.cut_vanishes_of_not_mem_closedBall
#print axioms SSZ.M1.cut_hasCompactSupport
#print axioms SSZ.M1.partial_cut_hasCompactSupport
#print axioms SSZ.M1.continuous_partial_cut
#print axioms SSZ.M1.hasCompactSupport_mul_right
#print axioms SSZ.M1.integrable_bdd_on_compactSupport
#print axioms SSZ.M1.emag_nonneg
#print axioms SSZ.M1.emag_sq
#print axioms SSZ.M1.emag_grad
#print axioms SSZ.M1.sqrt_sq_eq_abs
#print axioms SSZ.M1.abs_sum_mul_le
#print axioms SSZ.M1.emag_smul
#print axioms SSZ.M1.abs_dotG_le
#print axioms SSZ.M1.fderiv_reflected_Gpot
#print axioms SSZ.M1.fderiv_w_apply
#print axioms SSZ.M1.integrable_u_cut
#print axioms SSZ.M1.integrable_g_cut
#print axioms SSZ.M1.integrable_u_partial_cut
#print axioms SSZ.M1.integrable_partial_w
#print axioms SSZ.M1.integrable_grow_w
#print axioms SSZ.M1.integrable_gpot_w
#print axioms SSZ.M1.repr_cut
#print axioms SSZ.M1.repr_cut_sum
#print axioms SSZ.M1.integrable_u_coneK
#print axioms SSZ.M1.integral_coneK_cut
#print axioms SSZ.M1.emag_eq_zero
#print axioms SSZ.M1.emag_gradCut
#print axioms SSZ.M1.abs_thetaDer_inv_sq_le
#print axioms SSZ.M1.emag_gradCut_le
#print axioms SSZ.M1.gradCut_eq_zero_of_mem
#print axioms SSZ.M1.gradCut_eq_zero_of_two_le
#print axioms SSZ.M1.emag_gradCut_le_indicator
#print axioms SSZ.M1.holderConjugate_three_half
#print axioms SSZ.M1.integrable_pow_six_of_memLp_six
#print axioms SSZ.M1.integrable_indicator_one_of_ne_top
#print axioms SSZ.M1.integrable_indicator_sq_of_memLp_six
#print axioms SSZ.M1.integral_sq_le_of_memLp_six
#print axioms SSZ.M1.norm_le_emag
#print axioms SSZ.M1.volume_EuBall_lt_top
#print axioms SSZ.M1.integral_one_EuBall
#print axioms SSZ.M1.measurableSet_EuRing
#print axioms SSZ.M1.EuRing_subset_EuBall
#print axioms SSZ.M1.EuRing_subset_compl
#print axioms SSZ.M1.volume_EuRing_lt_top
#print axioms SSZ.M1.rpow_cube_two_thirds
#print axioms SSZ.M1.rpow_sq_half
#print axioms SSZ.M1.integral_sq_le_EuBall
#print axioms SSZ.M1.rpow_third_half
#print axioms SSZ.M1.rpow_twothird_half
#print axioms SSZ.M1.sqrt_integral_sq_le
#print axioms SSZ.M1.setIntegral_le_setIntegral_of_subset
#print axioms SSZ.M1.aestronglyMeasurable_newton_sq_shift
#print axioms SSZ.M1.aestronglyMeasurable_abs
#print axioms SSZ.M1.aestronglyMeasurable_abs_sq
#print axioms SSZ.M1.integrable_ring_newton_sq
#print axioms SSZ.M1.integrable_ring_abs_sq
#print axioms SSZ.M1.integrable_ring_newton_abs
#print axioms SSZ.M1.integral_newton_abs_le_ring
#print axioms SSZ.M1.Gmag_nonneg
#print axioms SSZ.M1.emag_mul_const
#print axioms SSZ.M1.emag_add_le
#print axioms SSZ.M1.emag_grad_w_le
#print axioms SSZ.M1.indicator_newton_abs_eq
#print axioms SSZ.M1.abs_repr_le
#print axioms SSZ.M1.le_sqrt_of_sq_le
#print axioms SSZ.M1.exists_cut_radius
#print axioms SSZ.M1.four_pi_moll_le_with_error
#print axioms SSZ.M1.four_pi_moll_le_newton
#print axioms SSZ.M1.exists_cone_tol
#print axioms SSZ.M1.four_pi_abs_le_newton
#print axioms SSZ.M1.moll_pow_le
#print axioms SSZ.M1.memLp_six_of_integrable
#print axioms SSZ.M1.memLp_six_moll
#print axioms SSZ.M1.gnormSq_moll_le
#print axioms SSZ.M1.gnormSq_moll_bounds
#print axioms SSZ.M1.eLpNorm_two_sq_gen
#print axioms SSZ.M1.rpow_quarter_sq
#print axioms SSZ.M1.rpow_three_quarter_sq
#print axioms SSZ.M1.cube_le_of_le
#print axioms SSZ.M1.morrey_const_identity
#print axioms SSZ.M1.morrey_cube_of_newton
#print axioms SSZ.M1.newton_estimate_pow_four
#print axioms SSZ.M1.morrey_cube_moll
#print axioms SSZ.M1.tendstoInMeasure_moll_restrict
#print axioms SSZ.M1.morrey_cube_ae_on_closedBall
#print axioms SSZ.M1.morreyMixed
#print axioms SSZ.M1.quartic_positive_infimum
