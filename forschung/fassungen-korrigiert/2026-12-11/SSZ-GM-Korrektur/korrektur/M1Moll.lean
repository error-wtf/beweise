import korrektur.M1Faltung

/-! Mollifikation – Stufe S2 der schwachen Kettenregel (Verpflichtung O2 von T06).

    Eigene Definition (nicht die Mathlib-Faltung):  M_κ f (x) = ∫ f(z) κ(x − z) dz.
    Inhalt dieses Abschnitts:
    1. Ein C¹-Kern, der außerhalb einer Kugel verschwindet, hat beschränkte Ableitung, und die
       Ableitung verschwindet dort ebenfalls.
    2. Die Familie x ↦ c·κ(x − a) ist auf konvexen Mengen Lipschitz-stetig.
    3. Differentiation unter dem Integral (Mathlib: `hasFDerivAt_integral_of_dominated_loc_of_lip`
       auf dem eingeschränkten Maß `volume.restrict K`): M_κ f ist für lokal integrierbares f überall
       differenzierbar, D(M_κ f)(x₀) = ∫ f(z) Dκ(x₀ − z) dz.
    4. Vertauschung: Ist g schwacher Gradient von h, so ist D_i (M_κ h)(x₀) = M_κ (g_i)(x₀).
    Herleitung: HERLEITUNGEN/M1_T06_StufeS_Kettenregel.md, S2. Kein sorry, kein Axiom. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology NNReal ENNReal

namespace SSZ.M1

/-- Mollifikation von `f` mit dem skalaren Kern `κ`: `M_κ f (x) = ∫ f(z) κ(x − z) dz`. -/
def moll (f : Space → ℝ) (κ : Space → ℝ) (x : Space) : ℝ := ∫ z, f z * κ (x - z) ∂volume

/-- Ableitung der Mollifikation (der Kern wird in das Argument gezogen). -/
def mollDeriv (f : Space → ℝ) (κ : Space → ℝ) (x : Space) : Space →L[ℝ] ℝ :=
  ∫ z, f z • fderiv ℝ κ (x - z) ∂volume

/-! ### 1. Kern-Abschätzungen -/

/-- Außerhalb der abgeschlossenen Kugel ist der Abstand zum Mittelpunkt echt größer als der Radius. -/
theorem norm_sub_lt_of_not_mem_closedBall {x₀ a : Space} {r : ℝ} (ha : a ∉ closedBall x₀ r) :
    r < ‖x₀ - a‖ := by
  by_contra hle
  refine ha ?_
  show dist a x₀ ≤ r
  rw [dist_comm, dist_eq_norm_sub]
  exact not_lt.mp hle

/-- Verschwindet ein Kern in einer Umgebung von `w`, so ist er dort differenzierbar mit
    Ableitung 0 (keine Glattheit nötig). Angewendet: außerhalb der offenen Kugel `ball 0 r`
    verschwindet auch die Ableitung. -/
theorem fderiv_eq_zero_of_vanish {κ : Space → ℝ} {r : ℝ} {w : Space}
    (hsup : ∀ z, r < ‖z‖ → κ z = 0) (hw : r < ‖w‖) : fderiv ℝ κ w = 0 := by
  have hne : {z : Space | r < ‖z‖} ∈ 𝓝 w := (isOpen_lt continuous_const continuous_id.norm).mem_nhds hw
  have h0 : κ =ᶠ[𝓝 w] (fun _ => (0:ℝ)) :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z : Space | r < ‖z‖}, hne, fun z hz => hsup z hz⟩
  exact ((hasFDerivAt_const (0:ℝ) w).congr_of_eventuallyEq h0).fderiv

/-- Beschränktheit der Ableitung eines C¹-Kerns, der außerhalb einer Kugel verschwindet. -/
theorem exists_norm_fderiv_le_of_vanish {κ : Space → ℝ} {r : ℝ} (hκ : ContDiff ℝ 1 κ)
    (hsup : ∀ z, r < ‖z‖ → κ z = 0) :
    ∃ C : NNReal, ∀ w, ‖fderiv ℝ κ w‖₊ ≤ C := by
  have hcont : Continuous (fun w : Space => ‖fderiv ℝ κ w‖) :=
    (hκ.continuous_fderiv one_ne_zero).norm
  obtain ⟨R, hR⟩ := (isCompact_closedBall (0:Space) r).bddAbove_image hcont.continuousOn
  refine ⟨⟨max 0 R, le_max_left _ _⟩, fun w => ?_⟩
  rcases lt_or_ge r ‖w‖ with hw | hw
  · exact le_trans (by rw [fderiv_eq_zero_of_vanish hsup hw]; simp) (zero_le)
  · have hw' : w ∈ closedBall (0:Space) r := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hw
    exact_mod_cast le_trans (hR (mem_image_of_mem _ hw')) (le_max_right _ _)

/-- Zu einer kompakt getragenen Funktion ein Radius, außerhalb dessen sie verschwindet. -/
theorem exists_radius_of_compactSupport {f : Space → ℝ} (hs : HasCompactSupport f) :
    ∃ r : ℝ, ∀ w, r < ‖w‖ → f w = 0 := by
  obtain ⟨R, hR⟩ := (hs.isCompact).bddAbove_image continuous_id.norm.continuousOn
  refine ⟨max 0 R, fun w hw => ?_⟩
  by_contra hf
  have hw' : w ∈ tsupport f := by
    by_contra hn
    exact hf (image_eq_zero_of_notMem_tsupport hn)
  exact lt_irrefl _ (lt_of_lt_of_le hw (le_trans (hR (mem_image_of_mem _ hw')) (le_max_right _ _)))

/-- Der verschobene Kern `a ↦ κ(x − a)` ist stetig. -/
theorem kern_shift_continuous {κ : Space → ℝ} (hκ : Continuous κ) (x : Space) :
    Continuous (fun a => κ (x - a)) := hκ.comp (continuous_const.sub continuous_id)

/-- Der verschobene Kern `a ↦ κ(x − a)` ist kompakt getragen. -/
theorem kern_shift_hasCompactSupport {κ : Space → ℝ} {r : ℝ} (hr : ∀ z, r < ‖z‖ → κ z = 0)
    (x : Space) : HasCompactSupport (fun a => κ (x - a)) :=
  HasCompactSupport.intro' (isCompact_closedBall x r) isClosed_closedBall
    (fun _a ha => hr _ (norm_sub_lt_of_not_mem_closedBall ha))

/-- Die verschobene Ableitung `a ↦ Dκ(x − a)` ist stetig und kompakt getragen. -/
theorem hasCompactSupport_fderiv_shift {κ : Space → ℝ} {r : ℝ}
    (hr : ∀ z, r < ‖z‖ → κ z = 0) (x : Space) :
    HasCompactSupport (fun a => fderiv ℝ κ (x - a)) :=
  HasCompactSupport.intro' (isCompact_closedBall x r) isClosed_closedBall
    (fun _a ha => fderiv_eq_zero_of_vanish hr (norm_sub_lt_of_not_mem_closedBall ha))

/-! ### 2. Lipschitz-Familie und Differentiation unter dem Integral -/

/-- Klassische Kettenregel für `y ↦ c·κ(y − a)`. -/
theorem hasFDerivAt_const_mul_sub {κ : Space → ℝ} {a x₀ : Space} (h : DifferentiableAt ℝ κ (x₀ - a))
    (c : ℝ) : HasFDerivAt (fun y => c * κ (y - a)) (c • fderiv ℝ κ (x₀ - a)) x₀ :=
  ((h.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const a)).congr_fderiv (by simp)).const_mul c

/-- Die Familie `x ↦ c·κ(x − a)` ist auf konvexen Mengen Lipschitz-stetig mit Konstante `|c|·C`,
    sofern `‖Dκ‖ ≤ C`. (Mathlib: Mittelwertsatz auf konvexen Mengen.) -/
theorem lipschitzOnWith_const_mul_sub {c : ℝ} {κ : Space → ℝ} {C : NNReal}
    (hd : ∀ w, DifferentiableAt ℝ κ w) (hb : ∀ w, ‖fderiv ℝ κ w‖₊ ≤ C)
    {s : Set Space} (hs : Convex ℝ s) (a : Space) :
    LipschitzOnWith (Real.nnabs (|c| * (C : ℝ))) (fun x => c * κ (x - a)) s := by
  refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ) (s := s) (f := fun x => c * κ (x - a))
    (C := Real.nnabs (|c| * (C : ℝ))) ?_ ?_ hs
  · intro x hx
    exact (hasFDerivAt_const_mul_sub (hd (x - a)) c).differentiableAt
  · intro x hx
    have h1 : HasFDerivAt (fun y => κ (y - a)) (fderiv ℝ κ (x - a)) x :=
      (hd (x - a)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a) |>.congr_fderiv (by simp)
    rw [(h1.const_mul c).fderiv]
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg c) (NNReal.coe_nonneg C))]
    have hb' : ‖fderiv ℝ κ (x - a)‖ ≤ ((C : NNReal) : ℝ) := by exact_mod_cast hb (x - a)
    exact mul_le_mul_of_nonneg_left hb' (abs_nonneg c)

/-- Differentiation unter dem Integral: Für lokal integrierbares `f` und glatten kompakt getragenen
    Kern `κ` ist `M_κ f` überall differenzierbar mit `D(M_κ f)(x₀) = ∫ f(z) Dκ(x₀ − z) dz`, und
    dieses Integral existiert. -/
theorem hasFDerivAt_moll {f : Space → ℝ} {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hks : HasCompactSupport κ) (hf : LocallyIntegrable f volume) (x₀ : Space) :
    HasFDerivAt (moll f κ) (mollDeriv f κ x₀) x₀ ∧
      Integrable (fun z => f z • fderiv ℝ κ (x₀ - z)) volume := by
  obtain ⟨r, hr⟩ := exists_radius_of_compactSupport hks
  have hκ1 : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  obtain ⟨C, hC⟩ := exists_norm_fderiv_le_of_vanish hκ1 hr
  have hd : ∀ w, DifferentiableAt ℝ κ w := fun w => hκ.differentiable (by simp) w
  have hDc : Continuous (fun a : Space => fderiv ℝ κ (x₀ - a)) :=
    (hκ.continuous_fderiv (by simp)).comp (continuous_const.sub continuous_id)
  have hDk : HasCompactSupport (fun a : Space => fderiv ℝ κ (x₀ - a)) :=
    hasCompactSupport_fderiv_shift hr x₀
  -- Integrierbarkeit der Integranden auf der Kugel K = closedBall x₀ (r + 1)
  have hFx : ∀ x : Space, Integrable (fun a => f a * κ (x - a)) (volume.restrict (closedBall x₀ (r + 1))) := by
    intro x
    have h1 := hf.integrable_smul_left_of_hasCompactSupport (kern_shift_continuous hκ.continuous x)
      (kern_shift_hasCompactSupport hr x)
    have h2 : Integrable (fun a => f a * κ (x - a)) volume :=
      (integrable_congr (Filter.Eventually.of_forall fun a => mul_comm (κ (x - a)) (f a))).mp
        (by simpa only [smul_eq_mul] using h1)
    exact h2.restrict
  have hF' : Integrable (fun a => f a • fderiv ℝ κ (x₀ - a)) (volume.restrict (closedBall x₀ (r + 1))) :=
    (hf.integrable_smul_right_of_hasCompactSupport hDc hDk).restrict
  -- Mathlib: dominierte Differentiation unter dem Integral
  obtain ⟨hInt, hDer⟩ := hasFDerivAt_integral_of_dominated_loc_of_lip
    (s := closedBall x₀ 1) (bound := fun a => |f a| * (C : ℝ))
    (closedBall_mem_nhds x₀ (ε := 1) (by norm_num))
    (Filter.Eventually.of_forall fun x => (hFx x).aestronglyMeasurable)
    (hFx x₀) hF'.aestronglyMeasurable
    (Filter.Eventually.of_forall fun a =>
      lipschitzOnWith_const_mul_sub hd hC (convex_closedBall x₀ 1) a)
    ((hf.integrableOn_isCompact (isCompact_closedBall x₀ (r + 1))).abs.mul_const (C : ℝ))
    (Filter.Eventually.of_forall fun a => hasFDerivAt_const_mul_sub (hd (x₀ - a)) (f a))
  have hKm : MeasurableSet (closedBall x₀ (r + 1)) := isClosed_closedBall.measurableSet
  refine ⟨?_, hf.integrable_smul_right_of_hasCompactSupport hDc hDk⟩
  -- Auf der offenen Kugel um x₀ stimmt das eingeschränkte Integral mit der vollen Mollifikation überein
  have heq : (fun x => ∫ a, f a * κ (x - a) ∂(volume.restrict (closedBall x₀ (r + 1)))) =ᶠ[𝓝 x₀] moll f κ := by
    filter_upwards [ball_mem_nhds x₀ (ε := 1) (by norm_num)] with x hx
    rw [← integral_indicator hKm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ closedBall x₀ (r + 1)
    · simp only [Set.indicator_of_mem ha]
    · rw [Metric.mem_ball, dist_comm x x₀] at hx
      have hxa : r < ‖x - a‖ := by
        have h1 := dist_triangle x₀ x a
        simp only [dist_eq_norm_sub] at h1
        have h2 := norm_sub_lt_of_not_mem_closedBall ha
        have h3 : ‖x₀ - x‖ < 1 := by simpa only [dist_eq_norm_sub] using hx
        linarith
      simp only [Set.indicator_of_notMem ha]
      rw [hr (x - a) hxa]
      simp
  have hDer' := hDer.congr_of_eventuallyEq heq.symm
  have hdeq : (∫ a, f a • fderiv ℝ κ (x₀ - a) ∂(volume.restrict (closedBall x₀ (r + 1)))) =
      mollDeriv f κ x₀ := by
    unfold mollDeriv
    rw [← integral_indicator hKm]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    by_cases ha : a ∈ closedBall x₀ (r + 1)
    · simp only [Set.indicator_of_mem ha]
    · simp only [Set.indicator_of_notMem ha]
      rw [fderiv_eq_zero_of_vanish (w := x₀ - a) hr
        (lt_trans (by linarith : r < r + 1) (norm_sub_lt_of_not_mem_closedBall ha))]
      simp
  rw [hdeq] at hDer'
  exact hDer'

/-- Die Mollifikation eines lokal integrierbaren `f` mit glattem kompakt getragenem Kern ist stetig. -/
theorem continuous_moll {f : Space → ℝ} {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hks : HasCompactSupport κ) (hf : LocallyIntegrable f volume) : Continuous (moll f κ) :=
  Differentiable.continuous (fun x => (hasFDerivAt_moll hκ hks hf x).1.differentiableAt)

/-! ### 3. Vertauschung von Mollifikation und schwachem Gradient -/

/-- Ableitung der gespiegelten Testfunktion `y ↦ κ(x₀ − y)`. -/
theorem fderiv_kern_shift {κ : Space → ℝ} (hκ : ContDiff ℝ 1 κ) (x₀ a : Space) :
    fderiv ℝ (fun y => κ (x₀ - y)) a = -(fderiv ℝ κ (x₀ - a)) := by
  have hinner : HasFDerivAt (fun y : Space => x₀ - y) (0 - ContinuousLinearMap.id ℝ Space) a :=
    (hasFDerivAt_const x₀ a).sub (hasFDerivAt_id a)
  have h2 : HasFDerivAt (κ ∘ fun y => x₀ - y)
      ((fderiv ℝ κ (x₀ - a)).comp (0 - ContinuousLinearMap.id ℝ Space)) a :=
    (hκ.differentiable (by simp) (x₀ - a)).hasFDerivAt.comp a hinner
  have h4 := h2.congr_fderiv (show (fderiv ℝ κ (x₀ - a)).comp (0 - ContinuousLinearMap.id ℝ Space) =
      -(fderiv ℝ κ (x₀ - a)) by ext v; simp)
  exact h4.fderiv
/-- VERTAUSCHUNG. Ist `g` schwacher Gradient von `h` (mit lokal integrierbaren Komponenten), so ist
    die i-te Richtungsableitung der Mollifikation von `h` die Mollifikation von `g_i`:
    `D_i (M_κ h)(x₀) = M_κ (g_i)(x₀)`. -/
theorem moll_weak_commute {h : Space → ℝ} {g : Fin 3 → Space → ℝ} {κ : Space → ℝ}
    (hκ : ContDiff ℝ ∞ κ) (hks : HasCompactSupport κ) (hh : LocallyIntegrable h volume)
    (hw : WeakGradient h g) (x₀ : Space) (i : Fin 3) :
    mollDeriv h κ x₀ (Pi.single i (1 : ℝ)) = moll (g i) κ x₀ := by
  obtain ⟨r, hr⟩ := exists_radius_of_compactSupport hks
  have hκ1 : ContDiff ℝ 1 κ := hκ.of_le (by simp)
  obtain ⟨hder, hint⟩ := hasFDerivAt_moll hκ hks hh x₀
  have h1 : mollDeriv h κ x₀ (Pi.single i (1:ℝ)) =
      ∫ z, h z * fderiv ℝ κ (x₀ - z) (Pi.single i (1:ℝ)) ∂volume := by
    unfold mollDeriv
    rw [ContinuousLinearMap.integral_apply hint]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => rfl)
  -- Testfunktion ζ(y) = κ(x₀ − y)
  have hweak := hw i (fun y => κ (x₀ - y)) (hκ.comp (contDiff_const.sub contDiff_id))
    (kern_shift_hasCompactSupport hr x₀)
  simp only [fderiv_kern_shift hκ1 x₀, neg_apply, mul_neg, integral_neg, neg_inj]
    at hweak
  unfold moll
  rw [h1]
  exact hweak

/-! ### 4. Fubini für die Mollifikation und Young-Ungleichung (2,1) -/

/-- Der nach rechts verschobene Kern `x ↦ κ(x − a)` ist stetig. -/
theorem kern_shiftRight_continuous {κ : Space → ℝ} (hκ : Continuous κ) (a : Space) :
    Continuous (fun x => κ (x - a)) := hκ.comp (continuous_id.sub continuous_const)

/-- Der nach rechts verschobene Kern `x ↦ κ(x − a)` ist kompakt getragen. -/
theorem kern_shiftRight_hasCompactSupport {κ : Space → ℝ} {r : ℝ} (hr : ∀ z, r < ‖z‖ → κ z = 0)
    (a : Space) : HasCompactSupport (fun x => κ (x - a)) :=
  HasCompactSupport.intro' (isCompact_closedBall a r) isClosed_closedBall
    (fun _x hx => hr _ (by rw [norm_sub_rev]; exact norm_sub_lt_of_not_mem_closedBall hx))

/-- Translation `x ↦ x − z`: das Lebesgue-Maß ist translationsinvariant (Mathlib:
    `volume.measurePreserving_sub_right`). -/
theorem integral_kern_shiftRight {κ : Space → ℝ} (z : Space) :
    ∫ x, κ (x - z) ∂volume = ∫ y, κ y ∂volume :=
  (measurePreserving_sub_right volume z).integral_comp (measurableEmbedding_subRight z) κ

/-- FUBINI für die Mollifikation. Ist `f` integrierbar und der Kern stetig, kompakt getragen,
    nichtnegativ mit Masse 1, so ist `M_κ f` integrierbar und `∫ M_κ f = ∫ f`
    (Mathlib: `integrable_prod_iff'`, `integral_integral_swap`; die Iterierten sind Eigenleistung). -/
theorem integral_moll_eq {f : Space → ℝ} {κ : Space → ℝ} (hκc : Continuous κ)
    (hks : HasCompactSupport κ) (hκn : ∀ z, 0 ≤ κ z) (hint : ∫ z, κ z ∂volume = 1)
    (hf : Integrable f) :
    Integrable (moll f κ) ∧ ∫ x, moll f κ x ∂volume = ∫ z, f z ∂volume := by
  obtain ⟨r, hr⟩ := exists_radius_of_compactSupport hks
  have hkin : ∀ z : Space, Integrable (fun x => κ (x - z)) :=
    fun z => (kern_shiftRight_continuous hκc z).integrable_of_hasCompactSupport
      (kern_shiftRight_hasCompactSupport hr z)
  have hshift : ∀ z : Space, ∫ x, κ (x - z) ∂volume = 1 := fun z => by rw [integral_kern_shiftRight, hint]
  have hnorm : ∀ x z : Space, ‖f z * κ (x - z)‖ = ‖f z‖ * κ (x - z) := fun x z => by
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hκn (x - z))]
  have hmeas : AEStronglyMeasurable
      (Function.uncurry (fun x z : Space => f z * κ (x - z))) (volume.prod volume) :=
    (hf.aestronglyMeasurable.comp_snd).mul
      ((hκc.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable)
  have hintF : Integrable (Function.uncurry (fun x z : Space => f z * κ (x - z)))
      (volume.prod volume) := by
    rw [MeasureTheory.integrable_prod_iff' hmeas]
    refine ⟨Filter.Eventually.of_forall fun z => (hkin z).const_mul (f z), ?_⟩
    have heq : (fun z => ∫ x, ‖Function.uncurry (fun x z : Space => f z * κ (x - z)) (x, z)‖ ∂volume) =
        fun z => ‖f z‖ := by
      funext z
      simp only [Function.uncurry_apply_pair, hnorm, Real.norm_eq_abs, integral_const_mul, hshift z, mul_one]
    rw [heq]
    exact hf.norm
  refine ⟨hintF.integral_prod_left, ?_⟩
  unfold moll
  rw [MeasureTheory.integral_integral_swap hintF]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
    simp only [integral_const_mul, hshift z, mul_one])

/-- YOUNG (2,1) für Kerne der Masse 1: `∫ (M_κ g)² ≤ ∫ g²` für `g ∈ L²`.
    Punktweise Jensen `(M_κ g)(x)² ≤ M_κ (g²)(x)` auf dem Wahrscheinlichkeitsmaß mit Dichte
    `κ(x − ·)` (Mathlib: `ConvexOn.map_integral_le`, `Even.convexOn_pow`), dann Fubini. -/
theorem integral_moll_sq_le {g : Space → ℝ} {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ)
    (hks : HasCompactSupport κ) (hκn : ∀ z, 0 ≤ κ z) (hint : ∫ z, κ z ∂volume = 1)
    (hg : MemLp g 2 volume) :
    Integrable (fun x => (moll g κ x)^2) ∧ ∫ x, (moll g κ x)^2 ≤ ∫ x, (g x)^2 := by
  obtain ⟨r, hr⟩ := exists_radius_of_compactSupport hks
  have hκc : Continuous κ := hκ.continuous
  have hg2 : Integrable (fun z => (g z)^2) := hg.integrable_sq
  obtain ⟨hMint, hMeq⟩ := integral_moll_eq hκc hks hκn hint hg2
  -- Punktweise Jensen
  have hP : ∀ x : Space, (moll g κ x)^2 ≤ moll (fun z => (g z)^2) κ x := by
    intro x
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
    -- Integrierbarkeit von g und g² bzgl. ν (Mathlib: MemLp.integrable_mul)
    have hA : Integrable (fun z => (g z)^2) ν := by
      rw [hν, MeasureTheory.integrable_withDensity_iff_integrable_smul₀' hdenm hdenlt]
      refine (integrable_congr (Filter.Eventually.of_forall fun z => ?_)).mp
        ((memLp_one_iff_integrable).mpr hg2 |>.integrable_mul
          (continuous_memLp_of_compact (kern_shift_continuous hκc x)
            (kern_shift_hasCompactSupport hr x) ⊤))
      simp only [htoR, Pi.mul_apply, smul_eq_mul]
      ring
    have hB : Integrable g ν := by
      rw [hν, MeasureTheory.integrable_withDensity_iff_integrable_smul₀' hdenm hdenlt]
      refine (integrable_congr (Filter.Eventually.of_forall fun z => ?_)).mp
        (hg.integrable_mul (continuous_memLp_of_compact (kern_shift_continuous hκc x)
          (kern_shift_hasCompactSupport hr x) 2))
      simp only [htoR, Pi.mul_apply, smul_eq_mul]
      ring
    -- Jensen für die konvexe Funktion t ↦ t² (Mathlib: ConvexOn.map_integral_le, Even.convexOn_pow)
    have hj := (Even.convexOn_pow (n := 2) (by norm_num) : ConvexOn ℝ (Set.univ : Set ℝ) fun t : ℝ => t ^ 2)
      |>.map_integral_le (μ := ν) (f := g) (continuous_id.pow 2).continuousOn isClosed_univ
        (Filter.Eventually.of_forall fun z => Set.mem_univ _) hB hA
    -- Zurück zur Mollifikation
    have heq1 : (∫ z, g z ∂ν) = moll g κ x := by
      rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hdenm hdenlt g]
      unfold moll
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
        simp only [htoR, smul_eq_mul]; ring)
    have heq2 : (∫ z, (g z)^2 ∂ν) = moll (fun z => (g z)^2) κ x := by
      rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hdenm hdenlt (fun z => (g z)^2)]
      unfold moll
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => by
        simp only [htoR, smul_eq_mul]; ring)
    rw [heq1, heq2] at hj
    exact hj
  -- Stetigkeit und Nichtnegativität von M_κ (g²)
  have hgloc : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  have hcont : Continuous (moll g κ) := continuous_moll hκ hks hgloc
  have hMpos : ∀ x, 0 ≤ moll (fun z => (g z)^2) κ x :=
    fun x => integral_nonneg fun z => mul_nonneg (sq_nonneg (g z)) (hκn (x - z))
  have hint2 : Integrable (fun x => (moll g κ x)^2) := by
    refine Integrable.mono' hMint (hcont.pow 2).aestronglyMeasurable ?_
    filter_upwards [Filter.Eventually.of_forall hP] with x hx
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs, abs_of_nonneg (hMpos x)] using hx
  refine ⟨hint2, ?_⟩
  rw [← hMeq]
  exact integral_mono_ae hint2 hMint (Filter.Eventually.of_forall hP)

/-! ### 5. L²-Konvergenz der Mollifikation -/

/-- Umrechnung zwischen `eLpNorm` (Exponent 2; Schreibweise des Mathlib-Dichtesatzes) und dem
    Integral des Quadrats. -/
theorem eLpNorm_two_sq {f : Space → ℝ} (hf : AEStronglyMeasurable f volume)
    (hint : Integrable (fun x => (f x)^2)) :
    (eLpNorm f 2 volume)^2 = ENNReal.ofReal (∫ x, (f x)^2 ∂volume) := by
  have h1 : eLpNorm f ((2 : ℝ≥0) : ℝ≥0∞) volume ^ ((2 : ℝ≥0) : ℝ) =
      ∫⁻ x, ‖f x‖ₑ ^ ((2 : ℝ≥0) : ℝ) ∂volume :=
    eLpNorm_nnreal_pow_eq_lintegral two_ne_zero hf
  have h0 : eLpNorm f 2 volume = eLpNorm f ((2 : ℝ≥0) : ℝ≥0∞) volume := by congr 2
  have h2 : ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have h3 : ∀ x : Space, (‖f x‖ₑ)^2 = ENNReal.ofReal ((f x)^2) := fun x => by
    rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2, sq_abs]
  rw [h2, ENNReal.rpow_natCast] at h1
  simp only [ENNReal.rpow_natCast, h3] at h1
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun x => sq_nonneg (f x))] at h1
  rw [h0, h1]

/-- DICHTHEIT, umgerechnet: Zu `f ∈ L²` und `ε > 0` gibt es eine stetige kompakt getragene
    Funktion `F` mit `∫ (f − F)² ≤ ε²`. (Fremd: der Mathlib-Dichtesatz
    `MemLp.exists_hasCompactSupport_eLpNorm_sub_le`; eigen: die Umrechnung.) -/
theorem exists_continuous_compact_approx {f : Space → ℝ} (hf : MemLp f 2 volume) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ F : Space → ℝ, HasCompactSupport F ∧ Continuous F ∧ MemLp F 2 volume ∧
      ∫ x, (f x - F x)^2 ∂volume ≤ ε^2 := by
  obtain ⟨F, hFcs, hFle, hFc, hFLp⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (p := 2) (by simp) (ε := ENNReal.ofReal ε)
      (by positivity)
  refine ⟨F, hFcs, hFc, hFLp, ?_⟩
  have hae : AEStronglyMeasurable (fun x => f x - F x) volume :=
    hf.aestronglyMeasurable.sub hFc.aestronglyMeasurable
  have hint : Integrable (fun x => ((f x - F x))^2) :=
    (memLp_two_iff_integrable_sq hae).mp (hf.sub hFLp)
  have h2 : eLpNorm (fun x => f x - F x) 2 volume ≤ ENNReal.ofReal ε := hFle
  have h3 : (eLpNorm (fun x => f x - F x) 2 volume)^2 ≤ (ENNReal.ofReal ε)^2 :=
    ENNReal.pow_le_pow_left h2
  rw [← ENNReal.ofReal_pow hε.le 2, eLpNorm_two_sq hae hint] at h3
  exact ENNReal.ofReal_le_ofReal_iff (sq_nonneg ε) |>.mp h3

/-- Linearität der Mollifikation für L²-Funktionen (punktuell). -/
theorem moll_sub {f F : Space → ℝ} {κ : Space → ℝ} (hκc : Continuous κ)
    (hks : HasCompactSupport κ) (hf : MemLp f 2 volume) (hF : MemLp F 2 volume) (x : Space) :
    moll f κ x - moll F κ x = moll (fun z => f z - F z) κ x := by
  obtain ⟨r, hr⟩ := exists_radius_of_compactSupport hks
  have hκ2 : MemLp (fun z => κ (x - z)) 2 volume :=
    continuous_memLp_of_compact (kern_shift_continuous hκc x) (kern_shift_hasCompactSupport hr x) 2
  have hif : Integrable (fun z => f z * κ (x - z)) := hf.integrable_mul hκ2
  have hiF : Integrable (fun z => F z * κ (x - z)) := hF.integrable_mul hκ2
  unfold moll
  rw [← integral_sub hif hiF]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => by simp only []; ring)

/-- `|M_κ F| ≤ M_κ |F|` (punktuell; Mathlib: `norm_integral_le_integral_norm`, Hölder). -/
theorem abs_moll_le {F : Space → ℝ} {κ : Space → ℝ} (hκc : Continuous κ)
    (hks : HasCompactSupport κ) (hFint : Integrable F) (hκn : ∀ z, 0 ≤ κ z) (x : Space) :
    |moll F κ x| ≤ moll (fun z => |F z|) κ x := by
  obtain ⟨r, hr⟩ := exists_radius_of_compactSupport hks
  have hκL : MemLp (fun z => κ (x - z)) ⊤ volume :=
    continuous_memLp_of_compact (kern_shift_continuous hκc x) (kern_shift_hasCompactSupport hr x) ⊤
  have hint := (memLp_one_iff_integrable).mpr hFint |>.integrable_mul hκL
  calc |moll F κ x| = |∫ z, F z * κ (x - z) ∂volume| := rfl
    _ ≤ ∫ z, |F z * κ (x - z)| ∂volume := by
        simpa only [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (fun z => F z * κ (x - z))
    _ = ∫ z, |F z| * κ (x - z) ∂volume := integral_congr_ae (Filter.Eventually.of_forall fun z => by
        simp only [abs_mul, abs_of_nonneg (hκn (x - z))])
    _ = moll (fun z => |F z|) κ x := rfl

/-- L¹-Bound: `∫ |M_κ F| ≤ ∫ |F|` für stetiges kompakt getragenes `F`. -/
theorem integral_abs_moll_le {F : Space → ℝ} {κ : Space → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) (hκ : ContDiff ℝ ∞ κ) (hks : HasCompactSupport κ)
    (hκn : ∀ z, 0 ≤ κ z) (hint : ∫ z, κ z ∂volume = 1) :
    Integrable (fun x => |moll F κ x|) ∧ ∫ x, |moll F κ x| ∂volume ≤ ∫ z, |F z| ∂volume := by
  have hFint : Integrable F := hFc.integrable_of_hasCompactSupport hFs
  have hFloc : LocallyIntegrable F volume :=
    (memLp_one_iff_integrable).mpr hFint |>.locallyIntegrable (by norm_num)
  obtain ⟨hMint, hMeq⟩ := integral_moll_eq hκ.continuous hks hκn hint hFint.abs
  have hcont : Continuous (fun x => |moll F κ x|) := (continuous_moll hκ hks hFloc).abs
  have hint' : Integrable (fun x => |moll F κ x|) :=
    Integrable.mono' hMint hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_moll_le hκ.continuous hks hFint hκn x)
  refine ⟨hint', ?_⟩
  rw [← hMeq]
  exact integral_mono_ae hint' hMint (Filter.Eventually.of_forall fun x => by
    exact abs_moll_le hκ.continuous hks hFint hκn x)

/-- Ist `F` gleichmäßig stetig mit Modul `η` auf dem Trägerradius des Kerns, so ist
    `|M_κ F − F| ≤ η` überall. -/
theorem abs_moll_sub_le_of_uniform {F : Space → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F)
    {κ : Space → ℝ} (hκc : Continuous κ) (hks : HasCompactSupport κ) (hκn : ∀ z, 0 ≤ κ z)
    (hint : ∫ z, κ z ∂volume = 1) {r : ℝ} (hsup : ∀ z, r < ‖z‖ → κ z = 0)
    {η : ℝ} (hη : ∀ x y : Space, ‖x - y‖ ≤ r → |F x - F y| ≤ η) (x : Space) :
    |moll F κ x - F x| ≤ η := by
  obtain ⟨rκ, hrκ⟩ := exists_radius_of_compactSupport hks
  have hFint : Integrable F := hFc.integrable_of_hasCompactSupport hFs
  have hF2 : MemLp F 2 volume := continuous_memLp_of_compact hFc hFs 2
  have hκx : Integrable (fun z => κ (x - z)) :=
    (kern_shift_continuous hκc x).integrable_of_hasCompactSupport (kern_shift_hasCompactSupport hrκ x)
  have hκ2 : MemLp (fun z => κ (x - z)) 2 volume :=
    continuous_memLp_of_compact (kern_shift_continuous hκc x) (kern_shift_hasCompactSupport hrκ x) 2
  have hintw : ∫ z, κ (x - z) ∂volume = 1 := by rw [integral_sub_left_eq x κ]; exact hint
  have hiF : Integrable (fun z => F z * κ (x - z)) := hF2.integrable_mul hκ2
  have hiconst : Integrable (fun z => F x * κ (x - z)) := hκx.const_mul (F x)
  have hinteg : Integrable (fun z => (F z - F x) * κ (x - z)) := by
    have h1 : Integrable (fun z => F z * κ (x - z) - F x * κ (x - z)) := hiF.sub hiconst
    exact (integrable_congr (Filter.Eventually.of_forall fun z =>
      (sub_mul (F z) (F x) (κ (x - z))).symm)).mp h1
  have hEq : moll F κ x - F x = ∫ z, (F z - F x) * κ (x - z) ∂volume := by
    have h2 : F x = ∫ z, F x * κ (x - z) ∂volume := by rw [integral_const_mul, hintw, mul_one]
    unfold moll
    simp only [sub_mul]
    rw [integral_sub hiF hiconst, h2.symm]
  have hpt : ∀ z, ‖(F z - F x) * κ (x - z)‖ ≤ η * κ (x - z) := by
    intro z
    by_cases hz : κ (x - z) = 0
    · simp [hz]
    · have h1 : ‖x - z‖ ≤ r := by
        by_contra hlt
        exact hz (hsup (x - z) (not_le.mp hlt))
      have h2 : |F z - F x| ≤ η := hη z x (by rwa [norm_sub_rev])
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hκn (x - z))]
      exact mul_le_mul_of_nonneg_right h2 (hκn (x - z))
  rw [hEq, ← Real.norm_eq_abs]
  calc ‖∫ z, (F z - F x) * κ (x - z) ∂volume‖
      ≤ ∫ z, ‖(F z - F x) * κ (x - z)‖ ∂volume := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ z, η * κ (x - z) ∂volume :=
        integral_mono_ae hinteg.norm (hκx.const_mul η) (Filter.Eventually.of_forall hpt)
    _ = η := by rw [integral_const_mul, hintw, mul_one]

/-- Gleichmäßige Stetigkeit einer stetigen kompakt getragenen Funktion (Mathlib:
    `Continuous.uniformContinuous_of_tendsto_cocompact`), in der hier benötigten Form. -/
theorem exists_delta_of_compactSupport {F : Space → ℝ} (hFc : Continuous F)
    (hFs : HasCompactSupport F) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y : Space, ‖x - y‖ ≤ δ → |F x - F y| ≤ η := by
  have hzero : {x : Space | F x = 0} ∈ cocompact Space :=
    Filter.mem_cocompact.mpr ⟨tsupport F, hFs.isCompact, fun x hx => image_eq_zero_of_notMem_tsupport hx⟩
  have htend : Tendsto F (cocompact Space) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{x : Space | F x = 0}, hzero, fun x hx => hx.symm⟩)
  have huc : UniformContinuous F := hFc.uniformContinuous_of_tendsto_cocompact htend
  obtain ⟨δ, hδpos, hδ⟩ := (Metric.uniformContinuous_iff.mp huc) η hη
  refine ⟨δ / 2, by linarith, fun x y hxy => ?_⟩
  have h1 : dist (F x) (F y) < η :=
    hδ (by simpa only [dist_eq_norm] using lt_of_le_of_lt hxy (by linarith))
  rw [Real.dist_eq] at h1
  exact le_of_lt h1

/-- Abschätzung für gleichmäßig stetige `F`: `∫ (M_κ F − F)² ≤ η · 2 ∫ |F|`. -/
theorem integral_sq_moll_sub_le {F : Space → ℝ} (hFc : Continuous F) (hFs : HasCompactSupport F)
    {κ : Space → ℝ} (hκ : ContDiff ℝ ∞ κ) (hks : HasCompactSupport κ) (hκn : ∀ z, 0 ≤ κ z)
    (hint : ∫ z, κ z ∂volume = 1) {r : ℝ} (hr : 0 ≤ r) (hsup : ∀ z, r < ‖z‖ → κ z = 0)
    {η : ℝ} (hη : ∀ x y : Space, ‖x - y‖ ≤ r → |F x - F y| ≤ η) :
    Integrable (fun x => (moll F κ x - F x)^2) ∧
      ∫ x, (moll F κ x - F x)^2 ∂volume ≤ η * (2 * ∫ z, |F z| ∂volume) := by
  have hηn : 0 ≤ η := by
    have h0 := hη (0 : Space) (0 : Space) (by simpa using hr)
    simpa using h0
  have hFint : Integrable F := hFc.integrable_of_hasCompactSupport hFs
  have hFloc : LocallyIntegrable F volume :=
    (memLp_one_iff_integrable).mpr hFint |>.locallyIntegrable (by norm_num)
  have hmc : Continuous (moll F κ) := continuous_moll hκ hks hFloc
  -- kompakter Träger der Mollifikation
  obtain ⟨R, hR⟩ := exists_radius_of_compactSupport hFs
  have hcs : HasCompactSupport (moll F κ) := by
    refine HasCompactSupport.intro' (isCompact_closedBall (0:Space) (R + r)) isClosed_closedBall ?_
    intro x hx
    have hxn : R + r < ‖x‖ := by
      by_contra hle
      exact hx (by simpa only [Metric.mem_closedBall, dist_zero_right] using not_lt.mp hle)
    have hz : ∀ z : Space, F z * κ (x - z) = 0 := by
      intro z
      by_cases hk : κ (x - z) = 0
      · simp [hk]
      · have h1 : ‖x - z‖ ≤ r := by
          by_contra hlt
          exact hk (hsup (x - z) (not_le.mp hlt))
        have htri := dist_triangle x z 0
        simp only [dist_eq_norm_sub, sub_zero] at htri
        rw [hR z (by linarith)]
        simp
    unfold moll
    rw [← integral_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => hz z)
  have habsint : Integrable (fun x => |moll F κ x|) :=
    hmc.abs.integrable_of_hasCompactSupport hcs.abs
  have hMaj : Integrable (fun x => η * (|moll F κ x| + |F x|)) :=
    (habsint.add hFint.abs).const_mul η
  have hpt : ∀ x : Space, (moll F κ x - F x)^2 ≤ η * (|moll F κ x| + |F x|) := by
    intro x
    have h1 := abs_moll_sub_le_of_uniform hFc hFs hκ.continuous hks hκn hint hsup hη x
    have h2 := abs_sub (moll F κ x) (F x)
    have h3 : (moll F κ x - F x)^2 ≤ η * |moll F κ x - F x| := by
      have h4 : |moll F κ x - F x|^2 ≤ η * |moll F κ x - F x| := by
        nlinarith [mul_nonneg (sub_nonneg.mpr h1) (abs_nonneg (moll F κ x - F x))]
      rwa [sq_abs] at h4
    exact h3.trans (mul_le_mul_of_nonneg_left h2 hηn)
  have hint' : Integrable (fun x => (moll F κ x - F x)^2) := by
    refine Integrable.mono' hMaj ((hmc.sub hFc).pow 2).aestronglyMeasurable ?_
    filter_upwards [Filter.Eventually.of_forall hpt] with x hx
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using hx
  refine ⟨hint', ?_⟩
  calc ∫ x, (moll F κ x - F x)^2 ∂volume
      ≤ ∫ x, η * (|moll F κ x| + |F x|) ∂volume :=
        integral_mono_ae hint' hMaj (Filter.Eventually.of_forall hpt)
    _ = η * (∫ x, |moll F κ x| ∂volume + ∫ x, |F x| ∂volume) := by
        rw [integral_const_mul, integral_add habsint hFint.abs]
    _ ≤ η * (2 * ∫ x, |F x| ∂volume) := by
        obtain ⟨h1, h2⟩ := integral_abs_moll_le hFc hFs hκ hks hκn hint
        exact mul_le_mul_of_nonneg_left (by linarith) hηn

/-- L²-KONVERGENZ der Mollifikation: Für `f ∈ L²` gilt `∫ (M_{κ_n} f − f)² → 0` für die
    Kernfolge `κ_n = (kern n).normed volume`. Bausteine: Dichte glatter... stetiger kompakt
    getragener Funktionen (fremd), Young (2,1) (eigen), gleichmäßige Stetigkeit (fremd, umgeformt),
    Zerlegung `f = F + (f − F)` (eigen). -/
theorem tendsto_integral_sq_moll_sub {f : Space → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ x, (moll f ((kern n).normed volume) x - f x)^2 ∂volume) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  have hloc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  -- Eigenschaften der Kerne
  have hs : ∀ n, ContDiff ℝ ∞ ((kern n).normed volume) := fun n => (kern n).contDiff_normed (n := ⊤)
  have hcs : ∀ n, HasCompactSupport ((kern n).normed volume) := fun n => (kern n).hasCompactSupport_normed
  have hnn : ∀ n z, 0 ≤ (kern n).normed volume z := fun n z => (kern n).nonneg_normed z
  have hin : ∀ n, ∫ z, (kern n).normed volume z ∂volume = 1 := fun n => (kern n).integral_normed
  have hv : ∀ n z, (kern n).rOut < ‖z‖ → (kern n).normed volume z = 0 := by
    intro n z hz
    by_contra h
    have hmem : z ∈ Function.support ((kern n).normed volume) := by
      by_contra h0
      exact h (Function.notMem_support.mp h0)
    rw [(kern n).support_normed_eq, Metric.mem_ball, dist_zero_right] at hmem
    exact lt_irrefl _ (lt_of_lt_of_le hz hmem.le)
  have hrnneg : ∀ n, 0 ≤ (kern n).rOut := fun n =>
    le_trans (kern n).rIn_pos.le (kern n).rIn_lt_rOut.le
  -- Wahl der Fehlergrößen
  set ε₁ : ℝ := min (ε / 2) 1 with hε₁
  have hε₁pos : 0 < ε₁ := lt_min (by linarith) (by norm_num)
  have hε₁le : ε₁ ≤ 1 := min_le_right _ _
  have hε₁lt : ε₁ < ε := by
    have h0 : min (ε / 2) 1 ≤ ε / 2 := min_le_left _ _
    linarith
  obtain ⟨F, hFcs, hFc, hFLp, hFA⟩ :=
    exists_continuous_compact_approx hf (ε := ε₁ / 8) (by linarith)
  set g : Space → ℝ := fun z => f z - F z with hgdef
  have hFA' : ∫ x, (g x)^2 ∂volume ≤ (ε₁ / 8)^2 := hFA
  have hgLp : MemLp g 2 volume := hf.sub hFLp
  have hFA2 : 8 * ∫ x, (g x)^2 ∂volume ≤ ε₁ / 8 := by
    have h2 : (ε₁ / 8)^2 ≤ (ε₁ / 8) * (1 / 8) := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by gcongr) (by positivity)
    calc 8 * ∫ x, (g x)^2 ∂volume ≤ 8 * (ε₁ / 8)^2 := by gcongr
      _ ≤ 8 * ((ε₁ / 8) * (1 / 8)) := by gcongr
      _ = ε₁ / 8 := by ring
  set B : ℝ := ∫ z, |F z| ∂volume with hBdef
  set η : ℝ := ε₁ / (16 * (B + 1)) with hηdef
  have hBn : 0 ≤ B := integral_nonneg fun z => abs_nonneg (F z)
  have hηpos : 0 < η := by rw [hηdef]; positivity
  have hηB : η * (2 * B) * 2 ≤ ε₁ / 4 := by
    have h2 : (4 * B) / (16 * (B + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h3 : η * (2 * B) * 2 = ε₁ * ((4 * B) / (16 * (B + 1))) := by
      rw [hηdef]; field_simp; ring
    rw [h3]
    have h4 := mul_le_mul_of_nonneg_left h2 hε₁pos.le
    linarith
  obtain ⟨δ, hδpos, hδ⟩ := exists_delta_of_compactSupport hFc hFcs hηpos
  -- Für alle großen n
  filter_upwards [Filter.Tendsto.eventually_lt kern_tendsto tendsto_const_nhds hδpos] with n hn
  have hηF : ∀ x y : Space, ‖x - y‖ ≤ (kern n).rOut → |F x - F y| ≤ η :=
    fun x y hxy => hδ x y (le_of_lt (lt_of_le_of_lt hxy hn))
  obtain ⟨hintF2, hE⟩ := integral_sq_moll_sub_le hFc hFcs (hs n) (hcs n) (hnn n) (hin n) (hrnneg n)
    (hv n) hηF
  rw [← hBdef] at hE
  obtain ⟨hintg2, hS3⟩ := integral_moll_sq_le (hs n) (hcs n) (hnn n) (hin n) hgLp
  have hdecomp : ∀ x : Space, moll f ((kern n).normed volume) x - f x =
      (moll F ((kern n).normed volume) x - F x) + (moll g ((kern n).normed volume) x - g x) := by
    intro x
    have h1 : moll f ((kern n).normed volume) x - moll F ((kern n).normed volume) x =
        moll g ((kern n).normed volume) x :=
      moll_sub (hs n).continuous (hcs n) hf hFLp x
    have h2 : g x = f x - F x := rfl
    linarith
  have hpt : ∀ x : Space, (moll f ((kern n).normed volume) x - f x)^2 ≤
      2 * (moll F ((kern n).normed volume) x - F x)^2 +
      4 * (moll g ((kern n).normed volume) x)^2 + 4 * (g x)^2 := by
    intro x
    rw [hdecomp x]
    nlinarith [sq_nonneg ((moll F ((kern n).normed volume) x - F x) -
        (moll g ((kern n).normed volume) x - g x)),
      sq_nonneg (moll g ((kern n).normed volume) x + g x)]
  have hmcf : Continuous (moll f ((kern n).normed volume)) := continuous_moll (hs n) (hcs n) hloc
  have hintg2' : Integrable (fun x => (g x)^2) := hgLp.integrable_sq
  have hM1 : Integrable (fun x => 2 * (moll F ((kern n).normed volume) x - F x)^2) :=
    hintF2.const_mul 2
  have hM3 : Integrable (fun x => 4 * (moll g ((kern n).normed volume) x)^2) :=
    hintg2.const_mul 4
  have hM4 : Integrable (fun x => 4 * (g x)^2) := hintg2'.const_mul 4
  have hM13 : Integrable (fun x => 2 * (moll F ((kern n).normed volume) x - F x)^2 +
      4 * (moll g ((kern n).normed volume) x)^2) := by
    rw [← Pi.add_def]
    exact hM1.add hM3
  have hintMaj : Integrable (fun x => 2 * (moll F ((kern n).normed volume) x - F x)^2 +
      4 * (moll g ((kern n).normed volume) x)^2 + 4 * (g x)^2) := by
    rw [← Pi.add_def]
    exact hM13.add hM4
  have hintL : Integrable (fun x => (moll f ((kern n).normed volume) x - f x)^2) := by
    refine Integrable.mono' hintMaj ((hmcf.aestronglyMeasurable.sub hfm).pow 2) ?_
    filter_upwards [Filter.Eventually.of_forall hpt] with x hx
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using hx
  have hI := integral_mono_ae hintL hintMaj (Filter.Eventually.of_forall hpt)
  have hI2 : ∫ x, (2 * (moll F ((kern n).normed volume) x - F x)^2 +
      4 * (moll g ((kern n).normed volume) x)^2 + 4 * (g x)^2) ∂volume =
      2 * ∫ x, (moll F ((kern n).normed volume) x - F x)^2 ∂volume +
      4 * ∫ x, (moll g ((kern n).normed volume) x)^2 ∂volume +
      4 * ∫ x, (g x)^2 ∂volume := by
    rw [integral_add hM13 hM4, integral_const_mul, integral_add hM1 hM3,
      integral_const_mul, integral_const_mul]
  have hmain : ∫ x, (moll f ((kern n).normed volume) x - f x)^2 ∂volume ≤ 3 * ε₁ / 8 := by
    have h4 := mul_le_mul_of_nonneg_left hE (show (0:ℝ) ≤ 2 by norm_num)
    have h5 := mul_le_mul_of_nonneg_left hS3 (show (0:ℝ) ≤ 4 by norm_num)
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  calc ∫ x, (moll f ((kern n).normed volume) x - f x)^2 ∂volume ≤ 3 * ε₁ / 8 := hmain
    _ < ε := by linarith

end SSZ.M1

#print axioms SSZ.M1.norm_sub_lt_of_not_mem_closedBall
#print axioms SSZ.M1.fderiv_eq_zero_of_vanish
#print axioms SSZ.M1.exists_norm_fderiv_le_of_vanish
#print axioms SSZ.M1.exists_radius_of_compactSupport
#print axioms SSZ.M1.kern_shift_continuous
#print axioms SSZ.M1.kern_shift_hasCompactSupport
#print axioms SSZ.M1.hasCompactSupport_fderiv_shift
#print axioms SSZ.M1.lipschitzOnWith_const_mul_sub
#print axioms SSZ.M1.hasFDerivAt_const_mul_sub
#print axioms SSZ.M1.hasFDerivAt_moll
#print axioms SSZ.M1.continuous_moll
#print axioms SSZ.M1.fderiv_kern_shift
#print axioms SSZ.M1.moll_weak_commute
#print axioms SSZ.M1.kern_shiftRight_continuous
#print axioms SSZ.M1.kern_shiftRight_hasCompactSupport
#print axioms SSZ.M1.integral_kern_shiftRight
#print axioms SSZ.M1.integral_moll_eq
#print axioms SSZ.M1.integral_moll_sq_le
#print axioms SSZ.M1.eLpNorm_two_sq
#print axioms SSZ.M1.exists_continuous_compact_approx
#print axioms SSZ.M1.moll_sub
#print axioms SSZ.M1.abs_moll_le
#print axioms SSZ.M1.integral_abs_moll_le
#print axioms SSZ.M1.abs_moll_sub_le_of_uniform
#print axioms SSZ.M1.exists_delta_of_compactSupport
#print axioms SSZ.M1.integral_sq_moll_sub_le
#print axioms SSZ.M1.tendsto_integral_sq_moll_sub
