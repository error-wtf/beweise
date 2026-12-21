import ElemLaplaceSwap
import EtaHolomorphicExtension

/-!
# A11DirectClosure — Vollständige analytische Schließung von `A11-DIRECT`

Dieses Modul verbindet sämtliche Bausteine von `RH_A11/` zu einem vollständigen,
`sorry`-freien Beweis des analytischen Landau–Mellin–Zeta-Consumers (`A11-DIRECT`),
ausschließlich auf den Standardaxiomen `[propext, Classical.choice, Quot.sound]`:

1. `elemMellinClosed_differentiable`: Der elementare Zweifenster-Kern `elemMellinClosed`
   ist eine **ganze Funktion** auf ganz `ℂ` (hebbare Singularität bei `s = 0` mit Wert `0`).
2. `laplaceMoments_summable`: Konvergiert `g(u) * exp(-(b - δ) * u)` auf `Ioi 0` (`g ≥ 0`),
   so ist die Momentenreihe `∑' n, (t^n / n!) * ∫ u^n g(u) exp(-b u) du` für jedes
   `0 ≤ t < δ` konvergent.
3. `laplaceC_hasFPowerSeriesOnBall`: Die komplexe Laplace-Transformierte `laplaceC g`
   besitzt bei jedem reellen `b` eine konvergente Potenzreihe mit den Momenten-Koeffizienten
   auf `eball (b : ℂ) (ENNReal.ofReal δ)`.
4. `laplaceC_differentiableAt`: Konvergiert `g(u) * exp(-σ * u)` auf `Ioi 0`, so ist
   `laplaceC g` auf der gesamten offenen Halbebene `{s : ℂ | σ < s.re}` holomorph.
5. `laplaceC_eq_elemQ_of_re_pos`: Unter dem einseitigen Producer `T_*(X) ≥ -C * X^a`
   (`X ≥ 1`) gilt für `0 < Re(s)` exakt `laplaceC g s = elemQ C a s`.
6. `product_identity_of_elem_producer`: Über `compact_interval_uniform_ball`,
   Cauchy-Potenzreihen (`hasFPowerSeriesOnBall`), Eindeutigkeit der Potenzreihenkoeffizienten,
   `laplace_step_left`, `laplace_finite_continuation` und die **unbedingte** reelle
   Nichtverschwindung `zetaJ_ne_zero_of_real_gt_neg_one_uncond` wird die holomorphe
   Produktidentität auf der gesamten Halbebene `a < Re(s)` bewiesen.
7. **`riemannHypothesis_of_elem_producer`**: Reduktion von Mathlibs `RiemannHypothesis`
   **ausschließlich** auf den expliziten einseitigen arithmetischen Producer
   `∀ ε ∈ (0, 1/2), ∃ C : ℝ, ∀ X ≥ 1, -C * X^(-1/2 + ε) ≤ T_*(X)`.

**Ehrlicher Forschungsstatus:** Der analytische Consumer `A11-DIRECT` ist damit
geschlossen; der unbedingte arithmetische Producer selbst und damit ein unbedingter
Beweis von `RiemannHypothesis` bleiben weiterhin **offen**.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex Metric
open scoped ENNReal Topology Nat ArithmeticFunction

namespace RH.A11.Closure

open RH.A11 RH.A11.Elem RH.A11.Dirichlet RH.A11.Zeta
open RH.A11.RealZeta RH.A11.EtaExt RH.A11.Laplace RH.A11.Swap RH.A11.Continuation

noncomputable section

/-- Die geschlossene Mellin-Funktion `elemMellinClosed` ist auf ganz `ℂ` holomorph. -/
theorem elemMellinClosed_differentiable : Differentiable ℂ elemMellinClosed := by
  have hdiff_ne : ∀ {s : ℂ}, s ≠ 0 → DifferentiableAt ℂ elemMellinClosed s := by
    intro s hs
    have hA_diff : DifferentiableAt ℂ (fun w : ℂ => (eA : ℂ) ^ w) s :=
      (differentiableAt_const _).cpow differentiableAt_id (Or.inl (by simp [eA_pos]))
    have hQ_diff : DifferentiableAt ℂ (fun w : ℂ => (eQ : ℂ) ^ w) s :=
      (differentiableAt_const _).cpow differentiableAt_id
        (Or.inl (by simp; linarith [eQ_gt_one]))
    have hd : DifferentiableAt ℂ
        (fun w : ℂ => -((eA : ℂ) ^ w) * (((eQ : ℂ) ^ w - 1) ^ 2) / w) s :=
      ((hA_diff.neg.mul ((hQ_diff.sub (differentiableAt_const 1)).pow 2)).div
        differentiableAt_id hs)
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with w hw
    simp [elemMellinClosed, show w ≠ 0 from hw]
  intro s
  by_cases hs : s = 0
  · subst hs
    have hcont : ContinuousAt elemMellinClosed 0 := by
      have hslope : Tendsto (fun w : ℂ => ((eQ : ℂ) ^ w - 1) / w)
          (nhdsWithin 0 {0}ᶜ) (nhds (Complex.log (eQ : ℂ))) := by
        have hderiv : HasDerivAt (fun w : ℂ => (eQ : ℂ) ^ w) (Complex.log (eQ : ℂ)) 0 := by
          have := (hasDerivAt_const (0 : ℂ) (eQ : ℂ)).cpow (hasDerivAt_id (0 : ℂ))
            (Or.inl (by simp; linarith [eQ_gt_one]))
          simpa using this
        have := hderiv.tendsto_slope_zero
        refine this.congr fun w => ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hQ0 : Tendsto (fun w : ℂ => (eQ : ℂ) ^ w - 1) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hc : ContinuousAt (fun w : ℂ => (eQ : ℂ) ^ w - 1) 0 :=
          ((differentiableAt_const _).cpow differentiableAt_id
            (Or.inl (by simp; linarith [eQ_gt_one]))).continuousAt.sub continuousAt_const
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hA0 : Tendsto (fun w : ℂ => -((eA : ℂ) ^ w)) (nhdsWithin 0 {0}ᶜ) (nhds (-1)) := by
        have hc : ContinuousAt (fun w : ℂ => -((eA : ℂ) ^ w)) 0 :=
          ((differentiableAt_const _).cpow differentiableAt_id
            (Or.inl (by simp [eA_pos]))).continuousAt.neg
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      have hprod : Tendsto (fun w : ℂ => -((eA : ℂ) ^ w) * ((eQ : ℂ) ^ w - 1) *
          (((eQ : ℂ) ^ w - 1) / w)) (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        simpa using (hA0.mul hQ0).mul hslope
      have hlim : Tendsto elemMellinClosed (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hw0 : w ≠ 0 := by simpa using hw
        simp only [elemMellinClosed, hw0, ↓reduceIte]
        ring
      exact (continuousWithinAt_compl_self (f := elemMellinClosed) (x := (0 : ℂ))).mp
        (by simpa [ContinuousWithinAt, elemMellinClosed] using hlim)
    have hdiff_punc : ∀ᶠ z in nhdsWithin (0 : ℂ) {0}ᶜ, DifferentiableAt ℂ elemMellinClosed z := by
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact hdiff_ne (by simpa using hz)
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      hdiff_punc hcont).differentiableAt
  · exact hdiff_ne hs

/-- Komplexe Laplace-Transformierte einer reellen Funktion `g` auf `(0, ∞)`. -/
def laplaceC (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-s * (u : ℂ))

/-- Hilfsfunktion `Q(s) = ((s - J(s)) * Ŵ_*(s)) / J(s) + C / (s - a)`. -/
def elemQ (C a : ℝ) (s : ℂ) : ℂ :=
  ((s - zetaJ s) * elemMellinClosed s) / zetaJ s + (C : ℂ) / (s - (a : ℂ))

/-- Momenten-Koeffizienten der Laplace-Reihe bei reellem Entwicklungspunkt `b`. -/
def momentCoeff (g : ℝ → ℝ) (b : ℝ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n / (n ! : ℂ)) *
    ∫ u in Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)

/-- `elemQ C a` ist holomorph auf `{s : ℂ | a < s.re ∧ zetaJ s ≠ 0}`. -/
theorem elemQ_differentiableAt {C a : ℝ} {s : ℂ} (hre : a < s.re) (hJ : zetaJ s ≠ 0) :
    DifferentiableAt ℂ (elemQ C a) s := by
  unfold elemQ
  have h1 : DifferentiableAt ℂ (fun w : ℂ => (w - zetaJ w) * elemMellinClosed w) s :=
    (differentiableAt_id.sub (zetaJ_differentiable s)).mul (elemMellinClosed_differentiable s)
  have hne_a : s - (a : ℂ) ≠ 0 := by
    intro h
    have : s = (a : ℂ) := sub_eq_zero.mp h
    rw [this] at hre; simp at hre
  exact (h1.div (zetaJ_differentiable s) hJ).add
    ((differentiableAt_const (C : ℂ)).div (differentiableAt_id.sub (differentiableAt_const (a : ℂ))) hne_a)

/-- Summierbarkeit der reellen Momentenreihe für `0 ≤ t < δ` aus Integrabilität bei `b - δ`. -/
theorem laplaceMoments_summable {g : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    {b δ t : ℝ} (hδ : 0 < δ) (ht0 : 0 ≤ t) (htδ : t < δ)
    (hint : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - δ) * u)) (Ioi (0 : ℝ))) :
    Summable (fun n : ℕ =>
      (t ^ n / (n ! : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) := by
  have hm_int : ∀ n : ℕ,
      IntegrableOn (fun u : ℝ => u ^ n * g u * Real.exp (-b * u)) (Ioi (0 : ℝ)) :=
    moment_integrableOn_of_laplace_shift hg_m hg_nn hδ hint
  have hnn_m : ∀ n : ℕ,
      0 ≤ (t ^ n / (n ! : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) :=
    fun n => mul_nonneg (by positivity) (integral_nonneg_of_ae
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have := hg_nn u hu; have : 0 < u := hu; positivity))
  have hmaj_lint : (∑' n : ℕ, ENNReal.ofReal ((t ^ n / (n ! : ℝ)) *
      ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u))) ≤
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u * Real.exp (-(b - δ) * u)) := by
    have hstep : ∀ n : ℕ,
        ENNReal.ofReal ((t ^ n / (n ! : ℝ)) *
          ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) =
        ∫⁻ u in Ioi (0 : ℝ),
          ENNReal.ofReal ((t * u) ^ n / (n ! : ℝ) * (g u * Real.exp (-b * u))) := by
      intro n
      have hnn_u : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ n * g u * Real.exp (-b * u) := by
        intro u hu; have := hg_nn u hu; have : 0 < u := hu; positivity
      rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal (hm_int n)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                exact hnn_u u hu),
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_pow]; ring
    simp_rw [hstep]
    rw [← lintegral_tsum (fun n => by
      have hm : Measurable (fun u : ℝ => (t * u) ^ n / (n ! : ℝ)) := by fun_prop
      exact ENNReal.measurable_ofReal.comp_aemeasurable
        ((hm.aestronglyMeasurable.mul (hg_m.mul
          (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable)).aemeasurable))]
    refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    have hgnn : 0 ≤ g u := hg_nn u hu
    have hfac : ∀ n : ℕ,
        ENNReal.ofReal ((t * u) ^ n / (n ! : ℝ) * (g u * Real.exp (-b * u))) =
        ENNReal.ofReal ((t * u) ^ n / (n ! : ℝ)) * ENNReal.ofReal (g u * Real.exp (-b * u)) :=
      fun n => ENNReal.ofReal_mul (by positivity)
    simp_rw [hfac]
    rw [ENNReal.tsum_mul_right, ← ennreal_exp_eq_tsum (mul_nonneg ht0 hu_pos.le),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    calc Real.exp (t * u) * (g u * Real.exp (-b * u))
        = g u * (Real.exp (t * u) * Real.exp (-b * u)) := by ring
      _ = g u * Real.exp (-(b - t) * u) := by rw [← Real.exp_add]; congr 2; ring
      _ ≤ g u * Real.exp (-(b - δ) * u) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hgnn
  have hfin : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u * Real.exp (-(b - δ) * u))) ≠ ⊤ := by
    have hlt := hint.hasFiniteIntegral
    refine ne_top_of_le_ne_top hlt.ne (setLIntegral_mono' measurableSet_Ioi fun u hu => ?_)
    have hgnn : 0 ≤ g u := hg_nn u hu
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hgnn (Real.exp_nonneg _))]
  have hsum_enn : (∑' n : ℕ, ENNReal.ofReal ((t ^ n / (n ! : ℝ)) *
      ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u))) ≠ ⊤ :=
    ne_top_of_le_ne_top hfin hmaj_lint
  exact (ENNReal.summable_toReal hsum_enn).congr fun n => ENNReal.toReal_ofReal (hnn_m n)

/-- Norm der Momenten-Koeffizienten bei nichtnegativem `g`. -/
theorem norm_momentCoeff_eq {g : ℝ → ℝ}
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u) (b : ℝ) (n : ℕ) :
    ‖momentCoeff g b n‖ =
      (1 / (n ! : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) := by
  unfold momentCoeff
  have hnn_int : 0 ≤ ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) :=
    integral_nonneg_of_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                              have := hg_nn u hu; have : 0 < u := hu; positivity)
  have hcast : (∫ u in Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) =
      ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcast, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hnn_int]

/-- `laplaceC g` hat bei jedem reellen `b` die Momenten-Potenzreihe auf `eball (b : ℂ) δ`. -/
theorem laplaceC_hasFPowerSeriesOnBall {g : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    {b δ : ℝ} (hδ : 0 < δ)
    (hint : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - δ) * u)) (Ioi (0 : ℝ))) :
    HasFPowerSeriesOnBall (laplaceC g)
      (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b))
      (b : ℂ) (ENNReal.ofReal δ) := by
  set p := FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)
  refine ⟨?_, ENNReal.ofReal_pos.mpr hδ, ?_⟩
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have ht_lt : max 0 (δ - ε) < δ := max_lt hδ (by linarith)
    set t : ℝ := max 0 (δ - ε)
    have ht0 : 0 ≤ t := le_max_left _ _
    have hsum_t : Summable (fun n : ℕ =>
        (t ^ n / (n ! : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) :=
      laplaceMoments_summable hg_m hg_nn hδ ht0 ht_lt hint
    have hbdd : ∃ C : ℝ, ∀ n : ℕ,
        (t ^ n / (n ! : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) ≤ C := by
      have htend := hsum_t.tendsto_atTop_zero
      obtain ⟨C, hC⟩ := htend.bddAbove_range
      exact ⟨C, fun n => hC ⟨n, rfl⟩⟩
    obtain ⟨C, hC⟩ := hbdd
    have hrad : ENNReal.ofReal t ≤ p.radius := by
      have hr : (Real.toNNReal t : ℝ≥0∞) ≤ p.radius := by
        refine p.le_radius_of_bound C fun n => ?_
        have hnorm_p : ‖p n‖ ≤ ‖momentCoeff g b n‖ := by
          refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m => ?_
          simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
            ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul, norm_mul,
            norm_prod, le_refl]
        rw [Real.coe_toNNReal t ht0]
        calc ‖p n‖ * t ^ n
            ≤ ‖momentCoeff g b n‖ * t ^ n := by gcongr
          _ = (1 / (n ! : ℝ)) * (∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) * t ^ n := by
              rw [norm_momentCoeff_eq hg_nn b n]
          _ = (t ^ n / (n ! : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) := by ring
          _ ≤ C := hC n
      rwa [ENNReal.ofReal]
    have hle_sum : ENNReal.ofReal δ ≤ ENNReal.ofReal t + (ε : ℝ≥0∞) := by
      have : δ ≤ t + ε := by
        have := le_max_right (0 : ℝ) (δ - ε); linarith
      calc ENNReal.ofReal δ
          ≤ ENNReal.ofReal (t + ε) := ENNReal.ofReal_le_ofReal this
        _ = ENNReal.ofReal t + ENNReal.ofReal ε := ENNReal.ofReal_add ht0 (by exact_mod_cast hε.le)
        _ = ENNReal.ofReal t + (ε : ℝ≥0∞) := by simp
    exact hle_sum.trans (by gcongr)
  · intro z hz
    have hz_lt : ‖z‖ < δ := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hz
    unfold laplaceC
    rw [laplace_hasSum_taylor_moments hg_m hg_nn hint hz_lt]
    have hsum_norm : Summable (fun n : ℕ =>
        ‖((-z) ^ n / (n ! : ℂ)) *
          ∫ u in Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)‖) := by
      refine (laplaceMoments_summable hg_m hg_nn hδ (norm_nonneg z) hz_lt hint).congr fun n => ?_
      have hnn_int : 0 ≤ ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) :=
        integral_nonneg_of_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                                  have := hg_nn u hu; have : 0 < u := hu; positivity)
      have hcast : (∫ u in Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) =
          ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) :=
        integral_ofReal
      rw [hcast, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast,
          Complex.norm_real, Real.norm_of_nonneg hnn_int]
    have hsum_c : Summable (fun n : ℕ => ((-z) ^ n / (n ! : ℂ)) *
        ∫ u in Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) :=
      Summable.of_norm hsum_norm
    have hrew : (fun n : ℕ => p n (fun _ => z)) =
        fun n : ℕ => ((-z) ^ n / (n ! : ℂ)) *
          ∫ u in Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by
      funext n
      simp only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, momentCoeff]
      rw [show (-z) ^ n = (-1 : ℂ) ^ n * z ^ n by rw [← mul_pow]; congr 1; ring]
      ring
    rw [hrew]
    exact hsum_c.hasSum

/-- Aus Integrabilität bei `σ` folgt Holomorphie von `laplaceC g` auf `{s : ℂ | σ < s.re}`. -/
theorem laplaceC_differentiableAt {g : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    {σ : ℝ} (hint : IntegrableOn (fun u : ℝ => g u * Real.exp (-σ * u)) (Ioi (0 : ℝ)))
    {s : ℂ} (hs : σ < s.re) :
    DifferentiableAt ℂ (laplaceC g) s := by
  set δ : ℝ := (s.re - σ) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set σ' : ℝ := s.re - δ
  have hσ'_eq : σ' = (s.re + σ) / 2 := by dsimp [σ', δ]; ring
  have hσ_lt_σ' : σ < σ' := by linarith
  have hσ'_lt_re : σ' < s.re := by linarith
  let F' : ℂ → ℂ → ℝ → ℂ := fun _ w u =>
    (-(u : ℂ)) * (g u : ℂ) * Complex.exp (-w * (u : ℂ))
  let F : ℂ → ℝ → ℂ := fun w u => (g u : ℂ) * Complex.exp (-w * (u : ℂ))
  let bound : ℝ → ℝ := fun u => u * g u * Real.exp (-σ' * u)
  have hbound_int : IntegrableOn bound (Ioi (0 : ℝ)) := by
    have hshift : IntegrableOn (fun u : ℝ => g u * Real.exp (-(σ' - (σ' - σ)) * u)) (Ioi (0 : ℝ)) := by
      simpa [show σ' - (σ' - σ) = σ by ring] using hint
    simpa [bound] using moment_integrableOn_of_laplace_shift hg_m hg_nn (sub_pos.mpr hσ_lt_σ') hshift 1
  have hF_meas : ∀ᶠ w in nhds s, AEStronglyMeasurable (F w) (volume.restrict (Ioi (0 : ℝ))) :=
    Eventually.of_forall fun w => by
      have hm_e : Measurable (fun u : ℝ => Complex.exp (-w * (u : ℂ))) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_m).mul hm_e.aestronglyMeasurable
  have hF_int : IntegrableOn (F s) (Ioi (0 : ℝ)) := by
    refine hint.mono' ?_ ?_
    · have hm_e : Measurable (fun u : ℝ => Complex.exp (-s * (u : ℂ))) :=
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_m).mul hm_e.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have hgnn : 0 ≤ g u := hg_nn u hu
      dsimp only [F]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgnn, Complex.norm_exp]
      have hre : (-s * (u : ℂ)).re = -s.re * u := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hgnn
  have hF'_meas : AEStronglyMeasurable (F' 0 s) (volume.restrict (Ioi (0 : ℝ))) := by
    have hm1 : Measurable (fun u : ℝ => -(u : ℂ)) := Complex.continuous_ofReal.neg.measurable
    have hm2 : Measurable (fun u : ℝ => Complex.exp (-s * (u : ℂ))) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
    exact (hm1.aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hg_m)).mul hm2.aestronglyMeasurable
  have h_bound : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ ball s δ, ‖F' 0 w u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu w hw
    have hu_pos : 0 < u := hu
    have hgnn : 0 ≤ g u := hg_nn u hu
    have hw_re : σ' < w.re := by
      have hdist : |w.re - s.re| ≤ ‖w - s‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - s)
      have hlt : ‖w - s‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have := abs_lt.mp (lt_of_le_of_lt hdist hlt)
      linarith
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hu_pos.le, Real.norm_of_nonneg hgnn, Complex.norm_exp]
    have hre : (-w * (u : ℂ)).re = -w.re * u := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (mul_nonneg hu_pos.le hgnn)
  have h_diff : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ ball s δ,
      HasDerivAt (fun z : ℂ => F z u) (F' 0 w u) w := by
    filter_upwards with u w _
    dsimp only [F, F']
    have h1 : HasDerivAt (fun z : ℂ => -z * (u : ℂ)) (-(u : ℂ)) w := by
      simpa using (hasDerivAt_id w).neg.mul_const (u : ℂ)
    have h2 : HasDerivAt (fun z : ℂ => Complex.exp (-z * (u : ℂ)))
        (Complex.exp (-w * (u : ℂ)) * (-(u : ℂ))) w := h1.cexp
    simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (g u : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s hδ)
    hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2.differentiableAt

/-- Elementares Exponential-Laplace-Integral für `Re(s) > a`:
    `∫_0^∞ C e^{au} e^{-su} du = C / (s - a)`. -/
theorem laplace_exp_eq_div (C a : ℝ) {s : ℂ} (hs : a < s.re) :
    ∫ u in Ioi (0 : ℝ), ((C * Real.exp (a * u) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) =
      (C : ℂ) / (s - (a : ℂ)) := by
  have hrew : (fun u : ℝ => ((C * Real.exp (a * u) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ))) =
      fun u : ℝ => (C : ℂ) * Complex.exp (-(s - (a : ℂ)) * (u : ℂ)) := by
    funext u
    rw [Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hrew, integral_const_mul]
  have hval := integral_exp_mul_complex_Ioi (a := -(s - (a : ℂ))) (by simp; linarith) (0 : ℝ)
  rw [hval]
  simp only [div_eq_mul_inv, Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_mul, mul_neg]
  rw [inv_neg]; ring

/-- Messbarkeit von `u ↦ elemT (exp u)` auf `Ioi 0`. -/
theorem elemT_exp_aestronglyMeasurable :
    AEStronglyMeasurable (fun u : ℝ => elemT (Real.exp u)) (volume.restrict (Ioi (0 : ℝ))) := by
  have hm : Measurable (fun u : ℝ => elemT (Real.exp u)) := by
    unfold elemT
    refine Measurable.tsum fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      exact measurable_const.mul
        (elemW_measurable.comp (measurable_const.div Real.continuous_exp.measurable))
  exact hm.aestronglyMeasurable

/-- Absolute Integrabilität von `u ↦ elemT(e^u) * exp(-s u)` auf `Ioi 0` für `0 < Re(s)`. -/
theorem elemT_laplace_integrableOn {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => (elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))) (Ioi (0 : ℝ)) := by
  have hne_top : (∑' n : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖elemIntegrand s n u‖ₑ) ≠ ⊤ := by
    have hdom_sum : Summable (fun n : ℕ => elemLogLen * eC ^ s.re * (n : ℝ) ^ (-(1 + s.re))) := by
      have h1' : 1 < 1 + s.re := by linarith
      have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + s.re))) :=
        (Real.summable_nat_rpow_inv.mpr h1').congr fun n => (Real.rpow_neg (Nat.cast_nonneg n) _).symm
      exact hnat.mul_left (elemLogLen * eC ^ s.re)
    have hle : (∑' n : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖elemIntegrand s n u‖ₑ) ≤
        ∑' n : ℕ, ENNReal.ofReal (elemLogLen * eC ^ s.re * (n : ℝ) ^ (-(1 + s.re))) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      refine (elemIntegrand_lintegral_enorm_le hs n).trans ?_
      by_cases h : n < 2 <;> simp [h]
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by
      have := elemLogLen_pos; have := eC_pos; positivity) hdom_sum]
    exact ENNReal.ofReal_ne_top
  have hm : AEStronglyMeasurable (fun u : ℝ => (elemT (Real.exp u) : ℂ) *
      Complex.exp (-s * (u : ℂ))) (volume.restrict (Ioi (0 : ℝ))) :=
    (Complex.continuous_ofReal.comp_aestronglyMeasurable elemT_exp_aestronglyMeasurable).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  have hfin : (∫⁻ u in Ioi (0 : ℝ), ‖(elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))‖ₑ) < ⊤ := by
    calc ∫⁻ u in Ioi (0 : ℝ), ‖(elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))‖ₑ
        ≤ ∫⁻ u in Ioi (0 : ℝ), ∑' n : ℕ, ‖elemIntegrand s n u‖ₑ :=
          setLIntegral_mono' measurableSet_Ioi fun u hu => by
            rw [elemT_mul_exp_eq_tsum s hu]
            exact enorm_tsum_le_tsum_enorm (f := fun n => elemIntegrand s n u)
      _ = ∑' n : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖elemIntegrand s n u‖ₑ :=
          lintegral_tsum (fun n => (elemIntegrand_aestronglyMeasurable s n).enorm)
      _ < ⊤ := lt_top_iff_ne_top.mpr hne_top
  exact ⟨hm, hfin⟩

/-- Auf der rechten Halbebene `0 < Re(s)` gilt unter dem einseitigen Producer
    exakt `laplaceC g s = elemQ C a s`. -/
theorem laplaceC_eq_elemQ_of_re_pos (C a : ℝ) (ha : a < 0)
    {s : ℂ} (hs : 0 < s.re) :
    laplaceC (fun u => elemT (Real.exp u) + C * Real.exp (a * u)) s = elemQ C a s := by
  have h1 : IntegrableOn (fun u : ℝ => (elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ))) (Ioi 0) :=
    elemT_laplace_integrableOn hs
  have h2 : IntegrableOn (fun u : ℝ => ((C * Real.exp (a * u) : ℝ) : ℂ) *
      Complex.exp (-s * (u : ℂ))) (Ioi 0) := by
    have hrew : (fun u : ℝ => ((C * Real.exp (a * u) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ))) =
        fun u : ℝ => (C : ℂ) * Complex.exp (-(s - (a : ℂ)) * (u : ℂ)) := by
      funext u; rw [Complex.ofReal_mul, mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hrew]
    exact (integrableOn_exp_mul_complex_Ioi (a := -(s - (a : ℂ))) (by simp; linarith) 0).const_mul _
  unfold laplaceC
  have hsplit : (fun u : ℝ => ((elemT (Real.exp u) + C * Real.exp (a * u) : ℝ) : ℂ) *
      Complex.exp (-s * (u : ℂ))) =
      fun u : ℝ => (elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) +
               ((C * Real.exp (a * u) : ℝ) : ℂ) * Complex.exp (-s * (u : ℂ)) := by
    funext u; push_cast; ring
  rw [hsplit, integral_add h1 h2, elemT_laplace_eq_LSeries_mul_mellin hs,
      laplace_exp_eq_div C a (lt_trans ha hs)]
  have h1s : 1 < (1 + s).re := by simp; linarith
  have hL := LSeries_moebius_eq_inv_riemannZeta h1s
  rw [hL]
  unfold elemQ
  have hs_ne : s ≠ 0 := by rintro rfl; simp at hs
  rw [zetaJ_of_ne_zero hs_ne]
  have hz_ne : riemannZeta (1 + s) ≠ 0 := riemannZeta_ne_zero_of_one_le_re h1s.le
  field_simp [hs_ne, hz_ne]

/-- **Kern-Abschluss von `A11-DIRECT`:**
    Aus der einseitigen arithmetischen Producer-Schranke `T_*(X) ≥ -C * X^a` (`X ≥ 1`)
    mit `-1/2 < a < 0` folgt die holomorphe Produktidentität auf der gesamten
    Halbebene `a < Re(s)`. -/
theorem product_identity_of_elem_producer {a C : ℝ} (ha_gt : -1 / 2 < a) (ha_lt : a < 0)
    (hprod : ∀ X : ℝ, 1 ≤ X → -C * X ^ a ≤ elemT X) :
    ∃ F : ℂ → ℂ, ∀ s : ℂ, a < s.re →
      zetaJ s * (F s - (C : ℂ) / (s - (a : ℂ))) = (s - zetaJ s) * elemMellinClosed s := by
  let g : ℝ → ℝ := fun u => elemT (Real.exp u) + C * Real.exp (a * u)
  have hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
    elemT_exp_aestronglyMeasurable.add
      (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
  have hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u := by
    intro u hu
    have hX : 1 ≤ Real.exp u := Real.one_le_exp (le_of_lt hu)
    have h := hprod (Real.exp u) hX
    have hpow : (Real.exp u) ^ a = Real.exp (a * u) := by
      rw [← Real.exp_mul, mul_comm]
    rw [hpow] at h
    dsimp only [g]; linarith
  have hQ_eq_on_gt_a : ∀ σ : ℝ, a < σ → σ ≤ 1 →
      ∀ s : ℂ, σ < s.re →
        IntegrableOn (fun u : ℝ => g u * Real.exp (-σ * u)) (Ioi (0 : ℝ)) := by
    intro σ hσ_gt hσ_le _ _
    let U : Set ℂ := {w : ℂ | a < w.re ∧ zetaJ w ≠ 0}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_compl_singleton.preimage zetaJ_differentiable.continuous)
    have hsub : (fun x : ℝ => (x : ℂ)) '' Icc σ 1 ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simp; linarith [hx.1],
        zetaJ_ne_zero_of_real_gt_neg_one_uncond (by linarith [ha_gt, hx.1])⟩
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := compact_interval_uniform_ball hU_open hsub
    set r : ℝ := min r₀ 1
    have hr_pos : 0 < r := lt_min hr₀_pos zero_lt_one
    have hr_sub : ∀ b ∈ Icc σ 1, ball (b : ℂ) r ⊆ U :=
      fun b hb => (ball_subset_ball (min_le_left _ _)).trans (hr₀_sub b hb)
    have hstep_pos : 0 < r / 4 := by linarith
    -- Induktionsinvariante: Integrabilität bei b - r/4 UND Gleichheit laplaceC g = elemQ C a auf ball b (r/4)
    let P : ℝ → Prop := fun b =>
      IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - r / 4) * u)) (Ioi (0 : ℝ)) ∧
      (∀ w ∈ ball (b : ℂ) (r / 4), laplaceC g w = elemQ C a w)
    have hP0 : P 1 := by
      have hpos_shift : 0 < 1 - r / 4 := by have : r ≤ 1 := min_le_right _ _; linarith
      have hint_t : IntegrableOn (fun u : ℝ => elemT (Real.exp u) * Real.exp (-(1 - r / 4) * u))
          (Ioi (0 : ℝ)) := by
        set s0 : ℂ := ((1 - r / 4 : ℝ) : ℂ)
        have hC_int := elemT_laplace_integrableOn (s := s0) (by simp [s0, hpos_shift])
        refine hC_int.re.congr_fun (fun u _ => ?_) measurableSet_Ioi
        change (((elemT (Real.exp u) : ℂ) * Complex.exp (-s0 * (u : ℂ))).re) = _
        have : Complex.exp (-s0 * (u : ℂ)) = ((Real.exp (-(1 - r / 4) * u) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; simp [s0]
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hint_e : IntegrableOn (fun u : ℝ => (C * Real.exp (a * u)) * Real.exp (-(1 - r / 4) * u))
          (Ioi (0 : ℝ)) := by
        have hrew : (fun u : ℝ => (C * Real.exp (a * u)) * Real.exp (-(1 - r / 4) * u)) =
            fun u => C * Real.exp ((a - (1 - r / 4)) * u) := by
          funext u; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        rw [hrew]
        exact (integrableOn_exp_mul_Ioi (by linarith) 0).const_mul C
      refine ⟨(hint_t.add hint_e).congr_fun (fun u _ => by dsimp [g]; ring) measurableSet_Ioi, ?_⟩
      intro w hw
      have hw_re : 0 < w.re := by
        have hdist : |w.re - 1| ≤ ‖w - 1‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - 1)
        have hlt : ‖w - 1‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have := abs_lt.mp (lt_of_le_of_lt hdist hlt)
        linarith
      exact laplaceC_eq_elemQ_of_re_pos C a ha_lt hw_re
    have hadv : ∀ b ∈ Icc σ 1, P b → P (max σ (b - r / 4)) := by
      intro b hb ⟨hint_b, heq_b⟩
      have hQ_diff : DifferentiableOn ℂ (elemQ C a) (ball (b : ℂ) r) := fun w hw =>
        (elemQ_differentiableAt (hr_sub b hb hw).1 (hr_sub b hb hw).2).differentiableWithinAt
      let R : NNReal := ⟨3 * r / 4, by linarith⟩
      have hR_pos : 0 < R := by exact_mod_cast (by linarith : 0 < 3 * r / 4)
      have hQ_ps : HasFPowerSeriesOnBall (elemQ C a)
          (cauchyPowerSeries (elemQ C a) (b : ℂ) R) (b : ℂ) R := by
        have hdiff_cl : DiffContOnCl ℂ (elemQ C a) (ball (b : ℂ) R) :=
          (hQ_diff.mono (closedBall_subset_ball (by change 3 * r / 4 < r; linarith))).diffContOnCl_ball Subset.rfl
        exact hdiff_cl.hasFPowerSeriesOnBall hR_pos
      have hF_ps : HasFPowerSeriesOnBall (laplaceC g)
          (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) (b : ℂ)
          (ENNReal.ofReal (r / 4)) :=
        laplaceC_hasFPowerSeriesOnBall hg_m hg_nn hstep_pos hint_b
      have hQ_ps_eq : HasFPowerSeriesAt (elemQ C a)
          (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) (b : ℂ) := by
        refine (hF_ps.congr ?_).hasFPowerSeriesAt
        intro w hw
        apply heq_b w
        rw [Metric.mem_eball, edist_dist] at hw
        rw [Metric.mem_ball]
        exact (ENNReal.ofReal_lt_ofReal_iff hstep_pos).mp hw
      have hseries_eq :
          cauchyPowerSeries (elemQ C a) (b : ℂ) R =
          FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b) :=
        hQ_ps.hasFPowerSeriesAt.eq_formalMultilinearSeries hQ_ps_eq
      have hz_mem : (-(r / 2) : ℂ) ∈ Metric.eball (0 : ℂ) R := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        have hR_eq : (R : ℝ≥0∞) = ENNReal.ofReal (3 * r / 4) :=
          (ENNReal.ofReal_eq_coe_nnreal (by linarith : 0 ≤ 3 * r / 4)).symm
        rw [hR_eq]
        refine ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr ?_
        have hnorm_half : ‖(-(r / 2) : ℂ)‖ = r / 2 := by
          rw [norm_neg, show ((r / 2 : ℂ)) = ((r / 2 : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        rw [hnorm_half]
        linarith
      have hhasSum_half := hQ_ps.hasSum hz_mem
      rw [hseries_eq] at hhasSum_half
      have hsum_half : Summable (fun n : ℕ =>
          ((r / 2) ^ n / (n ! : ℝ)) * ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) := by
        have hsum_c : Summable (fun n : ℕ =>
            (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n (fun _ => (-(r / 2) : ℂ))) :=
          hhasSum_half.summable
        have hpos_eq : ∀ n : ℕ,
            (FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n (fun _ => (-(r / 2) : ℂ)) =
            ((((r / 2) ^ n / (n ! : ℝ)) *
              ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by
          intro n
          simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, momentCoeff]
          have hcast : (∫ u in Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) =
              ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) :=
            integral_ofReal
          rw [hcast]
          have hsign : (-1 : ℂ) ^ n * (-(r / 2 : ℂ)) ^ n = ((r / 2 : ℝ) : ℂ) ^ n := by
            rw [← mul_pow]
            congr 1; push_cast; ring
          calc ((-1 : ℂ) ^ n / (n ! : ℂ) *
                ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)) * (-(r / 2 : ℂ)) ^ n
              = (((-1 : ℂ) ^ n * (-(r / 2 : ℂ)) ^ n) / (n ! : ℂ)) *
                  ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by ring
            _ = (((r / 2 : ℝ) : ℂ) ^ n / (n ! : ℂ)) *
                  ((∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by rw [hsign]
            _ = ((((r / 2) ^ n / (n ! : ℝ)) *
                  ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by push_cast; rfl
        have hre := Complex.reCLM.summable hsum_c
        refine hre.congr fun n => ?_
        change ((FormalMultilinearSeries.ofScalars ℂ (momentCoeff g b)) n
          (fun _ => (-(r / 2) : ℂ))).re = _
        rw [hpos_eq n, Complex.ofReal_re]
      have hm_int : ∀ n : ℕ,
          IntegrableOn (fun u : ℝ => u ^ n * g u * Real.exp (-b * u)) (Ioi (0 : ℝ)) :=
        moment_integrableOn_of_laplace_shift hg_m hg_nn hstep_pos hint_b
      have hint_halfC : IntegrableOn (fun u : ℝ => (g u : ℂ) *
          Complex.exp (-((b - r / 2 : ℝ) : ℂ) * (u : ℂ))) (Ioi (0 : ℝ)) :=
        laplace_step_left hg_m hg_nn (by linarith : 0 ≤ r / 2) hm_int hsum_half
      have hint_halfR : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - r / 2) * u)) (Ioi (0 : ℝ)) := by
        refine hint_halfC.re.congr_fun (fun u _ => ?_) measurableSet_Ioi
        change (((g u : ℂ) * Complex.exp (-((b - r / 2 : ℝ) : ℂ) * (u : ℂ))).re) = _
        have : Complex.exp (-((b - r / 2 : ℝ) : ℂ) * (u : ℂ)) =
            ((Real.exp (-(b - r / 2) * u) : ℝ) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
      set b' : ℝ := max σ (b - r / 4)
      have hb'_le : b - r / 2 ≤ b' - r / 4 := by
        have : b - r / 4 ≤ b' := le_max_right _ _; linarith
      have hint_b' : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b' - r / 4) * u)) (Ioi (0 : ℝ)) := by
        refine hint_halfR.mono' ?_ ?_
        · exact hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          have hu_pos : 0 < u := hu
          have hgnn : 0 ≤ g u := hg_nn u hu
          rw [Real.norm_of_nonneg (mul_nonneg hgnn (Real.exp_nonneg _))]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hgnn
      have heq_b' : ∀ w ∈ ball (b' : ℂ) (r / 4), laplaceC g w = elemQ C a w := by
        let V : Set ℂ := ball (b' : ℂ) (r / 4)
        have hV_sub_U : V ⊆ U := by
          intro w hw
          have hb'_mem : b' ∈ Icc σ 1 := ⟨le_max_left _ _, max_le (by linarith [hb.1]) (by linarith [hb.2])⟩
          exact hr_sub b' hb'_mem (ball_subset_ball (by linarith : r / 4 ≤ r) hw)
        have hF_diffV : DifferentiableOn ℂ (laplaceC g) V := fun w hw =>
          (laplaceC_differentiableAt hg_m hg_nn hint_b' (by
            have hdist : |w.re - b'| ≤ ‖w - (b' : ℂ)‖ := by
              simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - (b' : ℂ))
            have hlt : ‖w - (b' : ℂ)‖ < r / 4 := by
              dsimp only [V] at hw
              simpa [Metric.mem_ball, dist_eq_norm] using hw
            linarith [(abs_lt.mp (lt_of_le_of_lt hdist hlt)).1])).differentiableWithinAt
        have hF_ana : AnalyticOnNhd ℂ (laplaceC g) V := hF_diffV.analyticOnNhd isOpen_ball
        have hQ_diffV : DifferentiableOn ℂ (elemQ C a) V := fun w hw =>
          (elemQ_differentiableAt (hV_sub_U hw).1 (hV_sub_U hw).2).differentiableWithinAt
        have hQ_ana : AnalyticOnNhd ℂ (elemQ C a) V := hQ_diffV.analyticOnNhd isOpen_ball
        -- Mittelpunkt der Überlappung zwischen ball b' (r/4) und ball b (r/4)
        set m : ℝ := (b' + b) / 2
        have hm_in_b' : (m : ℂ) ∈ V := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hb'_ge : b - r / 4 ≤ b' := le_max_right _ _
          have hb'_le_b : b' ≤ b := max_le hb.1 (by linarith)
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          dsimp [m]; constructor <;> linarith
        have hm_in_b : (m : ℂ) ∈ ball (b : ℂ) (r / 4) := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hb'_ge : b - r / 4 ≤ b' := le_max_right _ _
          have hb'_le_b : b' ≤ b := max_le hb.1 (by linarith)
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
          dsimp [m]; constructor <;> linarith
        have hfreq : ∃ᶠ w in nhdsWithin (m : ℂ) {(m : ℂ)}ᶜ, laplaceC g w = elemQ C a w := by
          have hev : laplaceC g =ᶠ[nhds (m : ℂ)] elemQ C a := by
            filter_upwards [isOpen_ball.mem_nhds hm_in_b] with w hw
            exact heq_b w hw
          exact (hev.filter_mono nhdsWithin_le_nhds).frequently
        have hV_conn : IsPreconnected V := (convex_ball (b' : ℂ) (r / 4)).isPreconnected
        exact fun w hw => hF_ana.eqOn_of_preconnected_of_frequently_eq hQ_ana hV_conn hm_in_b' hfreq hw
      exact ⟨hint_b', heq_b'⟩
    have hPσ : P σ := laplace_finite_continuation hstep_pos hσ_le hP0 hadv
    refine hPσ.1.mono' ?_ ?_
    · exact hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu
      have hgnn : 0 ≤ g u := hg_nn u hu
      rw [Real.norm_of_nonneg (mul_nonneg hgnn (Real.exp_nonneg _))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hgnn
  have hint_all : ∀ σ : ℝ, a < σ →
      IntegrableOn (fun u : ℝ => g u * Real.exp (-σ * u)) (Ioi (0 : ℝ)) := by
    intro σ hσ
    by_cases hle1 : σ ≤ 1
    · exact hQ_eq_on_gt_a σ hσ hle1 (2 : ℂ) (by simp; linarith)
    · push Not at hle1
      have h1 := hQ_eq_on_gt_a 1 (by linarith) le_rfl (2 : ℂ) (by simp)
      refine h1.mono' ?_ ?_
      · exact hg_m.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hu_pos : 0 < u := hu
        have hgnn : 0 ≤ g u := hg_nn u hu
        rw [Real.norm_of_nonneg (mul_nonneg hgnn (Real.exp_nonneg _))]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hgnn
  refine ⟨laplaceC g, ?_⟩
  intro s hs
  let H : Set ℂ := {w : ℂ | a < w.re}
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conn : IsPreconnected H := by
    refine Convex.isPreconnected ?_
    intro x hx y hy t₁ t₂ ht₁ ht₂ ht12
    have hx' : a < x.re := hx
    have hy' : a < y.re := hy
    change a < (t₁ • x + t₂ • y).re
    rw [show (t₁ • x + t₂ • y).re = t₁ * x.re + t₂ * y.re by simp]
    rcases eq_or_lt_of_le ht₁ with rfl | ht₁_pos
    · have ht2 : t₂ = 1 := by linarith
      subst ht2; linarith
    · nlinarith
  let lhs : ℂ → ℂ := fun w => zetaJ w * (laplaceC g w - (C : ℂ) / (w - (a : ℂ)))
  let rhs : ℂ → ℂ := fun w => (w - zetaJ w) * elemMellinClosed w
  have hF_diff : DifferentiableOn ℂ (laplaceC g) H := fun w hw => by
    have hw' : a < w.re := hw
    set σ := (a + w.re) / 2
    exact (laplaceC_differentiableAt hg_m hg_nn (hint_all σ (by dsimp [σ]; linarith))
      (by dsimp [σ]; linarith)).differentiableWithinAt
  have hlhs_diff : DifferentiableOn ℂ lhs H := fun w hw => by
    have hne : w - (a : ℂ) ≠ 0 := by
      intro h; have : w = (a : ℂ) := sub_eq_zero.mp h; rw [this] at hw; exact lt_irrefl a hw
    exact ((zetaJ_differentiable w).mul
      ((hF_diff.differentiableAt (hH_open.mem_nhds hw)).sub
        ((differentiableAt_const (C : ℂ)).div
          (differentiableAt_id.sub (differentiableAt_const (a : ℂ))) hne))).differentiableWithinAt
  have hrhs_diff : DifferentiableOn ℂ rhs H := fun w _ =>
    ((differentiableAt_id.sub (zetaJ_differentiable w)).mul
      (elemMellinClosed_differentiable w)).differentiableWithinAt
  have h1_mem : (1 : ℂ) ∈ H := by change a < (1 : ℂ).re; simp; linarith
  have hfreq : ∃ᶠ w in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, lhs w = rhs w := by
    have hev : lhs =ᶠ[nhds (1 : ℂ)] rhs := by
      have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
      filter_upwards [hopen.mem_nhds (by norm_num : 0 < (1 : ℂ).re)] with w hw
      dsimp only [lhs, rhs]
      rw [laplaceC_eq_elemQ_of_re_pos C a ha_lt hw]
      unfold elemQ
      have hJ : zetaJ w ≠ 0 := zetaJ_ne_zero_of_re_nonneg hw.le
      field_simp [hJ]
      ring
    exact (hev.filter_mono nhdsWithin_le_nhds).frequently
  exact (hlhs_diff.analyticOnNhd hH_open).eqOn_of_preconnected_of_frequently_eq
    (hrhs_diff.analyticOnNhd hH_open) hH_conn h1_mem hfreq hs

/-- **Vollständige Schließung von `A11-DIRECT`:**
    Aus dem expliziten einseitigen arithmetischen Producer für den elementaren
    Zweifenster-Kern `elemT` folgt Mathlibs `RiemannHypothesis` ohne weitere
    analytische Voraussetzungen.

    **Ehrlicher Status:** Der arithmetische Producer selbst ist weiterhin **offen**. -/
theorem riemannHypothesis_of_elem_producer
    (hprod : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → -C * X ^ (-1 / 2 + ε) ≤ elemT X) :
    RiemannHypothesis := by
  refine riemannHypothesis_of_elem_product_identity fun ε hε0 hε1 => ?_
  obtain ⟨C, hC⟩ := hprod ε hε0 hε1
  obtain ⟨F, hF⟩ := product_identity_of_elem_producer
    (a := -1 / 2 + ε) (C := C) (by linarith) (by linarith) hC
  exact ⟨C, F, hF⟩

end

end RH.A11.Closure
