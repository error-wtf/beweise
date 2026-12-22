import ElemVaughanKernel

/-!
# ElemFourierRegularization — Regularitäts-No-Go und einseitige Glättung für `elemK`

Dieses Modul setzt den in der Analyse des elementaren Zweifenster-Kerns
`W_*(y) = 1_{[6/5, 3/2)}(y) - 1_{[3/2, 15/8)}(y)` festgestellten Sprung bei
`C = 15/8` vollständig formal um (ohne `sorry`, ausschließlich Standardaxiome
`[propext, Classical.choice, Quot.sound]`):

1. `elemKLog v := exp(-v/2) * elemK (exp v)`.
2. `elemK_eq_neg_one_of_mem_Ico`: Für alle `y ∈ [3/2, 15/8)` gilt exakt `elemK y = -1`.
3. **`elemKLog_not_continuousAt_log_eC`**: `elemKLog` ist bei `log(15/8)` unstetig
   (Sprung von `-√(8/15) ≠ 0` auf `0`).
4. **`elemKLog_not_eq_inv_fourier_L1`** (**Regularitäts-No-Go**): Für keine
   `L¹(ℝ)`-Funktion `g : ℝ → ℂ` kann `elemKLog v = ∫ t, g(t) * exp(i t v) dt`
   punktweise für alle `v ∈ ℝ` gelten (da das Integral stetig in `v` ist).
5. `elemW_rightContinuous`, `elemK_rightContinuous_of_pos`, **`elemKLog_rightContinuous`**:
   Wegen der halboffenen Intervalle `[A, B)` und `[B, C)` ist `elemKLog` überall auf `ℝ`
   **rechtsstetig**.
6. Einseitige Regularisierung `elemKReg φ δ v := ∫ r in Ioo 0 1, φ(r) * elemKLog(v + δ * r)`
   für nichtnegatives integrierbares `φ` mit `∫ r in Ioo 0 1, φ(r) = 1`:
   - **`elemKReg_tendsto`**: Punktweise Konvergenz `elemKReg φ δ v → elemKLog v` für `δ ↓ 0`
     für jedes `v ∈ ℝ`.
   - **`elemKReg_integrable`**: `elemKReg φ δ ∈ L¹(ℝ)` für jedes `δ > 0` (über Tonelli und
     Translationsinvarianz).
   - **`elemKReg_fourier_factor`**: Exakte Fourier-Faltungsidentität
     `∫ v, k_δ(v) e^{-it v} dv = (∫ u, k(u) e^{-it u} du) · (∫₀¹ φ(r) e^{+it δ r} dr)`
     (= `k̂(t) · φ̂(-δ t)` in der Konvention `f̂(t) = ∫ f(v) e^{-it v} dv`).

**Ehrlicher Forschungsstatus:** Die Regularisierung repariert die Fourier-Darstellung
des elementaren Kerns ohne Verzicht auf `ElemVaughanKernel.lean`. Der unbedingte
arithmetische Producer `T_*(X) ≥ -C_ε X^{-1/2+ε}` und damit `RiemannHypothesis`
bleiben weiterhin **offen**.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex
open scoped BigOperators Topology ENNReal

namespace RH.A11.FourierReg

open RH.A11.Elem RH.A11.VaughanElem

noncomputable section

/-- Logarithmisch verschobener elementarer Vaughan-Kern `k_*(v) = exp(-v/2) * K_*(exp v)`. -/
def elemKLog (v : ℝ) : ℝ :=
  Real.exp (-v / 2) * elemK (Real.exp v)

/-- Fourier-Transformierte in der Konvention `f̂(t) = ∫ v, f(v) * exp(-i t v) dv`. -/
def fourierElem (f : ℝ → ℝ) (t : ℝ) : ℂ :=
  ∫ v : ℝ, (f v : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))

/-- Einseitige Glättung `k_δ(v) = ∫_{r ∈ (0,1)} φ(r) * k_*(v + δ * r) dr`. -/
def elemKReg (φ : ℝ → ℝ) (δ v : ℝ) : ℝ :=
  ∫ r in Ioo (0 : ℝ) 1, φ r * elemKLog (v + δ * r)

/-- Exakter Wert `elemK y = -1` auf dem äußeren Fenster `[B, C) = [3/2, 15/8)`. -/
theorem elemK_eq_neg_one_of_mem_Ico {y : ℝ} (hy : y ∈ Ico eB eC) : elemK y = -1 := by
  unfold elemK
  have hterm : ∀ m : ℕ, (if m = 0 then (0 : ℝ) else elemW ((m : ℝ) * y) / (m : ℝ)) =
      if m = 1 then (-1 : ℝ) else 0 := by
    intro m
    by_cases h0 : m = 0
    · simp [h0]
    · by_cases h1 : m = 1
      · subst h1
        have hnot1 : y ∉ Ico eA eB := fun h => not_lt_of_ge hy.1 h.2
        simp [elemW, Set.indicator_of_notMem hnot1, Set.indicator_of_mem hy]
      · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 ≤ m)
        have hge : eC ≤ (m : ℝ) * y := by
          have : eC ≤ 2 * eB := by unfold eB eC; norm_num
          nlinarith [hy.1, eB_pos]
        have hnot : (m : ℝ) * y ∉ Ico eA eC := fun h => not_lt_of_ge hge h.2
        simp [h0, h1, elemW_eq_zero_of_not_mem hnot]
  simp_rw [hterm]
  exact (tsum_eq_single 1 (fun m hm => by simp [hm])).trans (by simp)

/-- **Unstetigkeit an der Sprungstelle `log(15/8)`:**
    Linksseitig nähert sich `elemKLog` dem Wert `-exp(-log(eC)/2) ≠ 0`,
    während `elemKLog (log eC) = 0`. -/
theorem elemKLog_not_continuousAt_log_eC : ¬ ContinuousAt elemKLog (Real.log eC) := by
  intro hcont
  set v0 := Real.log eC
  have hv0_val : elemKLog v0 = 0 := by
    unfold elemKLog
    rw [Real.exp_log eC_pos, elemK_eq_zero_of_ge le_rfl, mul_zero]
  have hpos_val : 0 < Real.exp (-v0 / 2) := Real.exp_pos _
  have hlt : Real.log eB < v0 := Real.log_lt_log eB_pos elem_order.2.2.1
  have hmem : ∀ᶠ v in nhdsWithin v0 (Iio v0), elemKLog v ≤ -Real.exp (-v0 / 2) := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with v hv
    have hexp_mem : Real.exp v ∈ Ico eB eC := by
      refine ⟨?_, ?_⟩
      · have := Real.exp_le_exp.mpr hv.1.le
        rwa [Real.exp_log eB_pos] at this
      · have := Real.exp_lt_exp.mpr hv.2
        rwa [Real.exp_log eC_pos] at this
    unfold elemKLog
    rw [elemK_eq_neg_one_of_mem_Ico hexp_mem, mul_neg, mul_one]
    have hle : Real.exp (-v0 / 2) ≤ Real.exp (-v / 2) := Real.exp_le_exp.mpr (by linarith [hv.2])
    linarith
  have htend : Tendsto elemKLog (nhdsWithin v0 (Iio v0)) (nhds 0) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio v0))
    rwa [hv0_val] at this
  have hle0 : (0 : ℝ) ≤ -Real.exp (-v0 / 2) := le_of_tendsto htend hmem
  linarith

/-- **Regularitäts-No-Go gegen naive punktweise Fourier-Inversion:**
    Keine absolut integrierbare Funktion `g : ℝ → ℂ` kann `elemKLog` überall
    punktweise als Fourier-Rücktransformierte `∫ t, g(t) * exp(i t v) dt` darstellen. -/
theorem elemKLog_not_eq_inv_fourier_L1 {g : ℝ → ℂ} (hg : Integrable g) :
    ¬ (∀ v : ℝ, (elemKLog v : ℂ) =
      ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
  intro heq
  apply elemKLog_not_continuousAt_log_eC
  have hcont_rhs : Continuous (fun v : ℝ =>
      ∫ t : ℝ, g t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ))) := by
    refine continuous_of_dominated
      (bound := fun t => ‖g t‖) ?_ ?_ hg.norm ?_
    · intro v
      exact hg.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
    · intro v
      filter_upwards with t
      rw [norm_mul, Complex.norm_exp]
      have hre : (Complex.I * (t : ℂ) * (v : ℂ)).re = 0 := by simp
      rw [hre, Real.exp_zero, mul_one]
    · filter_upwards with t
      exact continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))
  have hcont_c : Continuous (fun v : ℝ => (elemKLog v : ℂ)) := by
    simpa [heq] using hcont_rhs
  have hcont_r : Continuous elemKLog :=
    Complex.continuous_re.comp hcont_c
  exact hcont_r.continuousAt

/-- Jede Indikatorfunktion eines halboffenen Intervalls `[a, b)` ist überall rechtsstetig. -/
theorem indicator_Ico_rightContinuous (a b y : ℝ) :
    ContinuousWithinAt ((Ico a b).indicator (fun _ => (1 : ℝ))) (Ici y) y := by
  by_cases h1 : y < a
  · have hev : (Ico a b).indicator (fun _ => (1 : ℝ)) =ᶠ[nhdsWithin y (Ici y)] fun _ => 0 := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with w hw
      exact Set.indicator_of_notMem (fun h => not_lt_of_ge h.1 hw) _
    exact continuousWithinAt_const.congr_of_eventuallyEq hev
      (Set.indicator_of_notMem (fun h => not_lt_of_ge h.1 h1) _)
  · push Not at h1
    by_cases h2 : y < b
    · have hev : (Ico a b).indicator (fun _ => (1 : ℝ)) =ᶠ[nhdsWithin y (Ici y)] fun _ => 1 := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h2)] with w hw1 hw2
        exact Set.indicator_of_mem (show w ∈ Ico a b from ⟨le_trans h1 hw1, hw2⟩) _
      exact continuousWithinAt_const.congr_of_eventuallyEq hev
        (Set.indicator_of_mem (show y ∈ Ico a b from ⟨h1, h2⟩) _)
    · push Not at h2
      have hev : (Ico a b).indicator (fun _ => (1 : ℝ)) =ᶠ[nhdsWithin y (Ici y)] fun _ => 0 := by
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact Set.indicator_of_notMem (fun h => not_lt_of_ge (le_trans h2 hw) h.2) _
      exact continuousWithinAt_const.congr_of_eventuallyEq hev
        (Set.indicator_of_notMem (fun h => not_lt_of_ge h2 h.2) _)

/-- Der elementare Zweifenster-Kern `elemW` ist überall auf `ℝ` rechtsstetig. -/
theorem elemW_rightContinuous (y : ℝ) : ContinuousWithinAt elemW (Ici y) y := by
  unfold elemW
  exact (indicator_Ico_rightContinuous eA eB y).sub (indicator_Ico_rightContinuous eB eC y)

/-- `elemK` ist an jedem Punkt `y > 0` rechtsstetig (lokal endliche Summe!). -/
theorem elemK_rightContinuous_of_pos {y : ℝ} (hy : 0 < y) :
    ContinuousWithinAt elemK (Ici y) y := by
  set N := Nat.ceil (eC / y)
  let term : ℕ → ℝ → ℝ := fun m w =>
    if m = 0 then (0 : ℝ) else elemW ((m : ℝ) * w) / (m : ℝ)
  have hev : elemK =ᶠ[nhdsWithin y (Ici y)] fun w => ∑ m ∈ Finset.range N, term m w := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    unfold elemK
    exact (hasSum_sum_of_ne_finset_zero (f := fun m : ℕ => term m w)
      (s := Finset.range N) fun m hm => by
        by_cases h0 : m = 0
        · simp [term, h0]
        · have hge : N ≤ m := by simp only [Finset.mem_range, not_lt] at hm; exact hm
          have hmy : eC ≤ (m : ℝ) * y :=
            (div_le_iff₀ hy).mp ((Nat.le_ceil (eC / y)).trans (by exact_mod_cast hge))
          have hmw : eC ≤ (m : ℝ) * w := hmy.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg m))
          have hnot : (m : ℝ) * w ∉ Ico eA eC := fun h => not_lt_of_ge hmw h.2
          simp [term, h0, elemW_eq_zero_of_not_mem hnot]).tsum_eq
  have hterm_rc : ∀ m : ℕ, ContinuousWithinAt (term m) (Ici y) y := by
    intro m
    by_cases h0 : m = 0
    · simpa [term, h0] using (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) (Ici y) y)
    · have hmaps : MapsTo (fun w : ℝ => (m : ℝ) * w) (Ici y) (Ici ((m : ℝ) * y)) := by
        intro w hw
        exact mul_le_mul_of_nonneg_left (mem_Ici.mp hw) (Nat.cast_nonneg m)
      have hlin : ContinuousWithinAt (fun w : ℝ => (m : ℝ) * w) (Ici y) y :=
        (continuous_const.mul continuous_id).continuousWithinAt
      simpa [term, h0] using ((elemW_rightContinuous ((m : ℝ) * y)).comp hlin hmaps).div_const (m : ℝ)
  have hfin_rc : ContinuousWithinAt (fun w => ∑ m ∈ Finset.range N, term m w) (Ici y) y := by
    have hsum : ∀ s : Finset ℕ, ContinuousWithinAt (fun w => ∑ m ∈ s, term m w) (Ici y) y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) (Ici y) y)
      | @insert a s ha ih =>
        have hrew : (fun w => ∑ m ∈ insert a s, term m w) =
            fun w => term a w + ∑ m ∈ s, term m w := by
          funext w; exact Finset.sum_insert ha
        rw [hrew]
        exact (hterm_rc a).add ih
    exact hsum (Finset.range N)
  exact hfin_rc.congr_of_eventuallyEq hev (hev.self_of_nhdsWithin (mem_Ici.mpr le_rfl))

/-- **`elemKLog` ist überall auf `ℝ` rechtsstetig.** -/
theorem elemKLog_rightContinuous (v : ℝ) : ContinuousWithinAt elemKLog (Ici v) v := by
  unfold elemKLog
  have hexp_rc : ContinuousWithinAt (fun w : ℝ => Real.exp w) (Ici v) v :=
    Real.continuous_exp.continuousWithinAt
  have hmaps : MapsTo (fun w : ℝ => Real.exp w) (Ici v) (Ici (Real.exp v)) :=
    fun w hw => Real.exp_le_exp.mpr hw
  have hK : ContinuousWithinAt (fun w : ℝ => elemK (Real.exp w)) (Ici v) v :=
    (elemK_rightContinuous_of_pos (Real.exp_pos v)).comp hexp_rc hmaps
  exact ((Real.continuous_exp.comp (continuous_neg.div_const 2)).continuousWithinAt).mul hK

/-- Messbarkeit von `elemKLog`. -/
theorem elemKLog_measurable : Measurable elemKLog :=
  (Real.continuous_exp.comp (continuous_neg.div_const 2)).measurable.mul
    (elemK_measurable.comp Real.continuous_exp.measurable)

/-- Punktweise globale Schranke `|elemKLog v| ≤ 4 * exp(v / 2)`. -/
theorem abs_elemKLog_le (v : ℝ) : |elemKLog v| ≤ 4 * Real.exp (v / 2) := by
  unfold elemKLog
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-v / 2) * |elemK (Real.exp v)|
      ≤ Real.exp (-v / 2) * (4 * Real.exp v) :=
        mul_le_mul_of_nonneg_left (abs_elemK_le_linear (Real.exp_pos v)) (Real.exp_nonneg _)
    _ = 4 * (Real.exp (-v / 2) * Real.exp v) := by ring
    _ = 4 * Real.exp (v / 2) := by rw [← Real.exp_add]; congr 2; ring

/-- **Punktweise Konvergenz der einseitigen Glättung für jedes `v ∈ ℝ`:**
    `k_δ(v) → k_*(v)` für `δ ↓ 0` bei jedem nichtnegativen integrierbaren `φ` mit
    `∫ r in Ioo 0 1, φ r = 1` (insbesondere für jede glatte Testfunktion in `C^∞_c((0, 1))`). -/
theorem elemKReg_tendsto {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    (hφ_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ φ r)
    (hφ_one : ∫ r in Ioo (0 : ℝ) 1, φ r = 1)
    (v : ℝ) :
    Tendsto (fun δ : ℝ => elemKReg φ δ v) (nhdsWithin 0 (Ioi 0)) (nhds (elemKLog v)) := by
  have hlim_eq : elemKLog v = ∫ r in Ioo (0 : ℝ) 1, φ r * elemKLog v := by
    rw [integral_mul_const, hφ_one, one_mul]
  rw [hlim_eq]
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun r => φ r * (4 * Real.exp ((v + 1) / 2))) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun δ =>
      hφ_int.aestronglyMeasurable.mul
        (elemKLog_measurable.comp (measurable_const.add (measurable_const.mul measurable_id))).aestronglyMeasurable
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ_nn r hr)]
    refine mul_le_mul_of_nonneg_left ?_ (hφ_nn r hr)
    calc |elemKLog (v + δ * r)|
        ≤ 4 * Real.exp ((v + δ * r) / 2) := abs_elemKLog_le _
      _ ≤ 4 * Real.exp ((v + 1) / 2) := by
          gcongr; nlinarith [hδ.1, hδ.2, hr.1, hr.2]
  · exact hφ_int.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hshift : Tendsto (fun δ : ℝ => v + δ * r) (nhdsWithin 0 (Ioi 0)) (nhdsWithin v (Ici v)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · simpa using ((tendsto_const_nhds (x := v)).add
          (((tendsto_id (x := nhds (0 : ℝ))).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).mul_const r))
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ_pos : 0 < δ := hδ
        have hr_pos : 0 < r := hr.1
        change v ≤ v + δ * r
        nlinarith
    exact ((elemKLog_rightContinuous v).tendsto.comp hshift).const_mul (φ r)

/-- **`L¹(ℝ)`-Integrabilität der einseitigen Glättung für jedes `δ > 0`.** -/
theorem elemKReg_integrable {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    {δ : ℝ} :
    Integrable (elemKReg φ δ) := by
  have hk_int : Integrable elemKLog := elemK_log_integrable
  let F : ℝ × ℝ → ℝ := fun p => φ p.2 * elemKLog (p.1 + δ * p.2)
  have hprod_int : Integrable F (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hm : AEStronglyMeasurable F (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      (hφ_int.aestronglyMeasurable.comp_snd).mul
        (elemKLog_measurable.comp (measurable_fst.add (measurable_const.mul measurable_snd))).aestronglyMeasurable
    have hfin : (∫⁻ p, ‖F p‖ₑ ∂(volume.prod (volume.restrict (Ioo (0 : ℝ) 1)))) < ⊤ := by
      rw [MeasureTheory.lintegral_prod_symm _ hm.enorm]
      have hinner : ∀ r : ℝ,
          ∫⁻ v : ℝ, ‖F (v, r)‖ₑ = ‖φ r‖ₑ * ∫⁻ u : ℝ, ‖elemKLog u‖ₑ := by
        intro r
        dsimp only [F]
        simp_rw [enorm_mul]
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        congr 1
        exact MeasureTheory.lintegral_add_right_eq_self (fun u => ‖elemKLog u‖ₑ) (δ * r)
      simp_rw [hinner]
      rw [lintegral_mul_const'' _ hφ_int.aestronglyMeasurable.enorm]
      exact ENNReal.mul_lt_top hφ_int.hasFiniteIntegral hk_int.hasFiniteIntegral
    exact ⟨hm, hfin⟩
  exact hprod_int.integral_prod_left

/-- **Exakte Fourier-Faltungsidentität für jedes `δ > 0` und `t ∈ ℝ`:**
    `fourierElem (elemKReg φ δ) t = fourierElem elemKLog t * ∫_{r ∈ (0,1)} φ(r) e^{+i t δ r} dr`. -/
theorem elemKReg_fourier_factor {φ : ℝ → ℝ}
    (hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1))
    {δ : ℝ} (t : ℝ) :
    fourierElem (elemKReg φ δ) t =
      fourierElem elemKLog t *
        ∫ r in Ioo (0 : ℝ) 1, (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ)) := by
  have hk_int : Integrable elemKLog := elemK_log_integrable
  let G : ℝ × ℝ → ℂ := fun p =>
    (φ p.2 : ℂ) * (elemKLog (p.1 + δ * p.2) : ℂ) *
      Complex.exp (-Complex.I * (t : ℂ) * (p.1 : ℂ))
  have hG_int : Integrable G (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hm : AEStronglyMeasurable G (volume.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable).comp_snd.mul
        (Complex.continuous_ofReal.measurable.comp
          (elemKLog_measurable.comp (measurable_fst.add (measurable_const.mul measurable_snd)))).aestronglyMeasurable).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).aestronglyMeasurable
    have hfin : (∫⁻ p, ‖G p‖ₑ ∂(volume.prod (volume.restrict (Ioo (0 : ℝ) 1)))) < ⊤ := by
      rw [MeasureTheory.lintegral_prod_symm _ hm.enorm]
      have hinner : ∀ r : ℝ, ∫⁻ v : ℝ, ‖G (v, r)‖ₑ = ‖φ r‖ₑ * ∫⁻ u : ℝ, ‖elemKLog u‖ₑ := by
        intro r
        have hnorm_G : ∀ v : ℝ, ‖G (v, r)‖ₑ = ‖φ r‖ₑ * ‖elemKLog (v + δ * r)‖ₑ := by
          intro v
          dsimp only [G]
          have he : ‖Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ₑ = 1 := by
            rw [← ofReal_norm, Complex.norm_exp]; simp
          rw [enorm_mul, enorm_mul, he, mul_one, ← ofReal_norm, ← ofReal_norm,
              Complex.norm_real, Complex.norm_real, ofReal_norm, ofReal_norm]
        simp_rw [hnorm_G]
        rw [lintegral_const_mul' _ _ enorm_ne_top]
        congr 1
        exact MeasureTheory.lintegral_add_right_eq_self (fun u => ‖elemKLog u‖ₑ) (δ * r)
      simp_rw [hinner]
      rw [lintegral_mul_const'' _ hφ_int.aestronglyMeasurable.enorm]
      exact ENNReal.mul_lt_top hφ_int.hasFiniteIntegral hk_int.hasFiniteIntegral
    exact ⟨hm, hfin⟩
  unfold fourierElem elemKReg
  have hlhs : (∫ v : ℝ, ((∫ r in Ioo (0 : ℝ) 1, φ r * elemKLog (v + δ * r) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))) =
      ∫ v : ℝ, ∫ r in Ioo (0 : ℝ) 1, G (v, r) := by
    refine integral_congr_ae (Eventually.of_forall fun v => ?_)
    dsimp only
    have hcast : ((∫ r in Ioo (0 : ℝ) 1, φ r * elemKLog (v + δ * r) : ℝ) : ℂ) =
        ∫ r in Ioo (0 : ℝ) 1, ((φ r * elemKLog (v + δ * r) : ℝ) : ℂ) :=
      (integral_ofReal).symm
    rw [hcast, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    dsimp only [G]; push_cast; ring
  rw [hlhs, MeasureTheory.integral_integral_swap hG_int]
  have hinner_eq : ∀ r : ℝ, (∫ v : ℝ, G (v, r)) =
      (∫ u : ℝ, (elemKLog u : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) *
        ((φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))) := by
    intro r
    have hrew : (fun v : ℝ => G (v, r)) = fun v : ℝ =>
        ((φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))) *
        ((elemKLog (v + δ * r) : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * ((v + δ * r : ℝ) : ℂ))) := by
      funext v
      dsimp only [G]
      have harg : -Complex.I * (t : ℂ) * (v : ℂ) =
          Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ) +
          (-Complex.I * (t : ℂ) * ((v + δ * r : ℝ) : ℂ)) := by
        push_cast; ring
      rw [harg, Complex.exp_add]; ring
    rw [hrew, integral_const_mul,
        MeasureTheory.integral_add_right_eq_self
          (fun u : ℝ => (elemKLog u : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (u : ℂ))) (δ * r),
        mul_comm]
  simp_rw [hinner_eq]
  rw [integral_const_mul]

end

end RH.A11.FourierReg
