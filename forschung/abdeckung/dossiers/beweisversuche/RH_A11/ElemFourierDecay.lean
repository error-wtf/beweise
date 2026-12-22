import ElemFourierRegularization

/-!
# ElemFourierDecay — Konkrete `C²`-Glättung `140 r³(1-r)³` und `L¹`-Abfall von `k̂_δ`

Dieses Modul schließt den Frequenzabfall- und `L¹`-Nachweis für die regularisierte
Fourier-Transformierte `fourierElem (elemKReg φ δ)` aus `ElemFourierRegularization.lean`
(ohne `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`):

1. `elemKLog_fourier_norm_le`: Gleichmäßige Schranke
   `‖fourierElem elemKLog t‖ ≤ ∫ v, |elemKLog v|` für alle `t : ℝ`.
2. `mollifier_fourier_ibp1` & **`mollifier_fourier_ibp2`**: Zweifache partielle Integration
   für jedes `C²`-Profil `φ` mit `φ(0) = φ(1) = φ'(0) = φ'(1) = 0`:
   `‖∫₀¹ φ(r) e^{i ξ r} dr‖ ≤ (∫₀¹ |φ''(r)| dr) / ξ²` (`ξ ≠ 0`).
3. **`elemKReg_fourier_integrable`**: Für jedes `δ > 0` und jedes solche `φ` liegt
   `t ↦ fourierElem (elemKReg φ δ) t` **unbedingt in `L¹(ℝ)`**!
4. Konkretes Polynom-Profil `betaBump r := 140 * r³ * (1 - r)³`:
   - `betaBump_nonneg`: `0 ≤ betaBump r` auf `[0, 1]`.
   - **`betaBump_integral_one`**: `∫ r in Ioo 0 1, betaBump r = 1` (exakt!).
   - `betaBump_boundary_zero`: `betaBump 0 = betaBump 1 = betaBump' 0 = betaBump' 1 = 0`.
   - **`elemKReg_betaBump_fourier_integrable`**: Konkrete, hypothesenfreie `L¹(ℝ)`-Integrabilität
     von `fourierElem (elemKReg betaBump δ)` für jedes `δ > 0`!

**Ehrlicher Forschungsstatus:** Dies schließt die `L¹`-Integrabilität von `k̂_δ` für jedes
`δ > 0`. Die punktweise Fourier-Inversion bei festem `δ > 0`, der Grenzübergang `δ ↓ 0` in
den endlichen Vaughan-Summen, der unbedingte arithmetische Producer und `RiemannHypothesis`
bleiben weiterhin **offen**.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal

namespace RH.A11.FourierDecay

open RH.A11.Elem RH.A11.VaughanElem RH.A11.FourierReg

noncomputable section

/-- Gleichmäßige `L^∞`-Schranke der Fourier-Transformierten `fourierElem elemKLog`. -/
theorem elemKLog_fourier_norm_le (t : ℝ) :
    ‖fourierElem elemKLog t‖ ≤ ∫ v : ℝ, |elemKLog v| := by
  unfold fourierElem
  calc ‖∫ v : ℝ, (elemKLog v : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖
      ≤ ∫ v : ℝ, ‖(elemKLog v : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ v : ℝ, |elemKLog v| := by
        refine integral_congr_ae (Eventually.of_forall fun v => ?_)
        have he : ‖Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]; simp
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he, mul_one]

/-- Stetigkeit der Fourier-Transformierten `fourierElem elemKLog`. -/
theorem elemKLog_fourier_continuous : Continuous (fourierElem elemKLog) := by
  unfold fourierElem
  refine continuous_of_dominated (bound := fun v => |elemKLog v|) ?_ ?_ elemK_log_integrable.norm ?_
  · intro t
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
      elemKLog_measurable.aestronglyMeasurable).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
  · intro t
    filter_upwards with v
    have he : ‖Complex.exp (-Complex.I * (t : ℂ) * (v : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he, mul_one]
  · filter_upwards with v
    exact continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))

/-- Einfache partielle Integration auf `[0, 1]` für `f(0) = f(1) = 0`. -/
theorem mollifier_fourier_ibp1 {f f' : ℝ → ℝ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hf : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt f (f' r) r)
    (hf'_cont : ContinuousOn f' (uIcc (0 : ℝ) 1))
    (h0 : f 0 = 0) (h1 : f 1 = 0) :
    ∫ r in (0 : ℝ)..1, (f r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ)) =
      -(1 / (Complex.I * (ξ : ℂ))) *
        ∫ r in (0 : ℝ)..1, (f' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ)) := by
  have hiξ : Complex.I * (ξ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hξ)
  let G : ℝ → ℂ := fun r =>
    ((f r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))) / (Complex.I * (ξ : ℂ))
  let g : ℝ → ℂ := fun r =>
    ((f' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))) / (Complex.I * (ξ : ℂ)) +
    (f r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt G (g r) r := by
    intro r hr
    have hdf : HasDerivAt (fun x : ℝ => (f x : ℂ)) (f' r : ℂ) r := (hf r hr).ofReal_comp
    have hde : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * (x : ℂ)))
        (Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ)) * (Complex.I * (ξ : ℂ))) r := by
      have hlin : HasDerivAt (fun x : ℝ => Complex.I * (ξ : ℂ) * (x : ℂ)) (Complex.I * (ξ : ℂ)) r := by
        have := (hasDerivAt_id r).ofReal_comp.const_mul (Complex.I * (ξ : ℂ))
        simpa using this
      exact hlin.cexp
    have hprod := (hdf.mul hde).div_const (Complex.I * (ξ : ℂ))
    refine hprod.congr_deriv ?_
    dsimp only [g]
    have hξc : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ
    field_simp [hiξ, hξc]
  have hf_cont : ContinuousOn f (uIcc (0 : ℝ) 1) :=
    fun r hr => (hf r hr).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable
      (fun r : ℝ => ((f' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))) / (Complex.I * (ξ : ℂ)))
      volume 0 1 := by
    have hc : ContinuousOn (fun r : ℝ =>
        ((f' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))) / (Complex.I * (ξ : ℂ)))
        (uIcc (0 : ℝ) 1) :=
      ((Complex.continuous_ofReal.comp_continuousOn hf'_cont).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn).div_const _
    exact hc.intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun r : ℝ => (f r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ)))
      volume 0 1 := by
    have hc : ContinuousOn (fun r : ℝ =>
        (f r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ)))
        (uIcc (0 : ℝ) 1) :=
      (Complex.continuous_ofReal.comp_continuousOn hf_cont).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).continuousOn
    exact hc.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hi1.add hi2)
  have hG0 : G 0 = 0 := by simp [G, h0]
  have hG1 : G 1 = 0 := by simp [G, h1]
  rw [hG0, hG1, sub_self] at hftc
  have hsplit : ∫ r in (0 : ℝ)..1, g r =
      (∫ r in (0 : ℝ)..1, ((f' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))) / (Complex.I * (ξ : ℂ))) +
      (∫ r in (0 : ℝ)..1, (f r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))) :=
    intervalIntegral.integral_add hi1 hi2
  rw [hsplit, intervalIntegral.integral_div] at hftc
  have : ∫ r in (0 : ℝ)..1, (f r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ)) =
      -((∫ r in (0 : ℝ)..1, (f' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))) / (Complex.I * (ξ : ℂ))) := by
    linear_combination hftc
  rw [this]; ring

/-- **Zweifache partielle Integration (`O(1 / ξ²)`-Frequenzabfall):**
    Für jedes `C²`-Profil `φ` mit `φ(0) = φ(1) = φ'(0) = φ'(1) = 0` gilt für alle `ξ ≠ 0`:
    `‖∫₀¹ φ(r) e^{i ξ r} dr‖ ≤ (∫₀¹ |φ''(r)| dr) / ξ²`. -/
theorem mollifier_fourier_ibp2 {φ φ' φ'' : ℝ → ℝ} {ξ : ℝ} (hξ : ξ ≠ 0)
    (hφ : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' r) r)
    (hφ' : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt φ' (φ'' r) r)
    (hφ''_cont : ContinuousOn φ'' (uIcc (0 : ℝ) 1))
    (h0 : φ 0 = 0) (h1 : φ 1 = 0) (h0' : φ' 0 = 0) (h1' : φ' 1 = 0) :
    ‖∫ r in (0 : ℝ)..1, (φ r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))‖ ≤
      (∫ r in (0 : ℝ)..1, |φ'' r|) / ξ ^ 2 := by
  have hφ'_cont : ContinuousOn φ' (uIcc (0 : ℝ) 1) :=
    fun r hr => (hφ' r hr).continuousAt.continuousWithinAt
  rw [mollifier_fourier_ibp1 hξ hφ hφ'_cont h0 h1,
      mollifier_fourier_ibp1 hξ hφ' hφ''_cont h0' h1']
  simp only [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs]
  have hbd : ‖∫ r in (0 : ℝ)..1, (φ'' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))‖ ≤
      ∫ r in (0 : ℝ)..1, |φ'' r| := by
    calc ‖∫ r in (0 : ℝ)..1, (φ'' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))‖
        ≤ ∫ r in (0 : ℝ)..1, ‖(φ'' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm zero_le_one
      _ = ∫ r in (0 : ℝ)..1, |φ'' r| := by
          refine intervalIntegral.integral_congr fun r _ => ?_
          have he : ‖Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))‖ = 1 := by
            rw [Complex.norm_exp]; simp
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he, mul_one]
  calc (1 / |ξ|) * ((1 / |ξ|) *
        ‖∫ r in (0 : ℝ)..1, (φ'' r : ℂ) * Complex.exp (Complex.I * (ξ : ℂ) * (r : ℂ))‖)
      ≤ (1 / |ξ|) * ((1 / |ξ|) * ∫ r in (0 : ℝ)..1, |φ'' r|) := by gcongr
    _ = (∫ r in (0 : ℝ)..1, |φ'' r|) / |ξ| ^ 2 := by ring
    _ = (∫ r in (0 : ℝ)..1, |φ'' r|) / ξ ^ 2 := by rw [sq_abs]

/-- **Unbedingte `L¹(ℝ)`-Integrabilität von `fourierElem (elemKReg φ δ)` für jedes `δ > 0`.** -/
theorem elemKReg_fourier_integrable {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt φ (φ' r) r)
    (hφ' : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt φ' (φ'' r) r)
    (hφ''_cont : ContinuousOn φ'' (uIcc (0 : ℝ) 1))
    (h0 : φ 0 = 0) (h1 : φ 1 = 0) (h0' : φ' 0 = 0) (h1' : φ' 1 = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fourierElem (elemKReg φ δ)) := by
  have hφ_cont : ContinuousOn φ (uIcc (0 : ℝ) 1) :=
    fun r hr => (hφ r hr).continuousAt.continuousWithinAt
  have hφ_int : IntegrableOn φ (Ioo (0 : ℝ) 1) :=
    ((hφ_cont.mono (by rw [uIcc_of_le zero_le_one])).integrableOn_compact isCompact_Icc).mono_set
      Ioo_subset_Icc_self
  have hfac_cont : Continuous (fun t : ℝ =>
      ∫ r in Ioo (0 : ℝ) 1, (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))) := by
    refine continuous_of_dominated (bound := fun r => |φ r|) ?_ ?_ hφ_int.norm ?_
    · intro t
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_int.aestronglyMeasurable).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
    · intro t
      filter_upwards with r
      have he : ‖Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he, mul_one]
    · filter_upwards with r
      exact continuous_const.mul (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).mul continuous_const))
  have hcont : Continuous (fourierElem (elemKReg φ δ)) := by
    have heq : fourierElem (elemKReg φ δ) = fun t =>
        fourierElem elemKLog t *
          ∫ r in Ioo (0 : ℝ) 1, (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ)) :=
      funext fun t => elemKReg_fourier_factor hφ_int t
    rw [heq]
    exact elemKLog_fourier_continuous.mul hfac_cont
  set K0 : ℝ := ∫ v : ℝ, |elemKLog v|
  set A0 : ℝ := ∫ r in Ioo (0 : ℝ) 1, |φ r|
  set A2 : ℝ := ∫ r in (0 : ℝ)..1, |φ'' r|
  have hK0_nn : 0 ≤ K0 := integral_nonneg fun _ => abs_nonneg _
  have hA0_nn : 0 ≤ A0 := integral_nonneg fun _ => abs_nonneg _
  have hA2_nn : 0 ≤ A2 := intervalIntegral.integral_nonneg zero_le_one fun _ _ => abs_nonneg _
  set M : ℝ := K0 * (2 * A0 + 2 * A2 / δ ^ 2)
  have hbound_int : Integrable (fun t : ℝ => M * (1 + t ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.const_mul M
  refine hbound_int.mono' hcont.aestronglyMeasurable ?_
  filter_upwards with t
  rw [elemKReg_fourier_factor hφ_int t, norm_mul]
  have h1_le : ‖fourierElem elemKLog t‖ ≤ K0 := elemKLog_fourier_norm_le t
  have hfac_eq : ∫ r in Ioo (0 : ℝ) 1,
      (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ)) =
      ∫ r in (0 : ℝ)..1, (φ r : ℂ) * Complex.exp (Complex.I * ((t * δ : ℝ) : ℂ) * (r : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae (Eventually.of_forall fun r => ?_)
    push_cast; ring_nf
  have hfac_bd : ‖∫ r in Ioo (0 : ℝ) 1,
      (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))‖ ≤
      (2 * A0 + 2 * A2 / δ ^ 2) * (1 + t ^ 2)⁻¹ := by
    have hpos : 0 < 1 + t ^ 2 := by positivity
    rw [le_mul_inv_iff₀ hpos]
    by_cases ht : |t| ≤ 1
    · have ht2 : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
      have hbd0 : ‖∫ r in Ioo (0 : ℝ) 1,
          (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))‖ ≤ A0 := by
        calc ‖∫ r in Ioo (0 : ℝ) 1,
              (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))‖
            ≤ ∫ r in Ioo (0 : ℝ) 1,
                ‖(φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))‖ :=
              norm_integral_le_integral_norm _
          _ = A0 := by
              refine integral_congr_ae (Eventually.of_forall fun r => ?_)
              dsimp only
              have he : ‖Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))‖ = 1 := by
                rw [Complex.norm_exp]; simp
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, he, mul_one]
      have hA2_div : 0 ≤ 2 * A2 / δ ^ 2 := div_nonneg (by linarith) (sq_nonneg δ)
      calc ‖∫ r in Ioo (0 : ℝ) 1,
            (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))‖ * (1 + t ^ 2)
          ≤ A0 * 2 := mul_le_mul hbd0 (by linarith) (by positivity) hA0_nn
        _ ≤ 2 * A0 + 2 * A2 / δ ^ 2 := by linarith
    · push Not at ht
      have ht_ne : t ≠ 0 := by intro h; rw [h, abs_zero] at ht; linarith
      have htδ_ne : t * δ ≠ 0 := mul_ne_zero ht_ne hδ.ne'
      have hbd2 : ‖∫ r in Ioo (0 : ℝ) 1,
          (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))‖ ≤
          A2 / (t * δ) ^ 2 := by
        rw [hfac_eq]
        exact mollifier_fourier_ibp2 htδ_ne hφ hφ' hφ''_cont h0 h1 h0' h1'
      have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
      calc ‖∫ r in Ioo (0 : ℝ) 1,
            (φ r : ℂ) * Complex.exp (Complex.I * (t : ℂ) * (δ : ℂ) * (r : ℂ))‖ * (1 + t ^ 2)
          ≤ (A2 / (t * δ) ^ 2) * (1 + t ^ 2) := by gcongr
        _ = (A2 / δ ^ 2) / t ^ 2 + A2 / δ ^ 2 := by field_simp [ht_ne, hδ.ne']
        _ ≤ A2 / δ ^ 2 + A2 / δ ^ 2 := by
            have : (A2 / δ ^ 2) / t ^ 2 ≤ A2 / δ ^ 2 :=
              div_le_self (div_nonneg hA2_nn (sq_nonneg δ)) ht2
            linarith
        _ ≤ 2 * A0 + 2 * A2 / δ ^ 2 := by
            have : 2 * A2 / δ ^ 2 = A2 / δ ^ 2 + A2 / δ ^ 2 := by ring
            linarith
  exact (mul_le_mul h1_le hfac_bd (norm_nonneg _) hK0_nn).trans_eq (by dsimp [M]; ring)

/-- Konkretes `C²`-Mollifier-Polynom `140 · r³ · (1 - r)³` auf `[0, 1]`. -/
def betaBump (r : ℝ) : ℝ := 140 * r ^ 3 * (1 - r) ^ 3
def betaBump' (r : ℝ) : ℝ := 420 * r ^ 2 * (1 - r) ^ 2 * (1 - 2 * r)
def betaBump'' (r : ℝ) : ℝ := 840 * r * (1 - r) * (5 * r ^ 2 - 5 * r + 1)

theorem betaBump_nonneg {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : 0 ≤ betaBump r := by
  unfold betaBump
  have h1 : 0 ≤ r := hr.1.le
  have h2 : 0 ≤ 1 - r := by linarith [hr.2]
  positivity

theorem betaBump_hasDerivAt (r : ℝ) : HasDerivAt betaBump (betaBump' r) r := by
  unfold betaBump betaBump'
  have h1 : HasDerivAt (fun x : ℝ => 140 * x ^ 3) (420 * r ^ 2) r := by
    have := (hasDerivAt_pow 3 r).const_mul (140 : ℝ)
    convert this using 1; ring
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 3) (-3 * (1 - r) ^ 2) r := by
    have hl : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
      have := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
      exact (this.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)).congr_deriv (by ring)
    convert hl.pow 3 using 1; ring
  convert h1.mul h2 using 1; ring

theorem betaBumpDeriv_hasDerivAt (r : ℝ) : HasDerivAt betaBump' (betaBump'' r) r := by
  unfold betaBump' betaBump''
  have h1 : HasDerivAt (fun x : ℝ => 420 * x ^ 2) (840 * r) r := by
    have := (hasDerivAt_pow 2 r).const_mul (420 : ℝ)
    convert this using 1; ring
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ 2) (-2 * (1 - r)) r := by
    have hl : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
      have := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
      exact (this.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)).congr_deriv (by ring)
    convert hl.pow 2 using 1; ring
  have h3 : HasDerivAt (fun x : ℝ => 1 - 2 * x) (-2) r := by
    have := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id r).const_mul (2 : ℝ))
    refine (this.congr_of_eventuallyEq (Eventually.of_forall fun _ => by simp)).congr_deriv (by ring)
  have h12 := h1.mul h2
  have h123 := h12.mul h3
  exact h123.congr_deriv (by dsimp only [Pi.mul_apply]; ring)

theorem betaBump_boundary_zero :
    betaBump 0 = 0 ∧ betaBump 1 = 0 ∧ betaBump' 0 = 0 ∧ betaBump' 1 = 0 := by
  unfold betaBump betaBump'; norm_num

/-- Exaktes Einheitsintegral `∫_{r ∈ (0,1)} 140 r³ (1 - r)³ dr = 1`. -/
theorem betaBump_integral_one : ∫ r in Ioo (0 : ℝ) 1, betaBump r = 1 := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  let P : ℝ → ℝ := fun r => 35 * r ^ 4 - 84 * r ^ 5 + 70 * r ^ 6 - 20 * r ^ 7
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) 1, HasDerivAt P (betaBump r) r := by
    intro r _
    unfold betaBump
    dsimp only [P]
    have h4 := (hasDerivAt_pow 4 r).const_mul (35 : ℝ)
    have h5 := (hasDerivAt_pow 5 r).const_mul (84 : ℝ)
    have h6 := (hasDerivAt_pow 6 r).const_mul (70 : ℝ)
    have h7 := (hasDerivAt_pow 7 r).const_mul (20 : ℝ)
    convert ((h4.sub h5).add h6).sub h7 using 1; ring
  have hcont : ContinuousOn betaBump (uIcc (0 : ℝ) 1) := by
    unfold betaBump; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  dsimp only [P]; norm_num

/-- **Hypothesenfreie `L¹(ℝ)`-Integrabilität von `fourierElem (elemKReg betaBump δ)` für jedes `δ > 0`.** -/
theorem elemKReg_betaBump_fourier_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fourierElem (elemKReg betaBump δ)) := by
  have hb := betaBump_boundary_zero
  exact elemKReg_fourier_integrable
    (fun r _ => betaBump_hasDerivAt r)
    (fun r _ => betaBumpDeriv_hasDerivAt r)
    (by unfold betaBump''; fun_prop)
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2 hδ

end

end RH.A11.FourierDecay
