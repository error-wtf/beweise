import korrektur.SSZQuarticPlateau
import korrektur.SSZCriticalEndpoint

/-!
# M1RadialHardy — Kernersatz, radiale Hardy-Ungleichung und quantitativer Kapazitätsabstand (T09)

Dieses Modul formalisiert die zentralen 1D-Ungleichungen für T09 (`FinitePlateauTarget`):
1. `coreA`, `coreB` und `core_energy_alpha`: exakte Feldenergie des radialen Potenzkerns
   `w(s) = z * (s / r)^α` für `α > 1/4` sowie die Spezialfälle `α = 1/3` und `α = 1/2`.
2. `young_three_four`: elementare Young-Ungleichung `4 u³ v ≤ 3 u⁴ + v⁴` für `u, v ≥ 0`.
3. `radial_hardy_four_Icc`: endliche radiale Hardy-Ungleichung (Exponent 4) auf `[a, b]`
   ohne unkontrollierte Randterme.
4. `capacity_distance_field_lower`: die neue logarithmische untere Feldschranke
   `a⁴ ≥ (c r₀ / 16) * exp(-4096 D₄ / c)` aus dem Kapazitätsabstand `Δ = E* - W > 0`
   (inkl. Ausschluss von `a = 0` und Fallunterscheidung `r₁ ≥ r₀` vs. `r₁ < r₀`).
5. `plateau_Qbar_bound`: endliche obere Ladungsschranke `Q̄ = max(4B, 2√(AB)/m*)`
   aus der globalen Hardy-Materieabschätzung `(HG)`.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau Filter Set
open scoped Topology

namespace SSZ.M1

noncomputable section

/-! ## 1. Kernersatz-Konstanten und exakte Kernenergie -/

def coreA (p : Parameters) : ℝ := 2 / (9 * p.G)
def coreB (p : Parameters) : ℝ := 8 * p.ell ^ 2 / (27 * p.G)

theorem coreA_pos (p : Parameters) : 0 < coreA p := by
  unfold coreA; have := p.GPos; positivity

theorem coreB_pos (p : Parameters) : 0 < coreB p := by
  unfold coreB; have := p.GPos; have := p.ellPos; positivity

/-- Exakte quadratische Kernenergie `W₂ = (1/(2G)) ∫₀^r 4 α² ds = 2 α² r / G`. -/
theorem core_W2_alpha (G r α : ℝ) (hG : 0 < G) (_hr : 0 < r) (_hα : 0 < α) :
    (1 / (2 * G)) * (∫ _s in (0 : ℝ)..r, 4 * α ^ 2) = 2 * α ^ 2 * r / G := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hG.ne']; ring

/-- Exakte quartische Kernenergie
    `W₄ = (1/(2G)) ∫₀^r 16 ℓ² s² (z α / r^α * s^(α-1))⁴ ds = 8 ℓ² α⁴ / (G (4α - 1)) * z⁴ / r`. -/
theorem core_W4_alpha (G ell r z α : ℝ) (hG : 0 < G) (hr : 0 < r) (hα : 1 / 4 < α) :
    (1 / (2 * G)) * (∫ s in (0 : ℝ)..r, 16 * ell ^ 2 * (α ^ 4 * z ^ 4 / r ^ (4 * α)) *
      s ^ (4 * α - 2)) =
    8 * ell ^ 2 * α ^ 4 / (G * (4 * α - 1)) * (z ^ 4 / r) := by
  have h1 : -1 < 4 * α - 2 := by linarith
  have h2 : 4 * α - 2 + 1 = 4 * α - 1 := by ring
  have hne : 4 * α - 1 ≠ 0 := by linarith
  rw [intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl h1)]
  rw [h2, Real.zero_rpow (by linarith), sub_zero]
  have hrpow : r ^ (4 * α - 1) / r ^ (4 * α) = 1 / r := by
    rw [← Real.rpow_sub hr]
    have : 4 * α - 1 - 4 * α = -1 := by ring
    rw [this, Real.rpow_neg_one, one_div]
  calc (1 / (2 * G)) * (16 * ell ^ 2 * (α ^ 4 * z ^ 4 / r ^ (4 * α)) *
        (r ^ (4 * α - 1) / (4 * α - 1)))
      = 8 * ell ^ 2 * α ^ 4 / (G * (4 * α - 1)) * z ^ 4 * (r ^ (4 * α - 1) / r ^ (4 * α)) := by
        field_simp [hG.ne', hne, (Real.rpow_pos_of_pos hr _).ne']; ring
    _ = 8 * ell ^ 2 * α ^ 4 / (G * (4 * α - 1)) * (z ^ 4 / r) := by
        rw [hrpow]; ring

/-- Spezialfall `α = 1/3`: exakt `coreA p * r + coreB p * z⁴ / r`. -/
theorem core_energy_third (p : Parameters) {r z : ℝ} (hr : 0 < r) :
    2 * ((1 : ℝ) / 3) ^ 2 * r / p.G +
      8 * p.ell ^ 2 * ((1 : ℝ) / 3) ^ 4 / (p.G * (4 * ((1 : ℝ) / 3) - 1)) * (z ^ 4 / r) =
    coreA p * r + coreB p * (z ^ 4 / r) := by
  unfold coreA coreB
  have hG := p.GPos.ne'
  field_simp [hG]; ring

/-- Spezialfall `α = 1/2`: exakt `r / (2G) + ℓ² / (2G) * z⁴ / r`. -/
theorem core_energy_half (p : Parameters) {r z : ℝ} (hr : 0 < r) :
    2 * ((1 : ℝ) / 2) ^ 2 * r / p.G +
      8 * p.ell ^ 2 * ((1 : ℝ) / 2) ^ 4 / (p.G * (4 * ((1 : ℝ) / 2) - 1)) * (z ^ 4 / r) =
    r / (2 * p.G) + p.ell ^ 2 / (2 * p.G) * (z ^ 4 / r) := by
  have hG := p.GPos.ne'
  field_simp [hG]; ring

/-- Punktwertige Kernenergie-Abschätzung: `Δ ≤ A r + B z⁴ / r` ergibt für
    `r₀ = Δ / (2A)` und `c = Δ / (2B)` die Schranke `c r ≤ z⁴` für `0 < r ≤ r₀`. -/
theorem core_gap_lower_on_inner {A B Δ r z : ℝ} (hA : 0 < A) (hB : 0 < B) (hΔ : 0 < Δ)
    (hr : r ≤ Δ / (2 * A)) (hgap : Δ ≤ A * r + B * (z ^ 4 / r)) (hr_pos : 0 < r) :
    (Δ / (2 * B)) * r ≤ z ^ 4 := by
  have h1 : A * r ≤ Δ / 2 := by
    calc A * r ≤ A * (Δ / (2 * A)) := mul_le_mul_of_nonneg_left hr hA.le
      _ = Δ / 2 := by field_simp [hA.ne']
  have h2 : Δ / 2 ≤ B * (z ^ 4 / r) := by linarith
  calc (Δ / (2 * B)) * r = (Δ / 2) * (r / B) := by ring
    _ ≤ (B * (z ^ 4 / r)) * (r / B) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = z ^ 4 := by field_simp [hB.ne', hr_pos.ne']

/-! ## 2. Elementare Young-Ungleichung und 1D-radiale Hardy-Ungleichung (p = 4) -/

/-- Elementare Young-Ungleichung für Exponenten `(4/3, 4)`:
    `4 u³ v ≤ 3 u⁴ + v⁴` für alle `u, v ≥ 0`. -/
theorem young_three_four {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    4 * u ^ 3 * v ≤ 3 * u ^ 4 + v ^ 4 := by
  have h : 0 ≤ (u - v) ^ 2 * (3 * u ^ 2 + 2 * u * v + v ^ 2) :=
    mul_nonneg (sq_nonneg _) (by positivity)
  linarith

/-- Punktwertige Young-Abschätzung für die radiale Hardy-Ungleichung:
    `4 (F³ F') / r ≤ (3 / 4) (F⁴ / r²) + 64 r² F'⁴` (mit `u = F / (4^{1/4} r^{1/2})`). -/
theorem hardy_pointwise_young {F F' r : ℝ} (hF : 0 ≤ F) (hF' : 0 ≤ F') (hr : 0 < r) :
    4 * F ^ 3 * F' / r ≤ (3 / 4) * (F ^ 4 / r ^ 2) + 64 * r ^ 2 * F' ^ 4 := by
  let s := Real.sqrt 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs2 : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs4 : s ^ 4 = 4 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hs2]; norm_num
  let u' := F / (s * Real.sqrt r)
  let v' := s ^ 3 * Real.sqrt r * F'
  have hu' : 0 ≤ u' := by positivity
  have hv' : 0 ≤ v' := by positivity
  have hY' := young_three_four hu' hv'
  have hr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hr4 : Real.sqrt r ^ 4 = r ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hr2]
  have hlhs' : 4 * u' ^ 3 * v' = 4 * F ^ 3 * F' / r := by
    dsimp only [u', v']
    have hsr_ne : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    field_simp [hs_pos.ne', hsr_ne]
    rw [hr2]; ring
  have hu4' : 3 * u' ^ 4 = (3 / 4) * (F ^ 4 / r ^ 2) := by
    dsimp only [u']; rw [div_pow, mul_pow, hs4, hr4]; ring
  have hv4' : v' ^ 4 = 64 * r ^ 2 * F' ^ 4 := by
    dsimp only [v']
    have hs12 : (s ^ 3) ^ 4 = 64 := by
      rw [← pow_mul, show 3 * 4 = 4 * 3 by norm_num, pow_mul, hs4]; norm_num
    rw [mul_pow, mul_pow, hs12, hr4]
  rw [hlhs', hu4', hv4'] at hY'
  exact hY'

/-- Radiale Hardy-Ungleichung (Exponent 4) auf jedem kompakten Intervall `[a, b]` mit `0 < a ≤ b`:
    `∫ₐᵇ F(r)⁴ / r² dr ≤ 4 * F(a)⁴ / a + 256 * ∫ₐᵇ r² F'(r)⁴ dr`. -/
theorem radial_hardy_four_Icc {F F' : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hderiv : ∀ r ∈ Set.uIcc a b, HasDerivAt F (F' r) r)
    (hF_nn : ∀ r ∈ Set.Icc a b, 0 ≤ F r)
    (hF'_nn : ∀ r ∈ Set.Icc a b, 0 ≤ F' r)
    (hF'_cont : ContinuousOn F' (Set.Icc a b)) :
    ∫ r in a..b, F r ^ 4 / r ^ 2 ≤ 4 * (F a ^ 4 / a) + 256 * ∫ r in a..b, r ^ 2 * F' r ^ 4 := by
  have huicc : Set.uIcc a b = Set.Icc a b := Set.uIcc_of_le hab
  have hF_cont : ContinuousOn F (Set.Icc a b) := fun r hr =>
    (hderiv r (huicc.symm ▸ hr)).continuousAt.continuousWithinAt
  have hpos_r : ∀ r ∈ Set.Icc a b, r ≠ 0 := fun r hr => by linarith [hr.1]
  have hpos_r2 : ∀ r ∈ Set.Icc a b, r ^ 2 ≠ 0 := fun r hr => pow_ne_zero 2 (hpos_r r hr)
  have hFTC_deriv : ∀ r ∈ Set.uIcc a b,
      HasDerivAt (fun t => -(F t ^ 4 / t)) (F r ^ 4 / r ^ 2 - 4 * F r ^ 3 * F' r / r) r := by
    intro r hr
    have hr' : r ∈ Set.Icc a b := huicc ▸ hr
    have hdF : HasDerivAt F (F' r) r := hderiv r hr
    have hdF4 : HasDerivAt (fun t => F t ^ 4) (4 * F r ^ 3 * F' r) r := by
      have h := hdF.pow 4
      exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)
    have hd_div := (hdF4.div (hasDerivAt_id r) (hpos_r r hr')).neg
    refine hd_div.congr_deriv ?_
    have hrne : r ≠ 0 := hpos_r r hr'
    dsimp only [id]
    field_simp [hrne]; ring
  have h_int_lhs : IntervalIntegrable (fun r => F r ^ 4 / r ^ 2) volume a b :=
    ((hF_cont.pow 4).div (continuousOn_id.pow 2) hpos_r2).intervalIntegrable_of_Icc hab
  have h_int_mid : IntervalIntegrable (fun r => 4 * F r ^ 3 * F' r / r) volume a b :=
    ((((continuousOn_const.mul (hF_cont.pow 3)).mul hF'_cont).div continuousOn_id hpos_r)).intervalIntegrable_of_Icc hab
  have h_int_rhs : IntervalIntegrable (fun r => r ^ 2 * F' r ^ 4) volume a b :=
    ((continuousOn_id.pow 2).mul (hF'_cont.pow 4)).intervalIntegrable_of_Icc hab
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hFTC_deriv (h_int_lhs.sub h_int_mid)
  rw [intervalIntegral.integral_sub h_int_lhs h_int_mid] at hFTC
  have hb_nn : 0 ≤ F b ^ 4 / b := div_nonneg (pow_nonneg (hF_nn b ⟨hab, le_refl b⟩) 4) (by linarith)
  have h_ibp : ∫ r in a..b, F r ^ 4 / r ^ 2 ≤
      F a ^ 4 / a + ∫ r in a..b, 4 * F r ^ 3 * F' r / r := by linarith
  have h_young_int : ∫ r in a..b, 4 * F r ^ 3 * F' r / r ≤
      (3 / 4) * (∫ r in a..b, F r ^ 4 / r ^ 2) + 64 * (∫ r in a..b, r ^ 2 * F' r ^ 4) := by
    have h_dom : IntervalIntegrable (fun r => (3 / 4) * (F r ^ 4 / r ^ 2) + 64 * (r ^ 2 * F' r ^ 4))
        volume a b := (h_int_lhs.const_mul (3 / 4)).add (h_int_rhs.const_mul 64)
    have hle := intervalIntegral.integral_mono_on hab h_int_mid h_dom fun r hr => by
      have hy := hardy_pointwise_young (hF_nn r hr) (hF'_nn r hr) (lt_of_lt_of_le ha hr.1)
      linarith
    rw [intervalIntegral.integral_add (h_int_lhs.const_mul (3 / 4)) (h_int_rhs.const_mul 64),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
    exact hle
  linarith

/-! ## 3. Neue quantitative logarithmische untere Feldschranke (P4) -/

/-- Quantitative untere Schranke für `a = w#(0)` aus der radialen Hardy-Abschätzung:
    Gilt `c r ≤ w(r)⁴` auf `(0, r₀]` und `∫_{r₁}^{r₀} (w(r) - a)⁴ / r² dr ≤ 256 D₄`
    für alle `r₁ ∈ (0, r₀]`, dann folgt:
    1. `0 < a` (da `a = 0` einen divergierenden Logarithmus erzeugt),
    2. `a⁴ ≥ (c r₀ / 16) * exp(-4096 D₄ / c)`. -/
theorem capacity_distance_field_lower {w : ℝ → ℝ} {a r0 c D4 : ℝ}
    (ha_nn : 0 ≤ a) (hr0 : 0 < r0) (hc : 0 < c) (hD4 : 0 ≤ D4)
    (hlow : ∀ r, 0 < r → r ≤ r0 → c * r ≤ w r ^ 4)
    (hw_nn : ∀ r, 0 < r → r ≤ r0 → 0 ≤ w r)
    (hcont : ContinuousOn w (Set.Ioc 0 r0))
    (hhardy : ∀ r1, 0 < r1 → r1 ≤ r0 →
      ∫ r in r1..r0, (w r - a) ^ 4 / r ^ 2 ≤ 256 * D4) :
    0 < a ∧ (c * r0 / 16) * Real.exp (-4096 * D4 / c) ≤ a ^ 4 := by
  have hlog_bd : ∀ r1, 0 < r1 → r1 ≤ r0 →
      (∀ r ∈ Set.Icc r1 r0, 2 * a ≤ w r) →
      (c / 16) * Real.log (r0 / r1) ≤ 256 * D4 := by
    intro r1 hr1 hr1r0 h2a
    have h_int_lo : IntervalIntegrable (fun r => (c / 16) / r) volume r1 r0 :=
      (continuousOn_const.div continuousOn_id fun r hr => by
        rw [Set.uIcc_of_le hr1r0] at hr; dsimp only [id]; linarith [hr.1]).intervalIntegrable
    have h_int_hi : IntervalIntegrable (fun r => (w r - a) ^ 4 / r ^ 2) volume r1 r0 := by
      have hc' : ContinuousOn w (Set.Icc r1 r0) := hcont.mono fun r hr =>
        ⟨lt_of_lt_of_le hr1 hr.1, hr.2⟩
      exact (((hc'.sub continuousOn_const).pow 4).div (continuousOn_id.pow 2)
        fun r hr => pow_ne_zero 2 (by dsimp only [id]; linarith [hr.1])).intervalIntegrable_of_Icc hr1r0
    have hmono := intervalIntegral.integral_mono_on hr1r0 h_int_lo h_int_hi fun r hr => by
      have hr_pos : 0 < r := lt_of_lt_of_le hr1 hr.1
      have hw_half : w r / 2 ≤ w r - a := by linarith [h2a r hr]
      have hw0 : 0 ≤ w r / 2 := div_nonneg (hw_nn r hr_pos hr.2) (by norm_num)
      have h4 : (w r / 2) ^ 4 ≤ (w r - a) ^ 4 := pow_le_pow_left₀ hw0 hw_half 4
      have hc_le : c * r / 16 ≤ (w r / 2) ^ 4 := by
        rw [div_pow]; norm_num; linarith [hlow r hr_pos hr.2]
      calc (c / 16) / r = (c * r / 16) / r ^ 2 := by field_simp [hr_pos.ne']
        _ ≤ (w r - a) ^ 4 / r ^ 2 := div_le_div_of_nonneg_right (hc_le.trans h4) (sq_nonneg r)
    have hlog_eq : ∫ r in r1..r0, (c / 16) / r = (c / 16) * Real.log (r0 / r1) := by
      have heq : (fun r => (c / 16) / r) = fun r => (c / 16) * r⁻¹ := by
        ext r; rw [div_eq_mul_inv]
      rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos hr1 hr0]
    rw [hlog_eq] at hmono
    exact hmono.trans (hhardy r1 hr1 hr1r0)
  have ha_pos : 0 < a := by
    by_contra h0
    have ha0 : a = 0 := le_antisymm (le_of_not_gt h0) ha_nn
    subst ha0
    let r1 := r0 * Real.exp (-(4096 * D4 / c + 1))
    have hr1_pos : 0 < r1 := by positivity
    have hpos_term : 0 ≤ 4096 * D4 / c := by positivity
    have hr1_le : r1 ≤ r0 := mul_le_of_le_one_right hr0.le
      (Real.exp_le_one_iff.mpr (by linarith))
    have hbd := hlog_bd r1 hr1_pos hr1_le fun r hr => by
      simpa using hw_nn r (lt_of_lt_of_le hr1_pos hr.1) hr.2
    have hdiv : r0 / r1 = Real.exp (4096 * D4 / c + 1) := by
      dsimp only [r1]; rw [Real.exp_neg]; field_simp [hr0.ne', (Real.exp_pos _).ne']
    rw [hdiv, Real.log_exp] at hbd
    have heq : (c / 16) * (4096 * D4 / c + 1) = 256 * D4 + c / 16 := by field_simp [hc.ne']; ring
    linarith
  refine ⟨ha_pos, ?_⟩
  let r1 := 16 * a ^ 4 / c
  have hr1_pos : 0 < r1 := by positivity
  by_cases hcmp : r0 ≤ r1
  · have hexp_le : Real.exp (-4096 * D4 / c) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)
    have hcr0_le : c * r0 / 16 ≤ a ^ 4 := by
      have h1 : c * r0 ≤ c * r1 := mul_le_mul_of_nonneg_left hcmp hc.le
      have h2 : c * r1 = 16 * a ^ 4 := by dsimp only [r1]; field_simp [hc.ne']
      linarith
    calc (c * r0 / 16) * Real.exp (-4096 * D4 / c)
        ≤ (c * r0 / 16) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ a ^ 4 := by linarith
  · push Not at hcmp
    have h2a : ∀ r ∈ Set.Icc r1 r0, 2 * a ≤ w r := fun r hr => by
      have hcr : 16 * a ^ 4 ≤ c * r := by
        have h1 := mul_le_mul_of_nonneg_left hr.1 hc.le
        have h2 : c * r1 = 16 * a ^ 4 := by dsimp only [r1]; field_simp [hc.ne']
        linarith
      have h4 : (2 * a) ^ 4 ≤ w r ^ 4 := by
        calc (2 * a) ^ 4 = 16 * a ^ 4 := by ring
          _ ≤ c * r := hcr
          _ ≤ w r ^ 4 := hlow r (lt_of_lt_of_le hr1_pos hr.1) hr.2
      exact le_of_pow_le_pow_left₀ (by norm_num) (hw_nn r (lt_of_lt_of_le hr1_pos hr.1) hr.2) h4
    have hlog := hlog_bd r1 hr1_pos hcmp.le h2a
    have hlog_le : -4096 * D4 / c ≤ Real.log (r1 / r0) := by
      have h1 : Real.log (r0 / r1) ≤ 4096 * D4 / c := by
        calc Real.log (r0 / r1) = (16 / c) * ((c / 16) * Real.log (r0 / r1)) := by
              field_simp [hc.ne']
          _ ≤ (16 / c) * (256 * D4) := mul_le_mul_of_nonneg_left hlog (by positivity)
          _ = 4096 * D4 / c := by ring
      have hneg : Real.log (r1 / r0) = -Real.log (r0 / r1) := by
        rw [← Real.log_inv, inv_div]
      rw [neg_mul, neg_div]
      linarith
    have hexp_le : Real.exp (-4096 * D4 / c) ≤ r1 / r0 := by
      have h1 := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (div_pos hr1_pos hr0)] at h1
    calc (c * r0 / 16) * Real.exp (-4096 * D4 / c)
        ≤ (c * r0 / 16) * (r1 / r0) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = a ^ 4 := by dsimp only [r1]; field_simp [hr0.ne', hc.ne']

/-! ## 4. Endliche obere Ladungsschranke `Q̄` aus der Hardy-Materieabschätzung -/

def plateauQbar (p : Parameters) : ℝ :=
  max (4 * coreB p) (2 * Real.sqrt (coreA p * coreB p) / mstar p)

theorem plateauQbar_pos (p : Parameters) : 0 < plateauQbar p := by
  unfold plateauQbar
  have hB := coreB_pos p
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem plateau_energy_lower_of_HG (p : Parameters) {Q EStar W J T V : ℝ}
    (hQ : plateauQbar p ≤ Q) (hW_lt : W < EStar) (hJ : 0 < J) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hHG : (EStar - W) ^ 2 * J ≤
      16 * coreB p ^ 2 * T + (4 * coreA p * coreB p / mstar p ^ 2) * V) :
    EStar ≤ Q ^ 2 / (4 * J) + T + V + W := by
  have hA := coreA_pos p
  have hB := coreB_pos p
  have hms : 0 < mstar p := by unfold mstar; exact Real.sqrt_pos.mpr (by linarith [p.lamLt])
  have hC1 : 16 * coreB p ^ 2 ≤ plateauQbar p ^ 2 := by
    have h1 : 4 * coreB p ≤ plateauQbar p := le_max_left _ _
    nlinarith [sq_nonneg (plateauQbar p - 4 * coreB p)]
  have hC2 : 4 * coreA p * coreB p / mstar p ^ 2 ≤ plateauQbar p ^ 2 := by
    have h1 : 2 * Real.sqrt (coreA p * coreB p) / mstar p ≤ plateauQbar p := le_max_right _ _
    have h2 : (2 * Real.sqrt (coreA p * coreB p) / mstar p) ^ 2 =
        4 * coreA p * coreB p / mstar p ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← h2]
    exact sq_le_sq' (by linarith [show 0 ≤ 2 * Real.sqrt (coreA p * coreB p) / mstar p by positivity]) h1
  have hHG' : (EStar - W) ^ 2 * J ≤ plateauQbar p ^ 2 * (T + V) := by
    have h1 := mul_le_mul_of_nonneg_right hC1 hT
    have h2 := mul_le_mul_of_nonneg_right hC2 hV
    linarith
  have hgap := matter_energy_gap Q (plateauQbar p) (EStar - W) J (T + V)
    (le_trans (plateauQbar_pos p).le hQ) (plateauQbar_pos p) (sub_pos.mpr hW_lt).le hJ (add_nonneg hT hV) hHG'
  have hlow := plateau_lower_bound Q (plateauQbar p) EStar W (Q ^ 2 / (4 * J) + T + V)
    (plateauQbar_pos p) hQ hW_lt (by linarith)
  linarith

end

end SSZ.M1

#print axioms SSZ.M1.core_W2_alpha
#print axioms SSZ.M1.core_W4_alpha
#print axioms SSZ.M1.core_energy_third
#print axioms SSZ.M1.core_energy_half
#print axioms SSZ.M1.radial_hardy_four_Icc
#print axioms SSZ.M1.capacity_distance_field_lower
#print axioms SSZ.M1.plateau_energy_lower_of_HG
