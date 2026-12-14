import Mathlib

/-!
Mellin-Landau bridge and off-axis energy detector (Alpöge-Claude comparison §4, §6, P0):
1. Exact Mellin kernel for `R₀(y)` on `Re(s) > 1`:
     ∫_{y ∈ Ioi (n : ℝ)} ((1 / n : ℝ) - 1 / y) * (y : ℂ) ^ (-s) = (n : ℂ) ^ (-s) / (s * (s - 1))
2. Exact constant Mellin term on `Ioi (1 : ℝ)` for `Re(s) > 1`:
     ∫_{y ∈ Ioi 1} c₀ * (y : ℂ) ^ (-s) = c₀ / (s - 1)
3. Off-axis energy detector `F_{δ,γ}(u) = 4 cosh(δ u) cos(γ u)`:
   - On critical line (`δ = 0, γ > 0`): `E_{0,γ}(U) = 8 U + 4 sin(2 γ U) / γ`, hence `|E_{0,γ}(U) - 8 U| ≤ 4 / γ`.
   - Off critical line (`δ ≥ 0`): `E_{δ,γ}(U) ≥ 2 * ∫ u in 0..U, exp(2 δ u) * (1 + cos(2 γ u))`.
-/

noncomputable section
namespace RH.LandauMellinBridge

open Complex MeasureTheory Filter Set
open scoped Topology

/-! ## 1. Exact Mellin kernel `(1/n - 1/y) y^{-s}` on `Ioi n` for `1 < Re(s)` -/

private lemma hasDerivAt_cpow_neg_add_one {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => ((t : ℂ) ^ (1 - s)) / (1 - s)) ((y : ℂ) ^ (-s)) y := by
  have hne : (-s : ℂ) ≠ -1 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
    linarith
  have h := hasDerivAt_ofReal_cpow_const' hy.ne' hne
  convert h using 2
  ring

private lemma hasDerivAt_cpow_neg_s {s : ℂ} (hs : 1 < s.re) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s) / s) (-((y : ℂ) ^ (-s - 1))) y := by
  have hne : (-s - 1 : ℂ) ≠ -1 := by
    intro h
    have := congr_arg Complex.re h
    simp at this
    linarith
  have h := (hasDerivAt_ofReal_cpow_const' hy.ne' hne).neg
  convert h using 1
  · ext t
    dsimp
    rw [show (-s - 1 + 1 : ℂ) = -s by ring]
    ring

private lemma tendsto_cpow_atTop_zero {a : ℂ} (ha : a.re < 0) :
    Tendsto (fun y : ℝ => (y : ℂ) ^ a) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hev : ∀ᶠ y : ℝ in atTop, ‖(y : ℂ) ^ a‖ = y ^ a.re := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    exact Complex.norm_cpow_eq_rpow_re_of_pos hy a
  rw [tendsto_congr' hev]
  simpa using tendsto_rpow_neg_atTop (neg_pos.mpr ha)

/-- Exact Mellin transform of the Alpöge-Rubinstein weight `(1/n - 1/y)` on `(n, ∞)`:
    `∫ y in Ioi (n : ℝ), ((1/n - 1/y) : ℂ) * y^{-s} = n^{-s} / (s * (s - 1))` for `1 < Re(s)`. -/
theorem mellin_weight_integral {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : 1 < s.re) :
    (∫ y in Ioi (n : ℝ), (((1 / (n : ℝ) - 1 / y : ℝ) : ℂ) * (y : ℂ) ^ (-s))) =
      (n : ℂ) ^ (-s) / (s * (s - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs0 : s ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr (by intro h; exact hs1 (by rw [h]; ring))
  let F : ℝ → ℂ := fun y =>
    (1 / (n : ℝ) : ℂ) * ((y : ℂ) ^ (1 - s) / (1 - s)) + (y : ℂ) ^ (-s) / s
  have hderiv : ∀ y ∈ Ici (n : ℝ),
      HasDerivAt F ((((1 / (n : ℝ) - 1 / y : ℝ) : ℂ) * (y : ℂ) ^ (-s))) y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le hn_pos hy
    have hA := (hasDerivAt_cpow_neg_add_one hs hy_pos).const_mul (1 / (n : ℝ) : ℂ)
    have hB := hasDerivAt_cpow_neg_s hs hy_pos
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy_pos.ne'
    have hpow : (y : ℂ) ^ (-s - 1) = (y : ℂ) ^ (-s) / (y : ℂ) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hyc, Complex.cpow_neg_one, div_eq_mul_inv]
    convert hA.add hB using 1
    rw [hpow]
    push_cast
    ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    have hA : Tendsto (fun y : ℝ => (1 / (n : ℝ) : ℂ) * ((y : ℂ) ^ (1 - s) / (1 - s))) atTop (𝓝 0) := by
      have ht := tendsto_cpow_atTop_zero (a := 1 - s) (by simp; linarith)
      simpa using (ht.div_const (1 - s)).const_mul (1 / (n : ℝ) : ℂ)
    have hB : Tendsto (fun y : ℝ => (y : ℂ) ^ (-s) / s) atTop (𝓝 0) := by
      have ht := tendsto_cpow_atTop_zero (a := -s) (by simp; linarith)
      simpa using ht.div_const s
    simpa [F] using hA.add hB
  have hint : IntegrableOn (fun y : ℝ => (((1 / (n : ℝ) - 1 / y : ℝ) : ℂ) * (y : ℂ) ^ (-s))) (Ioi (n : ℝ)) := by
    have h1 : IntegrableOn (fun y : ℝ => (1 / (n : ℝ) : ℂ) * (y : ℂ) ^ (-s)) (Ioi (n : ℝ)) := by
      have hreal : IntegrableOn (fun y : ℝ => (1 / (n : ℝ)) * (y ^ (-s.re))) (Ioi (n : ℝ)) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith) hn_pos).const_mul (1 / (n : ℝ))
      refine Integrable.mono' hreal ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro y hy
        exact ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const
          (Complex.continuousAt_ofReal_cpow_const y (-s) (Or.inr (lt_trans hn_pos hy).ne')))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy_pos : 0 < y := lt_trans hn_pos hy
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
        simp
    have h2 : IntegrableOn (fun y : ℝ => (y : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) := by
      have hreal : IntegrableOn (fun y : ℝ => y ^ (-s.re - 1)) (Ioi (n : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hn_pos
      refine Integrable.mono' hreal ?_ ?_
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
        intro y hy
        exact ContinuousAt.continuousWithinAt
          (Complex.continuousAt_ofReal_cpow_const y (-s - 1) (Or.inr (lt_trans hn_pos hy).ne'))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy_pos : 0 < y := lt_trans hn_pos hy
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
        simp
    have hsub : IntegrableOn (fun y : ℝ => (1 / (n : ℝ) : ℂ) * (y : ℂ) ^ (-s) - (y : ℂ) ^ (-s - 1)) (Ioi (n : ℝ)) :=
      h1.sub h2
    refine hsub.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only
    have hy_pos : 0 < y := lt_trans hn_pos hy
    have hyc : (y : ℂ) ≠ 0 := by exact_mod_cast hy_pos.ne'
    have hpow : (y : ℂ) ^ (-s - 1) = (y : ℂ) ^ (-s) / (y : ℂ) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hyc, Complex.cpow_neg_one, div_eq_mul_inv]
    rw [hpow]
    push_cast
    ring
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [hftc, zero_sub]
  dsimp [F]
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have h1n : (n : ℂ) ^ (1 - s) = (n : ℂ) * (n : ℂ) ^ (-s) := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hnc, Complex.cpow_one]
  rw [h1n]
  field_simp [hs0, hs1, h1s, hnc]
  ring

/-- Constant term `∫ y in Ioi 1, c₀ * y^{-s} = c₀ / (s - 1)` for `1 < Re(s)`. -/
theorem mellin_const_integral (c₀ : ℂ) {s : ℂ} (hs : 1 < s.re) :
    (∫ y in Ioi (1 : ℝ), c₀ * (y : ℂ) ^ (-s)) = c₀ / (s - 1) := by
  have hs1 : s - 1 ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have h1s : 1 - s ≠ 0 := by
    intro h; have := congr_arg Complex.re h; simp at this; linarith
  have hderiv : ∀ y ∈ Ici (1 : ℝ),
      HasDerivAt (fun t : ℝ => c₀ * (((t : ℂ) ^ (1 - s)) / (1 - s))) (c₀ * (y : ℂ) ^ (-s)) y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
    exact (hasDerivAt_cpow_neg_add_one hs hy_pos).const_mul c₀
  have hlim : Tendsto (fun t : ℝ => c₀ * (((t : ℂ) ^ (1 - s)) / (1 - s))) atTop (𝓝 0) := by
    have ht := tendsto_cpow_atTop_zero (a := 1 - s) (by simp; linarith)
    simpa using (ht.div_const (1 - s)).const_mul c₀
  have hint : IntegrableOn (fun y : ℝ => c₀ * (y : ℂ) ^ (-s)) (Ioi (1 : ℝ)) := by
    have hreal : IntegrableOn (fun y : ℝ => ‖c₀‖ * (y ^ (-s.re))) (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul ‖c₀‖
    refine Integrable.mono' hreal ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro y hy
      exact ContinuousAt.continuousWithinAt (ContinuousAt.mul continuousAt_const
        (Complex.continuousAt_ofReal_cpow_const y (-s) (Or.inr (lt_trans zero_lt_one hy).ne')))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy_pos : 0 < y := lt_trans zero_lt_one hy
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      simp
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [hftc, zero_sub]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  field_simp [hs1, h1s]
  ring

/-! ## 2. Off-axis energy detector `F_{δ,γ}(u) = 4 cosh(δ u) cos(γ u)` (§6) -/

/-- Normalized off-axis quadrupole mode `F_{δ,γ}(u) = 4 cosh(δ u) cos(γ u)`. -/
def offAxisMode (δ γ u : ℝ) : ℝ :=
  4 * Real.cosh (δ * u) * Real.cos (γ * u)

/-- Energy integral `E_{δ,γ}(U) = ∫ u in 0..U, F_{δ,γ}(u)^2`. -/
def offAxisEnergy (δ γ U : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..U, (offAxisMode δ γ u) ^ 2

/-- On the critical line (`δ = 0, γ > 0`), `E_{0,γ}(U) = 8 U + 4 sin(2 γ U) / γ`,
    so `|E_{0,γ}(U) - 8 U| ≤ 4 / γ`. -/
theorem offAxisEnergy_on_axis {γ : ℝ} (hγ : 0 < γ) (U : ℝ) :
    offAxisEnergy 0 γ U = 8 * U + 4 * Real.sin (2 * γ * U) / γ ∧
    |offAxisEnergy 0 γ U - 8 * U| ≤ 4 / γ := by
  have hγ0 : γ ≠ 0 := ne_of_gt hγ
  have hmode : ∀ u : ℝ, (offAxisMode 0 γ u) ^ 2 = 8 + 8 * Real.cos (2 * γ * u) := by
    intro u
    unfold offAxisMode
    simp only [zero_mul, Real.cosh_zero, mul_one]
    have hcos : Real.cos (γ * u) ^ 2 = (1 + Real.cos (2 * (γ * u))) / 2 := by
      have := Real.cos_two_mul (γ * u)
      linarith
    calc
      (4 * Real.cos (γ * u)) ^ 2 = 16 * Real.cos (γ * u) ^ 2 := by ring
      _ = 16 * ((1 + Real.cos (2 * (γ * u))) / 2) := by rw [hcos]
      _ = 8 + 8 * Real.cos (2 * γ * u) := by ring_nf
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ => 8 * t + 4 * Real.sin (2 * γ * t) / γ)
        (8 + 8 * Real.cos (2 * γ * u)) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => 8 * t) 8 u := by
      simpa using (hasDerivAt_id u).const_mul (8 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => 2 * γ * t) (2 * γ) u := by
      simpa using (hasDerivAt_id u).const_mul (2 * γ)
    have h3 := (Real.hasDerivAt_sin (2 * γ * u)).comp u h2
    have h4 := (h3.const_mul (4 : ℝ)).div_const γ
    convert h1.add h4 using 1
    ext t; dsimp; field_simp [hγ0]; ring
  have hcont : Continuous (fun u : ℝ => 8 + 8 * Real.cos (2 * γ * u)) := by fun_prop
  have heq : offAxisEnergy 0 γ U = 8 * U + 4 * Real.sin (2 * γ * U) / γ := by
    unfold offAxisEnergy
    simp_rw [hmode]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
      (hcont.intervalIntegrable 0 U)]
    simp
  refine ⟨heq, ?_⟩
  rw [heq]
  have hsub : 8 * U + 4 * Real.sin (2 * γ * U) / γ - 8 * U =
      4 * Real.sin (2 * γ * U) / γ := by ring
  rw [hsub, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos hγ]
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _)) hγ.le

/-- Pointwise lower bound `4 cosh(δ u)^2 ≥ exp(2 δ u)`. -/
theorem four_cosh_sq_ge_exp (δ u : ℝ) :
    Real.exp (2 * δ * u) ≤ 4 * Real.cosh (δ * u) ^ 2 := by
  rw [Real.cosh_eq]
  have hpos : 0 < Real.exp (-(δ * u)) := Real.exp_pos _
  have hexp : Real.exp (2 * δ * u) = Real.exp (δ * u) ^ 2 := by
    rw [← Real.exp_nat_mul]
    ring_nf
  rw [hexp]
  have h1 : Real.exp (δ * u) ≤ Real.exp (δ * u) + Real.exp (-(δ * u)) := by linarith
  have h2 : 0 ≤ Real.exp (δ * u) := (Real.exp_pos _).le
  nlinarith

/-- Off the critical line (`δ ≥ 0`), `offAxisEnergy δ γ U` is bounded below by
    `2 * ∫ u in 0..U, exp(2 δ u) * (1 + cos(2 γ u))`. -/
theorem offAxisEnergy_off_axis_lower {δ γ U : ℝ} (hU : 0 ≤ U) :
    2 * (∫ u in (0 : ℝ)..U, Real.exp (2 * δ * u) * (1 + Real.cos (2 * γ * u))) ≤
      offAxisEnergy δ γ U := by
  unfold offAxisEnergy
  have hle : ∀ u ∈ Icc (0 : ℝ) U,
      2 * (Real.exp (2 * δ * u) * (1 + Real.cos (2 * γ * u))) ≤ (offAxisMode δ γ u) ^ 2 := by
    intro u _
    have hcosh := four_cosh_sq_ge_exp δ u
    have hcos : Real.cos (γ * u) ^ 2 = (1 + Real.cos (2 * γ * u)) / 2 := by
      have := Real.cos_two_mul (γ * u)
      rw [show 2 * (γ * u) = 2 * γ * u by ring] at this
      linarith
    have hnonneg : 0 ≤ 1 + Real.cos (2 * γ * u) := by
      have := Real.neg_one_le_cos (2 * γ * u)
      linarith
    calc
      2 * (Real.exp (2 * δ * u) * (1 + Real.cos (2 * γ * u)))
          = 4 * Real.exp (2 * δ * u) * ((1 + Real.cos (2 * γ * u)) / 2) := by ring
      _ ≤ 4 * (4 * Real.cosh (δ * u) ^ 2) * ((1 + Real.cos (2 * γ * u)) / 2) := by
            gcongr
      _ = (4 * Real.cosh (δ * u) * Real.cos (γ * u)) ^ 2 := by
            rw [← hcos]; ring
      _ = (offAxisMode δ γ u) ^ 2 := rfl
  have hint1 : IntervalIntegrable (fun u : ℝ => Real.exp (2 * δ * u) * (1 + Real.cos (2 * γ * u))) volume 0 U :=
    (by fun_prop : Continuous (fun u : ℝ => Real.exp (2 * δ * u) * (1 + Real.cos (2 * γ * u)))).intervalIntegrable 0 U
  have hint2 : IntervalIntegrable (fun u : ℝ => (offAxisMode δ γ u) ^ 2) volume 0 U :=
    (by unfold offAxisMode; fun_prop : Continuous (fun u : ℝ => (offAxisMode δ γ u) ^ 2)).intervalIntegrable 0 U
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hU (hint1.const_mul 2) hint2 hle

end RH.LandauMellinBridge

#print axioms RH.LandauMellinBridge.mellin_weight_integral
#print axioms RH.LandauMellinBridge.mellin_const_integral
#print axioms RH.LandauMellinBridge.offAxisEnergy_on_axis
#print axioms RH.LandauMellinBridge.four_cosh_sq_ge_exp
#print axioms RH.LandauMellinBridge.offAxisEnergy_off_axis_lower
