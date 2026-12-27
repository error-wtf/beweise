import Mathlib

/-!
# Revision 11 (B9) — PTATG Explicit Box Window, Kernel Limit & Real Zeta Sign (`GreenV11.B9.PTATG`)

Standalone Mathlib-only Lean 4 formalization (`v4.35.0-rc4`, zero dependency on
`GreenV5..V10`, `RH_A11`, or `grh-lean`) formalizing the **new** analytical identities
from Carmen & Lino Casu's direct **Prime Torus Arithmetic Tensor Geometry (PTATG)**
Möbius-window route (complementing `forschung/riemann/ptatg/` and `RH_A11/` without
duplicating them):

1. **Directed vs. undirected correlation (`directed_vs_undirected_counterexample`):**
   Exact witness `H = 2, t = π / (2 log 2)`: `M_2(t) = 1 - i/2`, `M_2(t)^2 = 3/4 - i`,
   `‖M_2(t)‖^2 = 5/4`, `M_2(t)^2 ≠ ‖M_2(t)‖^2`.
2. **Explicit 4-fold box-convolution derivative window (`W(v) = ϕ'(log v)`, `a = (log R)/4`):**
   - `ptatg_box_integral_eq`: `∫ u in 0..a, exp(z u) = (exp(z a) - 1) / z` (`z ≠ 0`).
   - `ptatg_W_hat_ne_zero`: `-z * ((exp(z a) - 1) / z)^4 ≠ 0` whenever `z.re ≠ 0` (`a > 0`).
   - `ptatg_k_hat_zero_limit`: `lim_{z → 0, z ≠ 0} (1/z) * Ŵ(z) = -a^4` (`k̂(0) = -a^4`).
3. **Exact Mellin substitution (`ptatg_mellin_sub_eq`) & entire tail difference
   (`ptatg_tail_sub_pole_entire`):**
   - `∫ X in Ioi 0, W (n / X) * X^{-z-1} = n^{-z} * ∫ v in Ioi 0, W v * v^{z-1}` (`n > 0`).
   - `dslope (fun z => Y^{α-z}) α` is entire and equals `(Y^{α-z} - 1) / (z - α)` for `z ≠ α`.
4. **No twists needed on the positive real line (`dirichlet_eta_term_pos`,
   `one_sub_two_rpow_neg`, `zeta_neg_of_eta_pos`):**
   For real `0 < s < 1`, `(2n - 1)^{-s} - (2n)^{-s} > 0`, `1 - 2^{1-s} < 0`, so
   `η(s) = (1 - 2^{1-s}) ζ(s) > 0` forces `ζ(s) < 0` (hence `≠ 0`).
5. **Two-scale algebraic window step (`window_two_scale_algebra`):**
   Exact deduction `R_{d,Q}(x) ≤ 3840 (log b)^6 / √x + x^{-10^6}` from `(⋆)` and a
   window point `x₁` satisfying `R_{d,Q}(x₁) - (A/B) R_{d,1}(x₁) ≤ x^{-10^6}`.

*Scope boundary:* The quantitative one-sided directed correlation bound `(PT)`
`Re ∫ k̂(t) e^{-it log X} M_H(t)^2 dt ≤ 2π C_ε X^{-1/2+ε}` remains strictly **OPEN**
for an independent PTATG proof of `RiemannHypothesis`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators
open Real Complex Filter MeasureTheory Set

namespace GreenV11.B9.PTATG

/-! ### 1. Directed vs. Undirected Correlation Witness (`H = 2`) -/

/-- Exact separation between directed square `M_2(t)^2` and undirected norm square
`‖M_2(t)‖^2` at `t = π / (2 log 2)`: `M_2(t) = 1 - i/2`, `M_2(t)^2 = 3/4 - i`,
`‖M_2(t)‖^2 = 5/4`. -/
theorem directed_vs_undirected_counterexample :
    let t : ℝ := Real.pi / (2 * Real.log 2)
    let M2 : ℂ := 1 - (1 / 2 : ℂ) * Complex.exp (Complex.I * (t * Real.log 2 : ℝ))
    M2 = 1 - Complex.I / 2 ∧
    M2 ^ 2 = (3 / 4 : ℂ) - Complex.I ∧
    (‖M2‖ ^ 2 : ℝ) = 5 / 4 ∧
    M2 ^ 2 ≠ ((‖M2‖ ^ 2 : ℝ) : ℂ) := by
  intro t M2
  have hlog_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have harg : t * Real.log 2 = Real.pi / 2 := by
    dsimp only [t]; field_simp [hlog_ne]
  have hexp : Complex.exp (Complex.I * (t * Real.log 2 : ℝ)) = Complex.I := by
    rw [harg, show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
    simp
  have hM2 : M2 = 1 - Complex.I / 2 := by
    dsimp only [M2]; rw [hexp]; ring
  have hsq : M2 ^ 2 = (3 / 4 : ℂ) - Complex.I := by
    rw [hM2]; ring_nf; rw [Complex.I_sq]; ring
  have hnorm : (‖M2‖ ^ 2 : ℝ) = 5 / 4 := by
    rw [hM2, ← Complex.normSq_eq_norm_sq]
    have hre : (1 - Complex.I / 2).re = 1 := by simp
    have him : (1 - Complex.I / 2).im = -1 / 2 := by simp; ring
    rw [Complex.normSq_apply, hre, him]; norm_num
  have hne : M2 ^ 2 ≠ ((‖M2‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsq, hnorm]
    intro h
    have := congrArg Complex.im h
    simp at this
  exact ⟨hM2, hsq, hnorm, hne⟩

/-! ### 2. Explicit 4-Fold Box Window Mellin Transform & Nonvanishing -/

/-- Elementary box-indicator Laplace/Mellin integral:
`∫ u in (0 : ℝ)..a, exp(z * u) = (exp(z * a) - 1) / z` for `z ≠ 0`. -/
theorem ptatg_box_integral_eq {a : ℝ} {z : ℂ} (hz : z ≠ 0) :
    ∫ u in (0 : ℝ)..a, Complex.exp (z * (u : ℂ)) = (Complex.exp (z * (a : ℂ)) - 1) / z := by
  let F : ℝ → ℂ := fun u => Complex.exp (z * (u : ℂ)) / z
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) a, HasDerivAt F (Complex.exp (z * (u : ℂ))) u := fun u _ => by
    have h1 : HasDerivAt (fun t : ℝ => z * (t : ℂ)) z u := by
      simpa using (hasDerivAt_id u |>.ofReal_comp).const_mul z
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (z * (t : ℂ)))
        (Complex.exp (z * (u : ℂ)) * z) u := h1.cexp
    refine (h2.div_const z).congr_deriv ?_
    exact mul_div_cancel_right₀ _ hz
  have hint : IntervalIntegrable (fun u : ℝ => Complex.exp (z * (u : ℂ))) volume 0 a :=
    (by fun_prop : Continuous fun u : ℝ => Complex.exp (z * (u : ℂ))).intervalIntegrable 0 a
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F, sub_div]

/-- Exact nonvanishing of the explicit 4-fold box-convolution derivative window
`Ŵ(z) = -z * ((exp(z * a) - 1) / z)^4` off the imaginary axis (`Re z ≠ 0`, `a > 0`). -/
theorem ptatg_W_hat_ne_zero {a : ℝ} (ha : 0 < a) {z : ℂ} (hre : z.re ≠ 0) :
    -z * ((Complex.exp (z * (a : ℂ)) - 1) / z) ^ 4 ≠ 0 := by
  have hz : z ≠ 0 := fun h => hre (by simp [h])
  have hexp_ne : Complex.exp (z * (a : ℂ)) - 1 ≠ 0 := by
    intro h
    have h1 : Complex.exp (z * (a : ℂ)) = 1 := sub_eq_zero.mp h
    have hnorm := congrArg norm h1
    rw [Complex.norm_exp, norm_one] at hnorm
    have hre0 : (z * (a : ℂ)).re = 0 := Real.exp_injective (by simpa using hnorm)
    have hre_mul : (z * (a : ℂ)).re = z.re * a := by simp
    rw [hre_mul] at hre0
    exact hre ((mul_eq_zero.mp hre0).resolve_right ha.ne')
  exact mul_ne_zero (neg_ne_zero.mpr hz) (pow_ne_zero 4 (div_ne_zero hexp_ne hz))

/-- Exact removable limit `k̂(0) = lim_{z → 0, z ≠ 0} (1 / z) * Ŵ(z) = -a^4` (eq. 8.3). -/
theorem ptatg_k_hat_zero_limit {a : ℝ} :
    Tendsto (fun z : ℂ => (1 / z) * (-z * ((Complex.exp (z * (a : ℂ)) - 1) / z) ^ 4))
      (nhdsWithin 0 {0}ᶜ) (nhds (-((a : ℂ) ^ 4))) := by
  have hderiv : HasDerivAt (fun z : ℂ => Complex.exp (z * (a : ℂ))) (a : ℂ) 0 := by
    have hlin : HasDerivAt (fun z : ℂ => z * (a : ℂ)) (a : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (a : ℂ)
    simpa using hlin.cexp
  have hslope : Tendsto (fun z : ℂ => (Complex.exp (z * (a : ℂ)) - 1) / z)
      (nhdsWithin 0 {0}ᶜ) (nhds (a : ℂ)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero).mp hderiv
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using h
  have hpow : Tendsto (fun z : ℂ => -(((Complex.exp (z * (a : ℂ)) - 1) / z) ^ 4))
      (nhdsWithin 0 {0}ᶜ) (nhds (-((a : ℂ) ^ 4))) := (hslope.pow 4).neg
  refine hpow.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzne : z ≠ 0 := Set.mem_compl_singleton_iff.mp hz
  field_simp [hzne]

/-! ### 3. Mellin Substitution Identity & Entire Tail Difference -/

/-- Exact change of variables `v = n / X` in eq. (10.1):
`∫ X in Ioi 0, W (n / X) * X^{-z - 1} = n^{-z} * ∫ v in Ioi 0, W v * v^{z - 1}` (`n > 0`). -/
theorem ptatg_mellin_sub_eq {n : ℝ} (hn : 0 < n) (W : ℝ → ℂ) (z : ℂ) :
    ∫ X in Ioi (0 : ℝ), W (n / X) * (X : ℂ) ^ (-z - 1) =
      (n : ℂ) ^ (-z) * ∫ v in Ioi (0 : ℝ), W v * (v : ℂ) ^ (z - 1) := by
  have himg : Real.exp '' (Set.univ : Set ℝ) = Ioi (0 : ℝ) :=
    Set.ext fun x => ⟨fun ⟨u, _, hu⟩ => hu ▸ Real.exp_pos u,
      fun hx => ⟨Real.log x, trivial, Real.exp_log hx⟩⟩
  have h1 : ∫ X in Ioi (0 : ℝ), W (n / X) * (X : ℂ) ^ (-z - 1) =
      ∫ u : ℝ, W (n / Real.exp u) * Complex.exp (-z * (u : ℂ)) := by
    rw [show (∫ X in Ioi (0 : ℝ), W (n / X) * (X : ℂ) ^ (-z - 1)) =
        ∫ u : ℝ, Real.exp u • (W (n / Real.exp u) * ((Real.exp u : ℝ) : ℂ) ^ (-z - 1)) from
        by
          have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
            (s := Set.univ) (f := Real.exp) (f' := Real.exp)
            MeasurableSet.univ (fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt)
            Real.exp_injective.injOn
            (fun X : ℝ => W (n / X) * (X : ℂ) ^ (-z - 1))
          rw [himg, MeasureTheory.setIntegral_univ] at h
          simpa only [abs_of_pos (Real.exp_pos _)] using h]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    have heu : 0 < Real.exp u := Real.exp_pos u
    rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr heu.ne'),
        ← Complex.ofReal_log heu.le, Real.log_exp]
    rw [show ((Real.exp u : ℝ) : ℂ) = Complex.exp (u : ℂ) from Complex.ofReal_exp u]
    rw [← mul_assoc, mul_comm (Complex.exp (u : ℂ)), mul_assoc, ← Complex.exp_add]
    congr 2; ring
  have h2 : ∫ v in Ioi (0 : ℝ), W v * (v : ℂ) ^ (z - 1) =
      ∫ w : ℝ, W (Real.exp w) * Complex.exp (z * (w : ℂ)) := by
    rw [show (∫ v in Ioi (0 : ℝ), W v * (v : ℂ) ^ (z - 1)) =
        ∫ w : ℝ, Real.exp w • (W (Real.exp w) * ((Real.exp w : ℝ) : ℂ) ^ (z - 1)) from by
          have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
            (s := Set.univ) (f := Real.exp) (f' := Real.exp)
            MeasurableSet.univ (fun w _ => (Real.hasDerivAt_exp w).hasDerivWithinAt)
            Real.exp_injective.injOn
            (fun v : ℝ => W v * (v : ℂ) ^ (z - 1))
          rw [himg, MeasureTheory.setIntegral_univ] at h
          simpa only [abs_of_pos (Real.exp_pos _)] using h]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only
    have hew : 0 < Real.exp w := Real.exp_pos w
    rw [Complex.real_smul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hew.ne'),
        ← Complex.ofReal_log hew.le, Real.log_exp]
    rw [show ((Real.exp w : ℝ) : ℂ) = Complex.exp (w : ℂ) from Complex.ofReal_exp w]
    rw [← mul_assoc, mul_comm (Complex.exp (w : ℂ)), mul_assoc, ← Complex.exp_add]
    congr 2; ring
  rw [h1, h2]
  have hshift := MeasureTheory.integral_sub_left_eq_self
    (fun u : ℝ => W (n / Real.exp u) * Complex.exp (-z * (u : ℂ))) volume (Real.log n)
  rw [← hshift, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  have hdiv : n / Real.exp (Real.log n - w) = Real.exp w := by
    rw [Real.exp_sub, Real.exp_log hn, div_div_eq_mul_div, mul_div_cancel_left₀ _ hn.ne']
  have hexp_eq : Complex.exp (-z * ((Real.log n - w : ℝ) : ℂ)) =
      (n : ℂ) ^ (-z) * Complex.exp (z * (w : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn.ne'),
        ← Complex.ofReal_log hn.le, ← Complex.exp_add]
    congr 1; push_cast; ring
  dsimp only; rw [hdiv, hexp_eq]; ring

/-- Exact entire tail-difference lemma for eq. (12.1):
`dslope (fun z => Y^{α - z}) α` is entire and equals `(Y^{α - z} - 1) / (z - α)` for `z ≠ α`. -/
theorem ptatg_tail_sub_pole_entire {Y α : ℝ} (hY : 0 < Y) :
    Differentiable ℂ (dslope (fun z : ℂ => (Y : ℂ) ^ ((α : ℂ) - z)) (α : ℂ)) ∧
    ∀ z : ℂ, z ≠ (α : ℂ) →
      dslope (fun z : ℂ => (Y : ℂ) ^ ((α : ℂ) - z)) (α : ℂ) z =
        (Y : ℂ) ^ ((α : ℂ) - z) / (z - (α : ℂ)) - 1 / (z - (α : ℂ)) := by
  let f : ℂ → ℂ := fun z => (Y : ℂ) ^ ((α : ℂ) - z)
  have hf_eq : ∀ z : ℂ, f z = Complex.exp (((α : ℂ) - z) * (Real.log Y : ℂ)) := fun z => by
    dsimp only [f]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),
        ← Complex.ofReal_log hY.le, mul_comm]
  have hf_diff : Differentiable ℂ f := fun z =>
    (((differentiableAt_const _).sub differentiableAt_id).mul_const _).cexp.congr_of_eventuallyEq
      (Eventually.of_forall hf_eq)
  refine ⟨differentiableOn_univ.mp <|
      (Complex.differentiableOn_dslope (s := Set.univ) (c := (α : ℂ))
        Filter.univ_mem).mpr hf_diff.differentiableOn, fun z hz => ?_⟩
  change dslope f (α : ℂ) z = f z / (z - (α : ℂ)) - 1 / (z - (α : ℂ))
  rw [dslope_of_ne _ hz, slope_def_field, show f (α : ℂ) = 1 by simp [f], sub_div]

/-! ### 4. Direct Real Nonvanishing on `(0, 1)` Without Twists (§13.1) -/

/-- Every paired Dirichlet-eta term `(2n - 1)^{-s} - (2n)^{-s}` is strictly positive for `s > 0`, `n ≥ 1`. -/
theorem dirichlet_eta_term_pos {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) :
    0 < ((2 * n - 1 : ℕ) : ℝ) ^ (-s) - ((2 * n : ℕ) : ℝ) ^ (-s) := by
  have h1 : (0 : ℝ) < ((2 * n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n - 1)
  have hlt : ((2 * n - 1 : ℕ) : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * n - 1 < 2 * n)
  exact sub_pos.mpr (Real.rpow_lt_rpow_of_neg h1 hlt (by linarith))

/-- For real `s ∈ (0, 1)`, `1 - 2^{1 - s} < 0`. -/
theorem one_sub_two_rpow_neg {s : ℝ} (hs1 : s < 1) :
    1 - (2 : ℝ) ^ (1 - s) < 0 := by
  have hgt : 1 < (2 : ℝ) ^ (1 - s) :=
    Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (sub_pos.mpr hs1)
  linarith

/-- Consequently, from `η = (1 - 2^{1-s}) * ζ_val > 0` on `s ∈ (0, 1)` follows `ζ_val < 0`
(and in particular `ζ_val ≠ 0`), requiring NO quadratic twists on the positive real line. -/
theorem zeta_neg_of_eta_pos {s zeta_val eta_val : ℝ} (hs1 : s < 1)
    (heta_pos : 0 < eta_val) (hrel : eta_val = (1 - (2 : ℝ) ^ (1 - s)) * zeta_val) :
    zeta_val < 0 ∧ zeta_val ≠ 0 := by
  have hneg := one_sub_two_rpow_neg hs1
  have hz : zeta_val < 0 := by nlinarith
  exact ⟨hz, hz.ne⟩

/-! ### 5. Exact Two-Scale Window Algebraic Step (§VIII.1, eq. (5)) -/

/-- Exact deduction of `R_{d,Q}(x) ≤ 3840 (log b)^6 / √x + x^{-10^6}` from `(⋆)`
(`m * rem ≤ f * (log b)^5`) and the window choice `x₁` (`R_Q(x₁) - (A/B) R_1(x₁) ≤ x^{-10^6}`). -/
theorem window_two_scale_algebra {x f A B m a rem logb RQ_x RQ_x1 R1_x1 : ℝ}
    (hx_pos : 0 < x) (hA_pos : 0 < A) (hB_pos : 0 < B) (hm_pos : 0 < m)
    (ha_pos : 0 < a) (hlogb_pos : 0 < logb)
    (hf_eq : f = 3840 * A) (hB_lb : A / logb ≤ B) (hm_lb : Real.sqrt x ≤ m)
    (hrem_eq : rem = a * (B * (RQ_x - RQ_x1) + A * R1_x1))
    (hstar : m * rem ≤ f * a * logb ^ 5)
    (hwin : RQ_x1 - A / B * R1_x1 ≤ x ^ (-(10 ^ 6 : ℝ))) :
    RQ_x ≤ 3840 * logb ^ 6 / Real.sqrt x + x ^ (-(10 ^ 6 : ℝ)) := by
  have hRQ_eq : RQ_x = rem / (a * B) + (RQ_x1 - A / B * R1_x1) := by
    rw [hrem_eq]
    field_simp [ha_pos.ne', hB_pos.ne']
    ring
  have hfirst : rem / (a * B) ≤ 3840 * logb ^ 6 / Real.sqrt x := by
    have h1 : rem ≤ f * a * logb ^ 5 / m := (le_div_iff₀ hm_pos).mpr (by linarith)
    have h2 : rem / (a * B) ≤ f * logb ^ 5 / (m * B) := by
      calc rem / (a * B)
          ≤ (f * a * logb ^ 5 / m) / (a * B) :=
              div_le_div_of_nonneg_right h1 (mul_pos ha_pos hB_pos).le
        _ = f * logb ^ 5 / (m * B) := by field_simp [ha_pos.ne', hB_pos.ne', hm_pos.ne']
    have h3 : Real.sqrt x * (A / logb) ≤ m * B :=
      mul_le_mul hm_lb hB_lb (div_pos hA_pos hlogb_pos).le hm_pos.le
    have hnum_nn : 0 ≤ f * logb ^ 5 := by rw [hf_eq]; positivity
    have hden_pos : 0 < Real.sqrt x * (A / logb) :=
      mul_pos (Real.sqrt_pos.mpr hx_pos) (div_pos hA_pos hlogb_pos)
    calc rem / (a * B)
        ≤ f * logb ^ 5 / (m * B) := h2
      _ ≤ f * logb ^ 5 / (Real.sqrt x * (A / logb)) :=
            div_le_div_of_nonneg_left hnum_nn hden_pos h3
      _ = 3840 * logb ^ 6 / Real.sqrt x := by
            rw [hf_eq]
            field_simp [hA_pos.ne', hlogb_pos.ne', (Real.sqrt_pos.mpr hx_pos).ne']
  linarith

end GreenV11.B9.PTATG
