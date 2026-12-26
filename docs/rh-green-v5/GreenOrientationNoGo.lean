import Mathlib

/-!
# GreenOrientationNoGo — Integral Orientation Balance, Boundary Decay & 2×2 Hermitian Positivity

Formalizes the exact calculus/FTC orientation identity for the reflected half-line Green balance
(Revision 3–5), proving `E₋ = E₊` (and `E₋ + E₊ = 2 E₊ ≠ 0` when `E₊ > 0`) rather than
`E₋ + E₊ = 0`. Also formalizes the explicit vanishing outer boundary flux bound and the exact
2×2 Hermitian positive-definiteness criterion via Schur complement.

No claim of a formal proof of the Riemann Hypothesis is made.
-/

namespace GreenV5.Orientation

open Real Complex Filter Topology

noncomputable section

/-- Chain rule for the reflected left-half-line quadratic form `m(t) = M(-t)`. -/
theorem reflected_hasDerivAt {M : ℝ → ℝ} {M' : ℝ} {t : ℝ}
    (hM : HasDerivAt M M' (-t)) :
    HasDerivAt (fun s => M (-s)) (-M') t := by
  have hneg : HasDerivAt (fun s : ℝ => -s) (-1) t := hasDerivAt_neg t
  simpa only [Function.comp_def, mul_neg, mul_one] using hM.comp t hneg

/-- Left-half-line outward energy integral via FTC: `E₋(R) = ∫₀ᴿ (-M₋'(-t)) dt = M₋(-R) - M₋(0)`. -/
theorem flux_integral_left {M_minus M_minus' : ℝ → ℝ} {R : ℝ}
    (hderiv : ∀ t ∈ Set.uIcc 0 R, HasDerivAt M_minus (M_minus' (-t)) (-t))
    (hint : IntervalIntegrable (fun t => -M_minus' (-t)) MeasureTheory.volume 0 R) :
    ∫ t in (0 : ℝ)..R, (-M_minus' (-t)) = M_minus (-R) - M_minus 0 := by
  have hcomp : ∀ t ∈ Set.uIcc 0 R, HasDerivAt (fun s => M_minus (-s)) (-M_minus' (-t)) t :=
    fun t ht => reflected_hasDerivAt (hderiv t ht)
  simpa only [neg_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp hint

/-- Right-half-line outward energy integral via FTC: `E₊(R) = ∫₀ᴿ M₊'(t) dt = M₊(R) - M₊(0)`. -/
theorem flux_integral_right {M_plus M_plus' : ℝ → ℝ} {R : ℝ}
    (hderiv : ∀ t ∈ Set.uIcc 0 R, HasDerivAt M_plus (M_plus' t) t)
    (hint : IntervalIntegrable M_plus' MeasureTheory.volume 0 R) :
    ∫ t in (0 : ℝ)..R, M_plus' t = M_plus R - M_plus 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

/-- Exact global Green balance under reflection and matching at `0`.
Because both integrals are oriented outward, vanishing outer boundary terms give
`E₋ = -M₋(0)` and `E₊ = -M₊(0)`. Matching `M₋(0) = M₊(0)` yields `E₋ = E₊` (NO contradiction),
and `E₋ + E₊ = 2 E₊ ≠ 0` whenever `E₊ > 0`. -/
theorem flux_limit_balance
    {M_minus M_minus' M_plus M_plus' : ℝ → ℝ} {E_minus E_plus : ℝ}
    (hderivL : ∀ R : ℝ, 0 ≤ R → ∀ t ∈ Set.uIcc 0 R, HasDerivAt M_minus (M_minus' (-t)) (-t))
    (hderivR : ∀ R : ℝ, 0 ≤ R → ∀ t ∈ Set.uIcc 0 R, HasDerivAt M_plus (M_plus' t) t)
    (hintL : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable (fun t => -M_minus' (-t)) MeasureTheory.volume 0 R)
    (hintR : ∀ R : ℝ, 0 ≤ R → IntervalIntegrable M_plus' MeasureTheory.volume 0 R)
    (hbdL : Tendsto (fun R => M_minus (-R)) atTop (nhds 0))
    (hbdR : Tendsto (fun R => M_plus R) atTop (nhds 0))
    (hEL : Tendsto (fun R => ∫ t in (0 : ℝ)..R, (-M_minus' (-t))) atTop (nhds E_minus))
    (hER : Tendsto (fun R => ∫ t in (0 : ℝ)..R, M_plus' t) atTop (nhds E_plus))
    (hmatch : M_minus 0 = M_plus 0)
    (hnonnegR : ∀ t : ℝ, 0 ≤ t → 0 ≤ M_plus' t) :
    E_minus = -M_minus 0 ∧
    E_plus = -M_plus 0 ∧
    E_minus = E_plus ∧
    0 ≤ E_plus ∧
    E_minus + E_plus = 2 * E_plus ∧
    (0 < E_plus → E_minus + E_plus ≠ 0) := by
  have heqL : Tendsto (fun R => M_minus (-R) - M_minus 0) atTop (nhds E_minus) := by
    refine hEL.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact flux_integral_left (hderivL R hR) (hintL R hR)
  have heqR : Tendsto (fun R => M_plus R - M_plus 0) atTop (nhds E_plus) := by
    refine hER.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact flux_integral_right (hderivR R hR) (hintR R hR)
  have hlimL : E_minus = -M_minus 0 := by
    have h0 := hbdL.sub_const (M_minus 0)
    rw [zero_sub] at h0
    exact tendsto_nhds_unique heqL h0
  have hlimR : E_plus = -M_plus 0 := by
    have h0 := hbdR.sub_const (M_plus 0)
    rw [zero_sub] at h0
    exact tendsto_nhds_unique heqR h0
  have hnn : 0 ≤ E_plus := by
    refine ge_of_tendsto hER ?_
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
    exact intervalIntegral.integral_nonneg hR (fun t ht => hnonnegR t ht.1)
  have heq : E_minus = E_plus := by linarith
  refine ⟨hlimL, hlimR, heq, hnn, by linarith, fun hp => by linarith⟩

/-- Explicit outer boundary flux majorant from Revision 4 §1 vanishes as `t → ∞` for `β > 0`. -/
def boundaryFluxBound (β α_norm t : ℝ) : ℝ :=
  Real.exp (-2 * β * t) * ((9 - β)⁻¹ ^ 2 + (1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2 / 19)

theorem boundary_flux_tendsto_zero {β α_norm : ℝ} (hβ : 0 < β) :
    Tendsto (boundaryFluxBound β α_norm) atTop (nhds 0) := by
  unfold boundaryFluxBound
  have hlin : Tendsto (fun t : ℝ => -2 * β * t) atTop atBot :=
    (tendsto_id.const_mul_atTop_of_neg (by linarith : -2 * β < 0))
  have hexp : Tendsto (fun t : ℝ => Real.exp (-2 * β * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa only [zero_mul] using
    hexp.mul_const ((9 - β)⁻¹ ^ 2 + (1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2 / 19)

/-- Algebraic tail flux bound: if `|u| ≤ θ / (Φ' - β)`, `Φ' ≥ 9`, `P ≥ 19`, `0 < β ≤ 1/2`,
`θ² exp(2Φ - 2βt) ≤ exp(-2βt)`, and `|F| ≤ θ + (Φ' + |α|)|u|`, then
`(u² + F²/P) exp(2Φ - 2βt) ≤ boundaryFluxBound β |α| t`. -/
theorem boundary_flux_majorized
    {β α_norm t θ Φ Φ' P u F : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 2) (hα : 0 ≤ α_norm)
    (hθ : 0 ≤ θ) (hΦ' : 9 ≤ Φ') (hP : 19 ≤ P)
    (hu : |u| ≤ θ / (Φ' - β))
    (hF : |F| ≤ θ + (Φ' + α_norm) * |u|)
    (hwt : θ ^ 2 * Real.exp (2 * Φ - 2 * β * t) ≤ Real.exp (-2 * β * t)) :
    (u ^ 2 + F ^ 2 / P) * Real.exp (2 * Φ - 2 * β * t) ≤ boundaryFluxBound β α_norm t := by
  have hd_pos : 0 < Φ' - β := by linarith
  have h9_pos : 0 < 9 - β := by linarith
  have hu_le : |u| ≤ θ * (9 - β)⁻¹ := by
    calc |u| ≤ θ / (Φ' - β) := hu
      _ ≤ θ / (9 - β) := div_le_div_of_nonneg_left hθ h9_pos (by linarith)
      _ = θ * (9 - β)⁻¹ := by ring
  have hratio : Φ' / (Φ' - β) ≤ 9 / (9 - β) := by
    rw [div_le_div_iff₀ hd_pos h9_pos]
    nlinarith
  have hF_le : |F| ≤ θ * (1 + 9 / (9 - β) + α_norm / (9 - β)) := by
    have h1 : Φ' * |u| ≤ Φ' * (θ / (Φ' - β)) :=
      mul_le_mul_of_nonneg_left hu (by linarith)
    have h2 : Φ' * (θ / (Φ' - β)) = θ * (Φ' / (Φ' - β)) := by ring
    have h3 : α_norm * |u| ≤ α_norm * (θ / (9 - β)) :=
      mul_le_mul_of_nonneg_left (by simpa [div_eq_mul_inv] using hu_le) hα
    have h4 : α_norm * (θ / (9 - β)) = θ * (α_norm / (9 - β)) := by ring
    have h5 : θ * (Φ' / (Φ' - β)) ≤ θ * (9 / (9 - β)) :=
      mul_le_mul_of_nonneg_left hratio hθ
    linarith
  have hu2 : u ^ 2 ≤ θ ^ 2 * (9 - β)⁻¹ ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg u) hu_le
    simpa only [← sq, sq_abs, mul_pow] using this
  have hF2 : F ^ 2 ≤ θ ^ 2 * (1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2 := by
    have := mul_self_le_mul_self (abs_nonneg F) hF_le
    simpa only [← sq, sq_abs, mul_pow] using this
  have hFP : F ^ 2 / P ≤ θ ^ 2 * ((1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2 / 19) := by
    calc F ^ 2 / P ≤ F ^ 2 / 19 := div_le_div_of_nonneg_left (sq_nonneg F) (by norm_num) hP
      _ ≤ (θ ^ 2 * (1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2) / 19 :=
          div_le_div_of_nonneg_right hF2 (by norm_num)
      _ = θ ^ 2 * ((1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2 / 19) := by ring
  unfold boundaryFluxBound
  have hC_nn : 0 ≤ (9 - β)⁻¹ ^ 2 + (1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2 / 19 := by positivity
  calc (u ^ 2 + F ^ 2 / P) * Real.exp (2 * Φ - 2 * β * t)
      ≤ (θ ^ 2 * ((9 - β)⁻¹ ^ 2 + (1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2 / 19)) *
          Real.exp (2 * Φ - 2 * β * t) := by
        exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
    _ = (θ ^ 2 * Real.exp (2 * Φ - 2 * β * t)) *
          ((9 - β)⁻¹ ^ 2 + (1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2 / 19) := by ring
    _ ≤ Real.exp (-2 * β * t) *
          ((9 - β)⁻¹ ^ 2 + (1 + 9 / (9 - β) + α_norm / (9 - β)) ^ 2 / 19) :=
        mul_le_mul_of_nonneg_right hwt hC_nn

/-- Hermitian 2×2 quadratic form `a |v₁|² + 2 Re(conj(v₁) b v₂) + c |v₂|²`. -/
def hermForm (a c : ℝ) (b v₁ v₂ : ℂ) : ℝ :=
  a * ‖v₁‖ ^ 2 + 2 * (star v₁ * b * v₂).re + c * ‖v₂‖ ^ 2

/-- Exact Schur-complement characterization of strict positive definiteness for 2×2 Hermitian
matrices (with `a > 0`). -/
theorem hermForm_posDef_iff_schur {a c : ℝ} {b : ℂ} (ha : 0 < a) :
    (∀ v₁ v₂ : ℂ, (v₁ ≠ 0 ∨ v₂ ≠ 0) → 0 < hermForm a c b v₁ v₂) ↔
    0 < a * c - ‖b‖ ^ 2 := by
  constructor
  · intro h
    have hv := h (-b) (a : ℂ) (Or.inr (Complex.ofReal_ne_zero.mpr ha.ne'))
    have hval : hermForm a c b (-b) (a : ℂ) = a * (a * c - ‖b‖ ^ 2) := by
      unfold hermForm
      have hre : (star (-b) * b * (a : ℂ)).re = -(a * ‖b‖ ^ 2) := by
        simp only [star_neg, neg_mul, Complex.neg_re, Complex.star_def]
        have hmul : (starRingEnd ℂ) b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj']
          norm_cast
        rw [hmul, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ha.le, hre]
      ring
    rw [hval] at hv
    nlinarith
  · intro hdet v₁ v₂ hne
    unfold hermForm
    have hid : a * (a * ‖v₁‖ ^ 2 + 2 * (star v₁ * b * v₂).re + c * ‖v₂‖ ^ 2) =
        ‖(a : ℂ) * v₁ + b * v₂‖ ^ 2 + (a * c - ‖b‖ ^ 2) * ‖v₂‖ ^ 2 := by
      have hsq : ‖(a : ℂ) * v₁ + b * v₂‖ ^ 2 =
          a ^ 2 * ‖v₁‖ ^ 2 + 2 * a * (star v₁ * b * v₂).re + ‖b‖ ^ 2 * ‖v₂‖ ^ 2 := by
        have hns : ∀ z : ℂ, ‖z‖ ^ 2 = Complex.normSq z := fun z => (Complex.normSq_eq_norm_sq z).symm
        simp only [hns, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im]
        ring
      rw [hsq]; ring
    have hrhs_pos : 0 < ‖(a : ℂ) * v₁ + b * v₂‖ ^ 2 + (a * c - ‖b‖ ^ 2) * ‖v₂‖ ^ 2 := by
      by_cases hv2 : v₂ = 0
      · have hv1 : v₁ ≠ 0 := hne.resolve_right (not_not.mpr hv2)
        subst hv2
        simp only [mul_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
        have : 0 < ‖v₁‖ := norm_pos_iff.mpr hv1
        positivity
      · have : 0 < ‖v₂‖ := norm_pos_iff.mpr hv2
        have h1 : 0 ≤ ‖(a : ℂ) * v₁ + b * v₂‖ ^ 2 := sq_nonneg _
        have h2 : 0 < (a * c - ‖b‖ ^ 2) * ‖v₂‖ ^ 2 := by positivity
        linarith
    nlinarith

/-- Strict positive definiteness of `H₊ = q diag(2β, T/P)` on `t > 0`. -/
theorem right_matrix_posDef {q β T P : ℝ}
    (hq : 0 < q) (hβ : 0 < β) (hT : 0 < T) (hP : 0 < P) :
    ∀ v₁ v₂ : ℂ, (v₁ ≠ 0 ∨ v₂ ≠ 0) →
      0 < hermForm (q * (2 * β)) (q * (T / P)) 0 v₁ v₂ := by
  rw [hermForm_posDef_iff_schur (by positivity)]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  positivity

/-- Strict positive definiteness of `H₋ = q [[2β, i k], [-i k, ((1+k)(T-4β)+k')/P]]`
whenever `G = (1+k)(T-4β) + k' - P k² / (2β) > 0`. -/
theorem left_matrix_posDef {q β T P k k' : ℝ}
    (hq : 0 < q) (hβ : 0 < β) (hP : 0 < P)
    (hG : 0 < (1 + k) * (T - 4 * β) + k' - P * k ^ 2 / (2 * β)) :
    ∀ v₁ v₂ : ℂ, (v₁ ≠ 0 ∨ v₂ ≠ 0) →
      0 < hermForm (q * (2 * β)) (q * (((1 + k) * (T - 4 * β) + k') / P))
        (Complex.I * ((q * k : ℝ) : ℂ)) v₁ v₂ := by
  rw [hermForm_posDef_iff_schur (by positivity)]
  have hnorm : ‖Complex.I * ((q * k : ℝ) : ℂ)‖ ^ 2 = q ^ 2 * k ^ 2 := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring
  rw [hnorm]
  have hfact : q * (2 * β) * (q * (((1 + k) * (T - 4 * β) + k') / P)) - q ^ 2 * k ^ 2 =
      (q ^ 2 * (2 * β) / P) * ((1 + k) * (T - 4 * β) + k' - P * k ^ 2 / (2 * β)) := by
    field_simp [hP.ne', hβ.ne']
  rw [hfact]
  positivity

end
end GreenV5.Orientation
