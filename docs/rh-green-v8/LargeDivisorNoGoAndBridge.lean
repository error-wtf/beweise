import Mathlib
import TruncatedMoebiusDivisorSeam
import InfiniteConvolutionGevrey
import InfiniteMellinProduct
import SmoothMellinFactorization

/-!
# LargeDivisorNoGoAndBridge — Smoothing Cannot Remove `j = 2` Sign Cancellation & Generalized RH Bridge (Revision 8)

Formalizes Sections 16–17 of RH Revision 8 (zero `sorry`, standard axioms only):
1. **Exact isolation of the `j = 2` channel (Section 16):**
   Because `C' / A' = 5 / 4 < 3 / 2`, whenever `A' / 2 < d / X < C' / 2`, every higher index `j ≥ 3`
   satisfies `j * d / X > C'` and therefore vanishes identically!
   Hence `I_d(X) = -f(2 d / X)` **exactly** on this entire proportional interval.
2. **Linear lower bound No-Go (`Ω(X)`):**
   For ANY non-constant smooth window `f` satisfying `|f(y)| ≥ c₀ > 0` on a nonempty open subinterval
   `(u, v) ⊂ (A', C')`,
   `∑_{d ∈ (uX/2, vX/2)} |I_d(X)| ≥ c₀ * ((v - u) / 2 * X - 1) = Ω(X)`.
   No amount of smoothing, compact support, or zero-frequency cancellation can close the `j = 2`
   channel by absolute values alone: genuine Möbius sign cancellation is mathematically indispensable.
3. **Exact conditional producer reduction:**
   If `B_∞(X) = -R_∞(X) + E(X)` with `|E(X)| ≤ C_E * √X` and `R_∞(X) ≤ C_R * X^{1/2 + ε}`,
   then `B_∞(X) ≥ -(C_R + C_E) * X^{1/2 + ε}` and `T_∞(X) = B_∞(X) / X ≥ -(C_R + C_E) * X^{-1/2 + ε}`!
4. **Generalized Landau non-vanishing bridge (`riemannHypothesis_of_generalized_mellin`):**
   Connects the infinite-convolution Mellin product identity `J(z) * F_∞(z) = (z - J(z)) * Ŵ_∞(z)`
   and the already proved `mellinWInf_ne_zero` (`Re z ≠ 0`) directly to the non-vanishing of
   `riemannZeta` on the right critical half-strip `1/2 < Re s < 1` (and hence `RiemannHypothesis`
   via the functional equation, given the holomorphic continuation of `F_∞` from the one-sided
   producer bound — explicitly open!).

Zero `sorry`, standard axioms only. Classical PNT is already proved (1896).
`R_∞(X) ≤ C_ε X^{1/2+ε}` and `RiemannHypothesis` remain OPEN.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction
open Finset Filter Set Real Complex

namespace GreenV8.LargeDivNoGo

open GreenV7.A11Seam GreenV8.InfConv GreenV8.InfMellin

/-- **Key ratio separating `j = 2` from all `j ≥ 3`:** `C' / A' = 5 / 4 < 3 / 2`. -/
theorem ratio_lt_three_halves :
    (3 * Real.sqrt 5 / 4) / (3 / Real.sqrt 5) = 5 / 4 ∧ (5 / 4 : ℝ) < 3 / 2 := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  constructor
  · field_simp [hs5.ne']; nlinarith [hsq5]
  · norm_num

/-- **Exact isolation of `j = 2`:** for `3 / (2 √5) < d / X < 3 √5 / 8`,
every `j ≥ 3` lands strictly above `3 √5 / 4`, so `∑_{j ≥ 2} f(j d / X) = f(2 d / X)` identically! -/
theorem channel_two_isolated {f : ℝ → ℝ}
    (hsupp : ∀ y : ℝ, (y < 3 / Real.sqrt 5 ∨ 3 * Real.sqrt 5 / 4 < y) → f y = 0)
    {r : ℝ} (hr_lo : 3 / (2 * Real.sqrt 5) < r) (hr_hi : r < 3 * Real.sqrt 5 / 8) :
    (∑' j : ℕ, if 1 ≤ j then f ((j : ℝ) * r) else 0) = f (2 * r) := by
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have honly : ∀ j : ℕ, (if 1 ≤ j then f ((j : ℝ) * r) else 0) = if j = 2 then f (2 * r) else 0 := by
    intro j
    rcases j with _ | _ | _ | k
    · simp
    · simp only [zero_add, le_refl, ite_true, Nat.cast_one, one_mul,
        show (1 : ℕ) ≠ 2 by omega, ite_false]
      refine hsupp r (Or.inl ?_)
      have : 3 * Real.sqrt 5 / 8 < 3 / Real.sqrt 5 := by
        rw [div_lt_div_iff₀ (by norm_num) hs5]; nlinarith [hsq5]
      linarith
    · simp
    · simp only [show 1 ≤ k + 3 by omega, ite_true, show k + 3 ≠ 2 by omega, ite_false]
      refine hsupp _ (Or.inr ?_)
      have h3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k + 3)
      have hgt : 3 * Real.sqrt 5 / 4 < 3 * r := by
        have h1 : 3 * Real.sqrt 5 / 4 < 9 / (2 * Real.sqrt 5) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith [hsq5]
        have h2 : 9 / (2 * Real.sqrt 5) = 3 * (3 / (2 * Real.sqrt 5)) := by ring
        linarith
      have hr0 : 0 < r := lt_trans (by positivity) hr_lo
      nlinarith
  simp_rw [honly, tsum_ite_eq]

/-- **Large-Divisor Absolute-Value No-Go (`Ω(X)`, Section 16):**
if `|f(y)| ≥ c₀ > 0` on a nonempty subinterval `(u, v) ⊆ (3/√5, 3√5/4)`, then on the exact
isolated `j = 2` range `d ∈ (uX/2, vX/2)`, the absolute sum grows **linearly** in `X`:
`∑ |I_d(X)| ≥ c₀ * ((v - u) / 2 * X - 1)`. -/
theorem large_divisor_abs_sum_linear_lower {f : ℝ → ℝ}
    (hsupp : ∀ y : ℝ, (y < 3 / Real.sqrt 5 ∨ 3 * Real.sqrt 5 / 4 < y) → f y = 0)
    {u v c0 X : ℝ} (hc0 : 0 ≤ c0)
    (hu : 3 / Real.sqrt 5 ≤ u) (hv : v ≤ 3 * Real.sqrt 5 / 4) (huv : u < v) (hX : 0 < X)
    (hlow : ∀ y : ℝ, u < y → y < v → c0 ≤ |f y|) :
    let S : Finset ℕ := Finset.Ioo ⌊u * X / 2⌋₊ ⌈v * X / 2⌉₊
    c0 * ((v - u) / 2 * X - 1) ≤
      ∑ d ∈ S, |-(∑' j : ℕ, if 1 ≤ j then f ((j : ℝ) * ((d : ℝ) / X)) else 0)| := by
  dsimp only
  set lbN : ℕ := ⌊u * X / 2⌋₊
  set ubN : ℕ := ⌈v * X / 2⌉₊
  set S : Finset ℕ := Finset.Ioo lbN ubN
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hu0 : 0 ≤ u * X / 2 := by
    have : 0 < 3 / Real.sqrt 5 := by positivity
    nlinarith
  have hv0 : 0 ≤ v * X / 2 := by nlinarith
  have hterm : ∀ d ∈ S, c0 ≤ |-(∑' j : ℕ, if 1 ≤ j then f ((j : ℝ) * ((d : ℝ) / X)) else 0)| := by
    intro d hd
    have ⟨hd1, hd2⟩ := Finset.mem_Ioo.mp hd
    have hlo : u * X / 2 < (d : ℝ) := by
      have h1 : (lbN + 1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : lbN + 1 ≤ d)
      linarith [Nat.lt_floor_add_one (u * X / 2)]
    have hhi : (d : ℝ) < v * X / 2 := by
      have h1 : (d : ℝ) ≤ (ubN : ℝ) - 1 := by
        have : (d : ℝ) + 1 ≤ (ubN : ℝ) := by exact_mod_cast (by omega : d + 1 ≤ ubN)
        linarith
      have h2 : (ubN : ℝ) < v * X / 2 + 1 := Nat.ceil_lt_add_one hv0
      linarith
    have hr_lo : 3 / (2 * Real.sqrt 5) < (d : ℝ) / X := by
      rw [lt_div_iff₀ hX]
      calc 3 / (2 * Real.sqrt 5) * X = (3 / Real.sqrt 5) * X / 2 := by ring
        _ ≤ u * X / 2 := by nlinarith
        _ < (d : ℝ) := hlo
    have hr_hi : (d : ℝ) / X < 3 * Real.sqrt 5 / 8 := by
      rw [div_lt_iff₀ hX]
      calc (d : ℝ) < v * X / 2 := hhi
        _ ≤ (3 * Real.sqrt 5 / 4) * X / 2 := by nlinarith
        _ = 3 * Real.sqrt 5 / 8 * X := by ring
    rw [channel_two_isolated hsupp hr_lo hr_hi, abs_neg]
    exact hlow (2 * ((d : ℝ) / X))
      (by rw [show 2 * ((d : ℝ) / X) = (2 * (d : ℝ)) / X by ring, lt_div_iff₀ hX]; linarith)
      (by rw [show 2 * ((d : ℝ) / X) = (2 * (d : ℝ)) / X by ring, div_lt_iff₀ hX]; linarith)
  have hcard : (v - u) / 2 * X - 1 ≤ (S.card : ℝ) := by
    have hnat : S.card = ubN - lbN - 1 := by simp [S, Nat.card_Ioo]
    by_cases hle : lbN + 1 ≤ ubN
    · have hc_eq : (S.card : ℝ) = (ubN : ℝ) - (lbN : ℝ) - 1 := by
        rw [hnat, Nat.cast_sub (by omega : 1 ≤ ubN - lbN),
          Nat.cast_sub (by omega : lbN ≤ ubN), Nat.cast_one]
      have hc1 : v * X / 2 ≤ (ubN : ℝ) := Nat.le_ceil _
      have hc2 : (lbN : ℝ) ≤ u * X / 2 := Nat.floor_le hu0
      linarith
    · push Not at hle
      have hceil_lt : (ubN : ℝ) ≤ (lbN : ℝ) := by exact_mod_cast (by omega : ubN ≤ lbN)
      have hc1 : v * X / 2 ≤ (ubN : ℝ) := Nat.le_ceil _
      have hc2 : (lbN : ℝ) ≤ u * X / 2 := Nat.floor_le hu0
      have hneg : (v - u) / 2 * X - 1 ≤ 0 := by linarith
      exact hneg.trans (Nat.cast_nonneg _)
  calc c0 * ((v - u) / 2 * X - 1)
      ≤ c0 * (S.card : ℝ) := mul_le_mul_of_nonneg_left hcard hc0
    _ = ∑ _d ∈ S, c0 := by simp [mul_comm]
    _ ≤ ∑ d ∈ S, |-(∑' j : ℕ, if 1 ≤ j then f ((j : ℝ) * ((d : ℝ) / X)) else 0)| :=
        Finset.sum_le_sum hterm

/-- **Exact conditional reduction from the directed large-divisor rest `R_∞(X)` to `T_∞(X)`:**
if `B_∞(X) = -R_∞(X) + E(X)`, `|E(X)| ≤ C_E * √X`, and `R_∞(X) ≤ C_R * X^{1/2 + ε}` for `X ≥ 1`,
then `T_∞(X) = B_∞(X) / X ≥ -(C_R + C_E) * X^{-1/2 + ε}`. -/
theorem producer_T_lower_of_large_divisor_rest {B R E : ℝ → ℝ} {CR CE ε X : ℝ}
    (hX : 1 ≤ X) (hCE : 0 ≤ CE) (hε : 0 ≤ ε)
    (hdecomp : B X = -R X + E X)
    (hE : |E X| ≤ CE * Real.sqrt X)
    (hR : R X ≤ CR * X ^ (1 / 2 + ε)) :
    -(CR + CE) * X ^ (-(1 / 2 : ℝ) + ε) ≤ B X / X := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hsqrt_le : Real.sqrt X ≤ X ^ (1 / 2 + ε) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hX (by linarith)
  have hB : -(CR + CE) * X ^ (1 / 2 + ε) ≤ B X := by
    have hE_lo : -(CE * Real.sqrt X) ≤ E X := (abs_le.mp hE).1
    have hCE_le : CE * Real.sqrt X ≤ CE * X ^ (1 / 2 + ε) := mul_le_mul_of_nonneg_left hsqrt_le hCE
    linarith [hdecomp, hR, hE_lo, hCE_le]
  have hpow : X ^ (1 / 2 + ε) / X = X ^ (-(1 / 2 : ℝ) + ε) := by
    calc X ^ (1 / 2 + ε) / X
        = X ^ (1 / 2 + ε) / X ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = X ^ ((1 / 2 + ε) - 1) := (Real.rpow_sub hX0 (1 / 2 + ε) 1).symm
      _ = X ^ (-(1 / 2 : ℝ) + ε) := by congr 1; ring
  rw [le_div_iff₀ hX0]
  calc -(CR + CE) * X ^ (-(1 / 2 : ℝ) + ε) * X
      = -(CR + CE) * (X ^ (1 / 2 + ε) / X * X) := by rw [hpow]; ring
    _ = -(CR + CE) * X ^ (1 / 2 + ε) := by rw [div_mul_cancel₀ _ hX0.ne']
    _ ≤ B X := hB

/-- **Conditional helper step ONLY (NOT the Landau continuation — see Audit Defect V8-2!):**
For ANY Mellin factor `W` with `W(z) ≠ 0` on `Re z ≠ 0`, if `F` *already* satisfies the
extended-strip product identity on `{z : ℂ | -1/2 + ε < z.re}`, then `riemannZeta s ≠ 0` on
`1/2 + ε < s.re < 1`.
**IMPORTANT:** This helper does **not** prove the continuation from `Re z > 0` to `Re z > -1/2 + ε`.
The genuine Landau continuation (deriving the extended-strip identity from the one-sided
arithmetic producer alone, with NO assumed `hprod`) is formalized in
`GreenV8.SmoothLandau.product_identity_of_smooth_producer`,
`GreenV8.SmoothLandau.riemannHypothesis_of_smooth_producer`, and
`GreenV8.SmoothLandau.riemannHypothesis_of_bspline_producer` (`SmoothLandauClosure.lean`). -/
theorem riemannZeta_ne_zero_of_generalized_product {W F : ℂ → ℂ} {ε : ℝ}
    (_hε0 : 0 < ε) (_hε1 : ε < 1 / 2)
    (hW_ne : ∀ z : ℂ, z.re ≠ 0 → W z ≠ 0)
    (hprod : ∀ z : ℂ, -1 / 2 + ε < z.re →
      (z * riemannZeta (1 + z)) * F z = (z - z * riemannZeta (1 + z)) * W z)
    {s : ℂ} (hs_lo : 1 / 2 + ε < s.re) (hs_hi : s.re < 1) :
    riemannZeta s ≠ 0 := by
  intro hzero
  set z : ℂ := s - 1
  have hz_lo : -1 / 2 + ε < z.re := by simp [z]; linarith
  have hz_neg : z.re < 0 := by simp [z]; linarith
  have hz_ne : z ≠ 0 := fun h => by rw [h] at hz_neg; simp at hz_neg
  have heq := hprod z hz_lo
  have h1z : 1 + z = s := by simp [z]
  rw [h1z, hzero, mul_zero, zero_mul, sub_zero] at heq
  have hWz : W z ≠ 0 := hW_ne z hz_neg.ne
  exact (mul_ne_zero hz_ne hWz) heq.symm

/-- **Conditional helper instantiation for `mellinWInf` (see Audit Defect V8-2):**
assumes the extended-strip identity `hprod` as an explicit hypothesis; it is NOT by itself
the Landau closure. Use `SmoothLandauClosure.riemannHypothesis_of_smooth_producer` for the
genuine Landau continuation from the one-sided arithmetic producer. -/
theorem riemannZeta_ne_zero_of_inf_product {F : ℂ → ℂ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hprod : ∀ z : ℂ, -1 / 2 + ε < z.re →
      (z * riemannZeta (1 + z)) * F z = (z - z * riemannZeta (1 + z)) * mellinWInf z)
    {s : ℂ} (hs_lo : 1 / 2 + ε < s.re) (hs_hi : s.re < 1) :
    riemannZeta s ≠ 0 :=
  riemannZeta_ne_zero_of_generalized_product hε0 hε1
    (fun _ hz => mellinWInf_ne_zero hz) hprod hs_lo hs_hi

end GreenV8.LargeDivNoGo
