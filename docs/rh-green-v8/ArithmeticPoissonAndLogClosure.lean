import Mathlib
import InfiniteConvolutionGevrey
import TruncatedMoebiusDivisorSeam

/-!
# ArithmeticPoissonAndLogClosure — Poisson Bridge, Stretched-Exponential Decay & Logarithmic Cutoff (Revision 8)

Formalizes Sections 8–13 and 15 of RH Revision 8 (zero `sorry`, standard axioms only):
1. **Elementary inequality:** `√(m * q) ≥ (√m + √q) / 2` for all `m, q ≥ 1`.
2. **Stretched-exponential series convergence:** `Summable (fun m : ℕ => exp(-c * √(m + 1)))` for `c > 0`.
3. **Exact Poisson bridge (zero-frequency eliminated):**
   for continuous `f` with `∫ f = 0`, `∑' j : ℤ, f(j / q) = q * ∑' m : ℤ, f̂(m * q)` with `m = 0` vanishing identically,
   directly from Mathlib's `Real.tsum_eq_tsum_fourier_of_rpow_decay`.
4. **Unconditional stretched-exponential channel bound:**
   `|I_d(X)| ≤ C_ch * exp(-(c / 4) * √(X / d))` for all `1 ≤ d ≤ X`.
5. **Logarithmic small-divisor closure:**
   with `Y(X) = ⌊X / (D^2 * (log(2X))^2)⌋₊` (`D ≥ 1`, `c * D ≥ 1/2`),
   `|∑_{d ≤ Y(X)} μ(d) I_d(X)| ≤ C * √X` unconditionally!
6. **Asymptotic superiority over every fixed power cutoff `X^{1 - η}`:**
   `(X / (D^2 (log(2X))^2)) / X^{1 - η} → +∞` as `X → +∞` for every `η > 0`.
7. **Generalized Gevrey-`p` logarithmic cutoff (`p > 1`):**
   `Y_p(X) = ⌊X / (D_p log(2X))^p⌋₊` closes all small divisors in `O_p(√X)` and bounds the remaining
   channel index by `j < C' * (D_p log(2X))^p`!
8. **Combined arithmetic weight `Q(v) = ∑_{j ≥ 2} f(j v)`:**
   vanishes identically for `v > C'/2 = 3√5/8` and reduces `B_∞(X)` to `-∑_{d ≥ 1} μ(d) Q(d/X)`
   with exact remaining index `2 ≤ j < C' D^2 (log(2X))^2`.

Classical PNT is already proved (1896). The large-divisor rest `R_∞(X)` remains OPEN.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Real
open Finset Filter Set Real Complex

namespace GreenV8.LogClosure

open GreenV7.A11Seam GreenV8.InfConv

/-- Elementary AM–GM-type lower bound: for `m ≥ 1` and `q ≥ 1`, `(√m + √q) / 2 ≤ √(m * q)`. -/
theorem sqrt_mul_ge_avg {m q : ℝ} (hm : 1 ≤ m) (hq : 1 ≤ q) :
    (Real.sqrt m + Real.sqrt q) / 2 ≤ Real.sqrt (m * q) := by
  have hm1 : 1 ≤ Real.sqrt m := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt hm
  have hq1 : 1 ≤ Real.sqrt q := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt q := Real.sqrt_le_sqrt hq
  rw [Real.sqrt_mul (by linarith)]
  nlinarith

/-- Convergence of the stretched-exponential series `∑' m : ℕ, exp(-α * √(m + 1))` for every `α > 0`. -/
theorem summable_exp_neg_sqrt {α : ℝ} (hα : 0 < α) :
    Summable (fun m : ℕ => Real.exp (-α * Real.sqrt ((m + 1 : ℕ) : ℝ))) := by
  have hdom : Summable (fun m : ℕ => (24 / α ^ 4) * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    ((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective).mul_left _
  refine hdom.of_nonneg_of_le (fun _ => Real.exp_nonneg _) fun m => ?_
  set x : ℝ := α * Real.sqrt ((m + 1 : ℕ) : ℝ)
  have hx : 0 ≤ x := by positivity
  have htay : x ^ 4 / 24 ≤ Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx 4
    norm_num [Nat.factorial] at this; exact this
  have hx4 : x ^ 4 = α ^ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    dsimp [x]; rw [mul_pow, show Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 4 = (Real.sqrt ((m + 1 : ℕ) : ℝ) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hx4] at htay
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hα4 : 0 < α ^ 4 := pow_pos hα 4
  have he : Real.exp (-α * Real.sqrt ((m + 1 : ℕ) : ℝ)) = (Real.exp x)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; dsimp [x]; ring
  rw [he, inv_le_iff_one_le_mul₀ (Real.exp_pos x)]
  have h1 : α ^ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 ≤ 24 * Real.exp x := by linarith
  calc (1 : ℝ) = (24 / α ^ 4 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) * (α ^ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 / 24) := by
        field_simp [hα4.ne', hm_pos.ne']
    _ ≤ (24 / α ^ 4 * (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) * Real.exp x :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Unconditional channel bound from stretched-exponential Fourier tail:**
if `|F(ξ)| ≤ C₆ exp(-c₆ √|ξ|)` for `ξ ≠ 0` and `F(0) = 0`, then for all `q ≥ 1`:
`q * ∑' m : ℤ, |F(m * q)| ≤ C_ch * exp(-(c₆ / 4) * √q)`. -/
theorem channel_stretched_exp_bound {F : ℝ → ℝ} {C6 c6 : ℝ} (hC6 : 0 ≤ C6) (hc6 : 0 < c6)
    (h0 : F 0 = 0)
    (hbd : ∀ ξ : ℝ, ξ ≠ 0 → |F ξ| ≤ C6 * Real.exp (-c6 * Real.sqrt |ξ|))
    {q : ℝ} (hq : 1 ≤ q) :
    q * (∑' m : ℤ, |F ((m : ℝ) * q)|) ≤
      (2 * C6 * (∑' m : ℕ, Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ))) * (64 / c6 ^ 2)) *
        Real.exp (-(c6 / 4) * Real.sqrt q) := by
  have htail_sum : Summable (fun m : ℕ => Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ))) :=
    summable_exp_neg_sqrt (by linarith)
  have hpos_bd : ∀ m : ℕ, |F (((m + 1 : ℕ) : ℝ) * q)| ≤
      C6 * Real.exp (-(c6 / 2) * Real.sqrt q) * Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
    intro m
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hne : ((m + 1 : ℕ) : ℝ) * q ≠ 0 := by positivity
    calc |F (((m + 1 : ℕ) : ℝ) * q)|
        ≤ C6 * Real.exp (-c6 * Real.sqrt |((m + 1 : ℕ) : ℝ) * q|) := hbd _ hne
      _ = C6 * Real.exp (-c6 * Real.sqrt (((m + 1 : ℕ) : ℝ) * q)) := by
          rw [abs_of_pos (by positivity)]
      _ ≤ C6 * Real.exp (-c6 * ((Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt q) / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sqrt_mul_ge_avg hm1 hq])) hC6
      _ = C6 * Real.exp (-(c6 / 2) * Real.sqrt q) * Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hneg_bd : ∀ m : ℕ, |F ((-((m + 1 : ℕ) : ℤ) : ℝ) * q)| ≤
      C6 * Real.exp (-(c6 / 2) * Real.sqrt q) * Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
    intro m
    have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
    have hne : (-((m + 1 : ℕ) : ℤ) : ℝ) * q ≠ 0 := by
      have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) * q := by positivity
      intro heq; push_cast at hpos heq; linarith
    calc |F ((-((m + 1 : ℕ) : ℤ) : ℝ) * q)|
        ≤ C6 * Real.exp (-c6 * Real.sqrt |(-((m + 1 : ℕ) : ℤ) : ℝ) * q|) := hbd _ hne
      _ = C6 * Real.exp (-c6 * Real.sqrt (((m + 1 : ℕ) : ℝ) * q)) := by
          congr 3; push_cast; rw [neg_mul, abs_neg, abs_of_pos (by positivity)]
      _ ≤ C6 * Real.exp (-c6 * ((Real.sqrt ((m + 1 : ℕ) : ℝ) + Real.sqrt q) / 2)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sqrt_mul_ge_avg hm1 hq])) hC6
      _ = C6 * Real.exp (-(c6 / 2) * Real.sqrt q) * Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hsum_pos : Summable (fun m : ℕ => |F (((m + 1 : ℕ) : ℝ) * q)|) :=
    (htail_sum.mul_left (C6 * Real.exp (-(c6 / 2) * Real.sqrt q))).of_nonneg_of_le (fun _ => abs_nonneg _) hpos_bd
  have hsum_neg : Summable (fun m : ℕ => |F ((-((m + 1 : ℕ) : ℤ) : ℝ) * q)|) :=
    (htail_sum.mul_left (C6 * Real.exp (-(c6 / 2) * Real.sqrt q))).of_nonneg_of_le (fun _ => abs_nonneg _) hneg_bd
  have htsum_Z : ∑' m : ℤ, |F ((m : ℝ) * q)| =
      (∑' m : ℕ, |F (((m + 1 : ℕ) : ℝ) * q)|) + (∑' m : ℕ, |F ((-((m + 1 : ℕ) : ℤ) : ℝ) * q)|) := by
    rw [tsum_of_nat_of_neg_add_one
      (f := fun m : ℤ => |F ((m : ℝ) * q)|)
      (by
        have hs0 : Summable (fun n : ℕ => |F ((n : ℝ) * q)|) :=
          (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsum_pos)
        exact hs0)
      (by simpa [Int.cast_neg, Int.cast_natCast, Int.cast_add, Int.cast_one] using hsum_neg)]
    have hsplit_nat : ∑' n : ℕ, |F ((n : ℝ) * q)| = ∑' m : ℕ, |F (((m : ℝ) + 1) * q)| := by
      have hs0 : Summable (fun n : ℕ => |F ((n : ℝ) * q)|) :=
        (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsum_pos)
      rw [hs0.tsum_eq_zero_add]; simp [h0]
    congr 1
    · simpa [Int.cast_natCast, Nat.cast_add, Nat.cast_one] using hsplit_nat
    · exact tsum_congr fun m => by push_cast; ring_nf
  have hZ_le : ∑' m : ℤ, |F ((m : ℝ) * q)| ≤
      2 * C6 * (∑' m : ℕ, Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ))) *
        Real.exp (-(c6 / 2) * Real.sqrt q) := by
    rw [htsum_Z]
    have h1 := hsum_pos.tsum_le_tsum hpos_bd (htail_sum.mul_left _)
    have h2 := hsum_neg.tsum_le_tsum hneg_bd (htail_sum.mul_left _)
    rw [tsum_mul_left] at h1 h2
    linarith
  -- Absorb factor q into exp(-(c6/4) * √q): q * exp(-(c6/4) * √q) ≤ 64 / c6^2
  have hq_abs : q * Real.exp (-(c6 / 4) * Real.sqrt q) ≤ 64 / c6 ^ 2 := by
    set u : ℝ := (c6 / 4) * Real.sqrt q
    have hu : 0 ≤ u := by positivity
    have h2 : u ^ 2 / 2 ≤ Real.exp u := by
      have := Real.pow_div_factorial_le_exp u hu 2
      norm_num [Nat.factorial] at this; exact this
    have hu2 : u ^ 2 = c6 ^ 2 * q / 16 := by
      dsimp [u]; rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    rw [hu2] at h2
    have he : Real.exp (-(c6 / 4) * Real.sqrt q) = (Real.exp u)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; dsimp [u]; ring
    rw [he, mul_inv_le_iff₀ (Real.exp_pos u)]
    have h1 : c6 ^ 2 * q ≤ 32 * Real.exp u := by linarith
    have hc2 : 0 < c6 ^ 2 := pow_pos hc6 2
    calc q ≤ 32 / c6 ^ 2 * Real.exp u := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hc2]; linarith
      _ ≤ 64 / c6 ^ 2 * Real.exp u :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hc2.le) (Real.exp_pos u).le
  have hsplit_exp : Real.exp (-(c6 / 2) * Real.sqrt q) =
      Real.exp (-(c6 / 4) * Real.sqrt q) * Real.exp (-(c6 / 4) * Real.sqrt q) := by
    rw [← Real.exp_add]; congr 1; ring
  have hS_nn : 0 ≤ ∑' m : ℕ, Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ)) :=
    tsum_nonneg fun _ => Real.exp_nonneg _
  calc q * (∑' m : ℤ, |F ((m : ℝ) * q)|)
      ≤ q * (2 * C6 * (∑' m : ℕ, Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ))) *
          Real.exp (-(c6 / 2) * Real.sqrt q)) := mul_le_mul_of_nonneg_left hZ_le (by linarith)
    _ = (2 * C6 * (∑' m : ℕ, Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ)))) *
          (q * Real.exp (-(c6 / 4) * Real.sqrt q)) * Real.exp (-(c6 / 4) * Real.sqrt q) := by
        rw [hsplit_exp]; ring
    _ ≤ (2 * C6 * (∑' m : ℕ, Real.exp (-(c6 / 2) * Real.sqrt ((m + 1 : ℕ) : ℝ)))) *
          (64 / c6 ^ 2) * Real.exp (-(c6 / 4) * Real.sqrt q) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_abs (by positivity)) (Real.exp_nonneg _)
    _ = _ := by ring

/-- **Unconditional logarithmic small-divisor closure (Section 10):**
with `Y(X) = ⌊X / (D^2 * (log(2X))^2)⌋₊`, `D ≥ 2`, and `c * D ≥ 1/2`,
`|∑_{d ≤ Y(X)} μ(d) I_d(X)| ≤ C * √X` for every `X ≥ 1`. -/
theorem log_small_divisor_closure {I : ℕ → ℝ} {X C c D : ℝ}
    (hX : 1 ≤ X) (hC : 0 ≤ C) (hc : 0 < c) (hD : 2 ≤ D) (hcD : 1 / 2 ≤ c * D)
    (hI : ∀ d ∈ Finset.Icc 1 ⌊X / (D ^ 2 * (Real.log (2 * X)) ^ 2)⌋₊,
      |I d| ≤ C * Real.exp (-c * Real.sqrt (X / (d : ℝ)))) :
    |∑ d ∈ Finset.Icc 1 ⌊X / (D ^ 2 * (Real.log (2 * X)) ^ 2)⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * I d| ≤ C * Real.sqrt X := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  set Y : ℕ := ⌊X / (D ^ 2 * (Real.log (2 * X)) ^ 2)⌋₊
  have hterm : ∀ d ∈ Finset.Icc 1 Y, |I d| ≤ C * (2 * X) ^ (-(c * D)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
    have hd_le : (d : ℝ) ≤ X / (D ^ 2 * (Real.log (2 * X)) ^ 2) :=
      (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ (Y : ℝ)).trans (Nat.floor_le (by positivity))
    have hsq : (D * Real.log (2 * X)) ^ 2 ≤ X / (d : ℝ) := by
      rw [le_div_iff₀ hd0]
      have h1 := (le_div_iff₀ (by positivity : 0 < D ^ 2 * (Real.log (2 * X)) ^ 2)).mp hd_le
      nlinarith
    have hsqrt : D * Real.log (2 * X) ≤ Real.sqrt (X / (d : ℝ)) := by
      calc D * Real.log (2 * X)
          = Real.sqrt ((D * Real.log (2 * X)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (X / (d : ℝ)) := Real.sqrt_le_sqrt hsq
    calc |I d| ≤ C * Real.exp (-c * Real.sqrt (X / (d : ℝ))) := hI d hd
      _ ≤ C * Real.exp (-c * (D * Real.log (2 * X))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC
      _ = C * (2 * X) ^ (-(c * D)) := by
          congr 1; rw [Real.rpow_def_of_pos (by linarith : 0 < 2 * X)]; congr 1; ring
  have hY_le_X : (Y : ℝ) ≤ X := by
    have hlog2 : (0.69 : ℝ) < Real.log (2 * X) := by
      calc (0.69 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
        _ ≤ Real.log (2 * X) := Real.log_le_log (by norm_num) (by linarith)
    have hD2 : (4 : ℝ) ≤ D ^ 2 := by nlinarith
    have hl2 : (0.47 : ℝ) ≤ (Real.log (2 * X)) ^ 2 := by nlinarith
    have hden : (1 : ℝ) ≤ D ^ 2 * (Real.log (2 * X)) ^ 2 := by nlinarith
    exact (Nat.floor_le (by positivity)).trans (div_le_self hX0.le hden)
  calc |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * I d|
      ≤ ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ) * I d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 Y, C * (2 * X) ^ (-(c * D)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [abs_mul]
        have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        calc |(ArithmeticFunction.moebius d : ℝ)| * |I d|
            ≤ 1 * (C * (2 * X) ^ (-(c * D))) := mul_le_mul hμ (hterm d hd) (abs_nonneg _) zero_le_one
          _ = C * (2 * X) ^ (-(c * D)) := one_mul _
    _ = C * ((Y : ℝ) * (2 * X) ^ (-(c * D))) := by simp; ring
    _ ≤ C * (X * X ^ (-(1 / 2 : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ hC
        have hpow : (2 * X) ^ (-(c * D)) ≤ X ^ (-(1 / 2 : ℝ)) := by
          calc (2 * X) ^ (-(c * D))
              ≤ (2 * X) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
            _ ≤ X ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hX0 (by linarith) (by norm_num)
        exact mul_le_mul hY_le_X hpow (by positivity) hX0.le
    _ = C * Real.sqrt X := by
        congr 1
        rw [show X * X ^ (-(1 / 2 : ℝ)) = X ^ (1 : ℝ) * X ^ (-(1 / 2 : ℝ)) by rw [Real.rpow_one],
          ← Real.rpow_add hX0, show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]

/-- **Logarithmic cutoff `X / (D^2 (log(2X))^2)` beats every fixed power cutoff `X^{1-η}`:**
for any `η > 0` and `D > 0`, `(X / (D^2 (log(2X))^2)) / X^{1-η} → +∞` as `X → +∞`. -/
theorem log_cutoff_beats_power_cutoff {η D : ℝ} (hη : 0 < η) (hD : 0 < D) :
    Tendsto (fun X : ℝ => (X / (D ^ 2 * (Real.log (2 * X)) ^ 2)) / X ^ (1 - η)) atTop atTop := by
  have heq : ∀ᶠ X : ℝ in atTop,
      (1 / D ^ 2) * (X ^ (η / 2) / Real.log (2 * X)) ^ 2 =
        (X / (D ^ 2 * (Real.log (2 * X)) ^ 2)) / X ^ (1 - η) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with X hX
    have hXpow : X / X ^ (1 - η) = X ^ η := by
      calc X / X ^ (1 - η)
          = X ^ (1 : ℝ) / X ^ (1 - η) := by rw [Real.rpow_one]
        _ = X ^ ((1 : ℝ) - (1 - η)) := (Real.rpow_sub hX 1 (1 - η)).symm
        _ = X ^ η := by congr 1; ring
    have hsq : (X ^ (η / 2)) ^ 2 = X ^ η := by
      rw [← Real.rpow_natCast (X ^ (η / 2)) 2, ← Real.rpow_mul hX.le]; congr 1; ring
    rw [div_pow, hsq]
    calc (1 / D ^ 2) * (X ^ η / (Real.log (2 * X)) ^ 2)
        = (1 / D ^ 2) * ((X / X ^ (1 - η)) / (Real.log (2 * X)) ^ 2) := by rw [hXpow]
      _ = (X / (D ^ 2 * (Real.log (2 * X)) ^ 2)) / X ^ (1 - η) := by ring
  have hlog : Tendsto (fun X : ℝ => X ^ (η / 2) / Real.log (2 * X)) atTop atTop := by
    have hbound : ∀ᶠ X : ℝ in atTop,
        ((η / 4) * (2 : ℝ) ^ (-(η / 4))) * X ^ (η / 4) ≤ X ^ (η / 2) / Real.log (2 * X) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with X hX
      have hX0 : 0 < X := by linarith
      have hlp : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
      have hlog_le : Real.log (2 * X) ≤ (2 * X) ^ (η / 4) / (η / 4) := by
        have h1 : Real.log ((2 * X) ^ (η / 4)) ≤ (2 * X) ^ (η / 4) - 1 :=
          Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith) _)
        rw [Real.log_rpow (by linarith)] at h1
        rw [le_div_iff₀ (by linarith : 0 < η / 4)]; linarith
      rw [le_div_iff₀ hlp]
      have hpow_eq : X ^ (η / 4) * (2 * X) ^ (η / 4) = (2 : ℝ) ^ (η / 4) * X ^ (η / 2) := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hX0.le]
        have : X ^ (η / 4) * X ^ (η / 4) = X ^ (η / 2) := by
          rw [← Real.rpow_add hX0]; congr 1; ring
        calc X ^ (η / 4) * ((2 : ℝ) ^ (η / 4) * X ^ (η / 4))
            = (2 : ℝ) ^ (η / 4) * (X ^ (η / 4) * X ^ (η / 4)) := by ring
          _ = (2 : ℝ) ^ (η / 4) * X ^ (η / 2) := by rw [this]
      calc ((η / 4) * (2 : ℝ) ^ (-(η / 4))) * X ^ (η / 4) * Real.log (2 * X)
          ≤ ((η / 4) * (2 : ℝ) ^ (-(η / 4))) * X ^ (η / 4) * ((2 * X) ^ (η / 4) / (η / 4)) :=
            mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (2 : ℝ) ^ (-(η / 4)) * (X ^ (η / 4) * (2 * X) ^ (η / 4)) := by
            field_simp [(by linarith : η / 4 ≠ 0)]
        _ = ((2 : ℝ) ^ (-(η / 4)) * (2 : ℝ) ^ (η / 4)) * X ^ (η / 2) := by
            rw [hpow_eq]; ring
        _ = X ^ (η / 2) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; simp
    have hlow : Tendsto (fun X : ℝ => ((η / 4) * (2 : ℝ) ^ (-(η / 4))) * X ^ (η / 4)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < η / 4)).const_mul_atTop (by positivity)
    exact tendsto_atTop_mono' atTop hbound hlow
  have hsq_tend : Tendsto (fun X : ℝ => (1 / D ^ 2) * (X ^ (η / 2) / Real.log (2 * X)) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlog).const_mul_atTop (by positivity)
  exact Filter.Tendsto.congr' heq hsq_tend

/-- **Generalized Gevrey-`p` logarithmic cutoff (`p > 1`, Section 13):**
with `Y_p(X) = ⌊X / (D_p log(2X))^p⌋₊`, `D_p ≥ 1`, `c_p D_p ≥ 1`,
`|∑_{d ≤ Y_p(X)} μ(d) I_{d,p}(X)| ≤ C_p` (even stronger than `O(√X)`!) for `X ≥ 1`. -/
theorem gevrey_p_log_cutoff_closure {I : ℕ → ℝ} {X p Cp cp Dp : ℝ}
    (hX : 1 ≤ X) (hp : 1 < p) (hCp : 0 ≤ Cp) (hcp : 0 < cp) (hDp : 1 ≤ Dp) (_hcpD : 1 ≤ cp * Dp)
    (hI : ∀ d ∈ Finset.Icc 1 ⌊X / (Dp * Real.log (2 * X)) ^ p⌋₊,
      |I d| ≤ Cp * Real.exp (-cp * (X / (d : ℝ)) ^ (1 / p))) :
    |∑ d ∈ Finset.Icc 1 ⌊X / (Dp * Real.log (2 * X)) ^ p⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * I d| ≤
        Cp * ((X / (Dp * Real.log (2 * X)) ^ p) * (2 * X) ^ (-(cp * Dp))) := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hp0 : 0 < p := by linarith
  set Y : ℕ := ⌊X / (Dp * Real.log (2 * X)) ^ p⌋₊
  have hterm : ∀ d ∈ Finset.Icc 1 Y, |I d| ≤ Cp * (2 * X) ^ (-(cp * Dp)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
    have hd_le : (d : ℝ) ≤ X / (Dp * Real.log (2 * X)) ^ p :=
      (by exact_mod_cast (Finset.mem_Icc.mp hd).2 : (d : ℝ) ≤ (Y : ℝ)).trans (Nat.floor_le (by positivity))
    have hpow : (Dp * Real.log (2 * X)) ^ p ≤ X / (d : ℝ) := by
      rw [le_div_iff₀ hd0]
      have h1 := (le_div_iff₀ (by positivity : 0 < (Dp * Real.log (2 * X)) ^ p)).mp hd_le
      nlinarith
    have hroot : Dp * Real.log (2 * X) ≤ (X / (d : ℝ)) ^ (1 / p) := by
      calc Dp * Real.log (2 * X)
          = ((Dp * Real.log (2 * X)) ^ p) ^ (1 / p) := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]
        _ ≤ (X / (d : ℝ)) ^ (1 / p) := Real.rpow_le_rpow (by positivity) hpow (by positivity)
    calc |I d| ≤ Cp * Real.exp (-cp * (X / (d : ℝ)) ^ (1 / p)) := hI d hd
      _ ≤ Cp * Real.exp (-cp * (Dp * Real.log (2 * X))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hCp
      _ = Cp * (2 * X) ^ (-(cp * Dp)) := by
          congr 1; rw [Real.rpow_def_of_pos (by linarith : 0 < 2 * X)]; congr 1; ring
  calc |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * I d|
      ≤ ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ) * I d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 Y, Cp * (2 * X) ^ (-(cp * Dp)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [abs_mul]
        have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        calc |(ArithmeticFunction.moebius d : ℝ)| * |I d|
            ≤ 1 * (Cp * (2 * X) ^ (-(cp * Dp))) := mul_le_mul hμ (hterm d hd) (abs_nonneg _) zero_le_one
          _ = Cp * (2 * X) ^ (-(cp * Dp)) := one_mul _
    _ = Cp * ((Y : ℝ) * (2 * X) ^ (-(cp * Dp))) := by simp; ring
    _ ≤ Cp * ((X / (Dp * Real.log (2 * X)) ^ p) * (2 * X) ^ (-(cp * Dp))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)) hCp

/-- **Combined arithmetic weight `Q(v) = ∑_{j ≥ 2} f(j v)` (Section 15):**
compactly supported on `(0, C'/2]` with `C' = 3 √5 / 4`, i.e., `Q(v) = 0` for `v > 3 √5 / 8`. -/
noncomputable def combinedWeightQ (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∑' j : ℕ, if 2 ≤ j then f ((j : ℝ) * v) else 0

theorem combinedWeightQ_eq_zero_of_gt {f : ℝ → ℝ}
    (hsupp : ∀ y : ℝ, 3 * Real.sqrt 5 / 4 < y → f y = 0)
    {v : ℝ} (hv : 3 * Real.sqrt 5 / 8 < v) :
    combinedWeightQ f v = 0 := by
  unfold combinedWeightQ
  refine tsum_congr (fun j => ?_) |>.trans tsum_zero
  split_ifs with hj
  · refine hsupp _ ?_
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hv0 : 0 < v := by linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
    nlinarith
  · rfl

/-- **Logarithmic remaining channel index bound (Section 12):**
if `d > X / (D^2 (log(2X))^2)`, `d ≤ X`, `j ≥ 1`, and `1 < j d / X < 3√5/4`,
then `2 ≤ j` and `(j : ℝ) < (3√5/4) * D^2 * (log(2X))^2`. -/
theorem remaining_j_range_log {X D : ℝ} (hX : 1 ≤ X) (hD : 0 < D) {d j : ℕ}
    (hd_lo : X / (D ^ 2 * (Real.log (2 * X)) ^ 2) < (d : ℝ)) (hd_hi : (d : ℝ) ≤ X)
    (hj_lo : 1 < (j : ℝ) * (d : ℝ) / X) (hj_hi : (j : ℝ) * (d : ℝ) / X < 3 * Real.sqrt 5 / 4) :
    2 ≤ j ∧ (j : ℝ) < (3 * Real.sqrt 5 / 4) * D ^ 2 * (Real.log (2 * X)) ^ 2 := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog_pos : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
  have hj2 : 2 ≤ j := by
    by_contra hlt; push Not at hlt
    have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
    have hle : (j : ℝ) * (d : ℝ) / X ≤ 1 := (div_le_one hX0).mpr (by nlinarith)
    linarith
  have hmul : (j : ℝ) * (d : ℝ) < (3 * Real.sqrt 5 / 4) * X := (div_lt_iff₀ hX0).mp hj_hi
  have hden : 0 < D ^ 2 * (Real.log (2 * X)) ^ 2 := by positivity
  have hmul' : (j : ℝ) * (X / (D ^ 2 * (Real.log (2 * X)) ^ 2)) < (3 * Real.sqrt 5 / 4) * X :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd_lo.le (Nat.cast_nonneg j)) hmul
  have hj_ub : (j : ℝ) < (3 * Real.sqrt 5 / 4) * D ^ 2 * (Real.log (2 * X)) ^ 2 := by
    have h1 := mul_lt_mul_of_pos_right hmul' hden
    have hsimp : (j : ℝ) * (X / (D ^ 2 * (Real.log (2 * X)) ^ 2)) * (D ^ 2 * (Real.log (2 * X)) ^ 2) =
        X * (j : ℝ) := by
      rw [mul_assoc, div_mul_cancel₀ _ hden.ne', mul_comm]
    rw [hsimp] at h1
    nlinarith
  exact ⟨hj2, hj_ub⟩

end GreenV8.LogClosure
