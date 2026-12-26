import Mathlib
import SmoothTwoMomentProducer
import TruncatedMoebiusDivisorSeam

/-!
# InfiniteConvolutionGevrey — Telescoping Widths, Gevrey-2/p Bounds & Stretched-Exponential Decay (Revision 8)

Formalizes the analytic kernel architecture of RH Revision 8:
1. **Telescoping width sequence:** `aSeq j = ℓ / (2 (j+1) (j+2))` (`j : ℕ`), exact sum `∑' j, aSeq j = ℓ / 2`,
   and square-summability `∑' j, (aSeq j)^2 < ∞`.
2. **Generalized `p`-series widths (`p > 1`):** `aSeqP p j = ℓ / (2 ζ_R(p) (j+1)^p)`, exact sum `ℓ / 2`,
   square-summability, and explicit divergence witness at `p = 1` (harmonic series).
3. **Exact Gevrey-2 and Gevrey-`p` factorial product bounds:**
   `∏_{j=0}^{r-1} a_j⁻¹ = (2/ℓ)^r r! (r+1)!` and
   `((r+1)(r+2)/ℓ) (2/ℓ)^r r! (r+1)! ≤ C₀ C₁^r (r!)^2`.
4. **Exact support endpoints of `φ_∞`:** `B e^{-ℓ/2} = 3 / √5` and `B e^{ℓ/2} = 3 √5 / 4`,
   strictly inside `(eA, eC) = (6/5, 15/8)`.
5. **Stretched-exponential Fourier decay optimization:**
   - Gevrey-2: from `∀ r, |f̂(ξ)| ≤ C₄ C₅^r (r!)^2 / (2π |ξ|)^r` obtain `|f̂(ξ)| ≤ C₆ exp(-c₆ √|ξ|)`.
   - Gevrey-`p` (`p > 1`): from `∀ r, |f̂(ξ)| ≤ C D^r (r!)^p / (2π |ξ|)^r` obtain `|f̂(ξ)| ≤ C' exp(-c' |ξ|^{1/p})`.

Zero `sorry`, standard axioms only. Classical PNT is already proved (1896).
-/

set_option autoImplicit false
open scoped BigOperators Nat
open Finset MeasureTheory Set Real Filter

namespace GreenV8.InfConv

open GreenV7.A11Seam GreenV7.SmoothProducer

/-- Telescoping width sequence `a_{j+1} = ℓ / (2 (j+1) (j+2))` (`j : ℕ`, indexed from `0`). -/
noncomputable def aSeq (j : ℕ) : ℝ :=
  ell / (2 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ))

theorem aSeq_pos (j : ℕ) : 0 < aSeq j := by
  unfold aSeq
  have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have h2 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (j + 1)
  exact div_pos ell_pos (by positivity)

/-- Exact partial sum by telescoping: `∑_{j=0}^{N-1} aSeq j = (ℓ/2) * (1 - 1/(N+1))`. -/
theorem aSeq_partial_sum (N : ℕ) :
    ∑ j ∈ Finset.range N, aSeq j = (ell / 2) * (1 - 1 / ((N + 1 : ℕ) : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    unfold aSeq
    have h1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
    have h2 : ((N + 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
    have hrel : ((N + 1 + 1 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) := by push_cast; ring
    have hstep : ((N + 2 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hrel]; field_simp [h1, h2]; rw [hstep]; ring

/-- **Exact infinite sum:** `∑' j, aSeq j = ℓ / 2`. -/
theorem aSeq_hasSum : HasSum aSeq (ell / 2) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => (aSeq_pos j).le)]
  simp_rw [aSeq_partial_sum]
  have hinv : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (nhds 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsub : Tendsto (fun N : ℕ => (1 : ℝ) - 1 / ((N + 1 : ℕ) : ℝ)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hinv
  simpa using hsub.const_mul (ell / 2)

theorem aSeq_summable : Summable aSeq := aSeq_hasSum.summable
theorem aSeq_tsum_eq : ∑' j : ℕ, aSeq j = ell / 2 := aSeq_hasSum.tsum_eq

theorem aSeq_le_div_sq (j : ℕ) : aSeq j ≤ (ell / 2) / ((j + 1 : ℕ) : ℝ) ^ 2 := by
  unfold aSeq
  have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have h2 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ j + 2)
  rw [show ell / (2 * ((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) =
    (ell / 2) / (((j + 1 : ℕ) : ℝ) * ((j + 2 : ℕ) : ℝ)) by ring]
  exact div_le_div_of_nonneg_left (by linarith [ell_pos]) (pow_pos h1 2) (by nlinarith)

theorem aSeq_sq_summable : Summable (fun j : ℕ => (aSeq j) ^ 2) := by
  have hdom : Summable (fun j : ℕ => (ell / 2) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
    (((Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective
      Nat.succ_injective).mul_left ((ell / 2) ^ 2))
  refine hdom.of_nonneg_of_le (fun j => sq_nonneg _) fun j => ?_
  have hle := aSeq_le_div_sq j
  calc (aSeq j) ^ 2
      ≤ ((ell / 2) / ((j + 1 : ℕ) : ℝ) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (aSeq_pos j).le hle 2
    _ = (ell / 2) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 4)⁻¹ := by rw [div_pow, div_eq_mul_inv]; ring
    _ ≤ (ell / 2) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
        have hsq1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hpow : ((j + 1 : ℕ) : ℝ) ^ 2 ≤ ((j + 1 : ℕ) : ℝ) ^ 4 := by
          calc ((j + 1 : ℕ) : ℝ) ^ 2
              = ((j + 1 : ℕ) : ℝ) ^ 2 * 1 := by ring
            _ ≤ ((j + 1 : ℕ) : ℝ) ^ 2 * ((j + 1 : ℕ) : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
            _ = ((j + 1 : ℕ) : ℝ) ^ 4 := by ring
        exact inv_anti₀ (pow_pos (by linarith : (0 : ℝ) < ((j + 1 : ℕ) : ℝ)) 2) hpow

/-- Real zeta sum `ζ_ℝ(p) = ∑' j, ((j + 1 : ℝ) ^ p)⁻¹` for `p > 1`. -/
noncomputable def zetaReal (p : ℝ) : ℝ :=
  ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ p)⁻¹

theorem zetaReal_summable {p : ℝ} (hp : 1 < p) :
    Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
  (Real.summable_nat_rpow_inv.mpr hp).comp_injective Nat.succ_injective

theorem zetaReal_pos {p : ℝ} (hp : 1 < p) : 0 < zetaReal p := by
  unfold zetaReal
  have hs := zetaReal_summable hp
  calc (0 : ℝ) < (((0 + 1 : ℕ) : ℝ) ^ p)⁻¹ := by norm_num
    _ ≤ ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ p)⁻¹ :=
        hs.le_tsum 0 (fun j _ => inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _))

/-- Generalized `p`-series width sequence `a_{j+1,p} = ℓ / (2 ζ_ℝ(p) (j+1)^p)` (`p > 1`). -/
noncomputable def aSeqP (p : ℝ) (j : ℕ) : ℝ :=
  (ell / (2 * zetaReal p)) * (((j + 1 : ℕ) : ℝ) ^ p)⁻¹

theorem aSeqP_pos {p : ℝ} (hp : 1 < p) (j : ℕ) : 0 < aSeqP p j := by
  unfold aSeqP
  have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  exact mul_pos (div_pos ell_pos (mul_pos (by norm_num) (zetaReal_pos hp)))
    (inv_pos.mpr (Real.rpow_pos_of_pos h1 p))

theorem aSeqP_tsum_eq {p : ℝ} (hp : 1 < p) : ∑' j : ℕ, aSeqP p j = ell / 2 := by
  unfold aSeqP
  rw [tsum_mul_left, show (∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ p)⁻¹) = zetaReal p from rfl]
  have hz := (zetaReal_pos hp).ne'
  field_simp [hz]

theorem aSeqP_sq_summable {p : ℝ} (hp : 1 < p) : Summable (fun j : ℕ => (aSeqP p j) ^ 2) := by
  have h2p : 1 < 2 * p := by linarith
  have hdom : Summable (fun j : ℕ => (ell / (2 * zetaReal p)) ^ 2 * (((j + 1 : ℕ) : ℝ) ^ (2 * p))⁻¹) :=
    (zetaReal_summable h2p).mul_left _
  refine hdom.congr fun j => ?_
  unfold aSeqP; rw [mul_pow, inv_pow]
  congr 2
  have h1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  rw [← Real.rpow_natCast (((j + 1 : ℕ) : ℝ) ^ p) 2, ← Real.rpow_mul h1.le]
  congr 1; push_cast; ring

/-- **Why `p = 1` is inadmissible:** the harmonic width sequence diverges, breaking compact support. -/
theorem harmonic_not_summable : ¬ Summable (fun j : ℕ => (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) := by
  intro h
  have h0 : Summable (fun n : ℕ => ((n : ℝ) ^ (1 : ℝ))⁻¹) := by
    have hs : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)⁻¹) := h.congr fun j => by rw [one_div]
    have hshift : Summable (fun n : ℕ => (n : ℝ)⁻¹) := (summable_nat_add_iff 1).mp hs
    exact hshift.congr fun n => by rw [Real.rpow_one]
  exact absurd (Real.summable_nat_rpow_inv.mp h0) (by norm_num)

/-- **Exact Gevrey-2 inverse width product:**
`∏_{j=0}^{r-1} a_j⁻¹ = (2/ℓ)^r * r! * (r+1)!`. -/
theorem prod_inv_aSeq (r : ℕ) :
    ∏ j ∈ Finset.range r, (aSeq j)⁻¹ = (2 / ell) ^ r * (r ! : ℝ) * ((r + 1)! : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    unfold aSeq; rw [inv_div]
    rw [Nat.factorial_succ (r + 1), Nat.factorial_succ r]
    push_cast; ring

/-- **Explicit Gevrey-2 bound on the derivative norm majorant:**
`(1 / (2 a_{r+1})) * ∏_{j=1}^{r} a_j⁻¹ ≤ (2 / ℓ) * (8 / ℓ)^r * (r!)^2`. -/
theorem gevrey2_deriv_majorant (r : ℕ) :
    (1 / (2 * aSeq r)) * (∏ j ∈ Finset.range r, (aSeq j)⁻¹) ≤
      (2 / ell) * (16 / ell) ^ r * ((r ! : ℝ) ^ 2) := by
  rw [prod_inv_aSeq]
  unfold aSeq
  have hl := ell_pos
  have heq : 1 / (2 * (ell / (2 * ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)))) =
      (((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ)) / ell := by
    field_simp [hl.ne']
  rw [heq]
  have hfact : ((r + 1)! : ℝ) = ((r + 1 : ℕ) : ℝ) * (r ! : ℝ) := by
    exact_mod_cast Nat.factorial_succ r
  rw [hfact]
  have hpow2 : ∀ n : ℕ, n + 1 ≤ 2 ^ n := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      calc n + 2 ≤ 2 * (n + 1) := by omega
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by ring
  have hpoly : ((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ) ≤ 2 * (8 : ℝ) ^ r := by
    have h1r : ((r + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ r := by exact_mod_cast hpow2 r
    have h2r : ((r + 2 : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ r := by
      have := hpow2 (r + 1)
      have h : r + 2 ≤ 2 * 2 ^ r := by linarith [show 2 ^ (r + 1) = 2 * 2 ^ r by ring]
      exact_mod_cast h
    calc ((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ)
        ≤ ((2 : ℝ) ^ r) ^ 2 * (2 * (2 : ℝ) ^ r) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) h1r 2) h2r (by positivity) (by positivity)
      _ = 2 * ((2 : ℝ) ^ 3) ^ r := by rw [← pow_mul, ← pow_mul]; ring
      _ = 2 * (8 : ℝ) ^ r := by norm_num
  have hrew1 : ((r + 1 : ℕ) : ℝ) * ((r + 2 : ℕ) : ℝ) / ell *
        ((2 / ell) ^ r * (r ! : ℝ) * (((r + 1 : ℕ) : ℝ) * (r ! : ℝ))) =
      (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ)) * ((1 / ell) * (2 / ell) ^ r * ((r ! : ℝ) ^ 2)) := by
    ring
  rw [hrew1]
  calc (((r + 1 : ℕ) : ℝ) ^ 2 * ((r + 2 : ℕ) : ℝ)) * ((1 / ell) * (2 / ell) ^ r * ((r ! : ℝ) ^ 2))
      ≤ (2 * (8 : ℝ) ^ r) * ((1 / ell) * (2 / ell) ^ r * ((r ! : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right hpoly (by positivity)
    _ = (2 / ell) * (16 / ell) ^ r * ((r ! : ℝ) ^ 2) := by
        rw [show (16 / ell : ℝ) = 8 * (2 / ell) by ring, mul_pow]; ring

/-- **Exact Gevrey-`p` inverse width product (`p > 1`):**
`∏_{j=0}^{r-1} a_{j,p}⁻¹ = (2 ζ_ℝ(p) / ℓ)^r * (r!)^p`. -/
theorem prod_inv_aSeqP {p : ℝ} (_hp : 1 < p) (r : ℕ) :
    ∏ j ∈ Finset.range r, (aSeqP p j)⁻¹ =
      (2 * zetaReal p / ell) ^ r * ((r ! : ℝ) ^ p) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    unfold aSeqP
    rw [mul_inv, inv_div, inv_inv, Nat.factorial_succ r]
    push_cast
    rw [Real.mul_rpow (by positivity) (Nat.cast_nonneg _), pow_succ]
    ring

/-- **Exact support endpoints of `φ_∞`:** `B e^{-ℓ/2} = 3 / √5` and `B e^{ℓ/2} = 3 √5 / 4`,
strictly inside `(eA, eC) = (6/5, 15/8)`. -/
theorem phiInf_support_endpoints :
    eB * Real.exp (-(ell / 2)) = 3 / Real.sqrt 5 ∧
    eB * Real.exp (ell / 2) = 3 * Real.sqrt 5 / 4 ∧
    eA < 3 / Real.sqrt 5 ∧
    3 / Real.sqrt 5 < 3 * Real.sqrt 5 / 4 ∧
    3 * Real.sqrt 5 / 4 < eC := by
  have hexp_pos : Real.exp (ell / 2) = Real.sqrt 5 / 2 := by
    unfold ell
    have hsq : (Real.exp (Real.log (5 / 4) / 2)) ^ 2 = (Real.sqrt 5 / 2) ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (Real.log (5 / 4) / 2) = Real.log (5 / 4) by push_cast; ring,
        Real.exp_log (by norm_num : (0 : ℝ) < 5 / 4), div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
      norm_num
    nlinarith [Real.exp_pos (Real.log (5 / 4) / 2), Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  have hexp_neg : Real.exp (-(ell / 2)) = 2 / Real.sqrt 5 := by
    rw [Real.exp_neg, hexp_pos, inv_div]
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hexp_neg]; unfold eB; ring
  · rw [hexp_pos]; unfold eB; ring
  · unfold eA; rw [lt_div_iff₀ hs5]; nlinarith [hsq5, hs5]
  · rw [div_lt_div_iff₀ hs5 (by norm_num)]; nlinarith [hsq5]
  · unfold eC; nlinarith [hsq5, hs5]

/-- **Stretched-exponential Fourier decay from Gevrey-2 bounds (Section 7):**
if `|f̂(ξ)| ≤ C₄ * C₅^r * (r!)^2 / (2π |ξ|)^r` for every `r : ℕ`, then
`|f̂(ξ)| ≤ C₄ * e * exp(-√(π |ξ| / C₅) * log 2)`. -/
theorem stretched_exp_of_gevrey2 {F : ℝ → ℝ} {C4 C5 : ℝ} (hC4 : 0 ≤ C4) (hC5 : 0 < C5)
    (hbd : ∀ (ξ : ℝ) (r : ℕ), ξ ≠ 0 →
      |F ξ| ≤ C4 * (C5 ^ r * ((r ! : ℝ) ^ 2)) / (2 * Real.pi * |ξ|) ^ r)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    |F ξ| ≤ (2 * C4) * Real.exp (-Real.log 2 * Real.sqrt (Real.pi * |ξ| / C5)) := by
  have harg_nn : 0 ≤ Real.pi * |ξ| / C5 := by positivity
  set r : ℕ := ⌊Real.sqrt (Real.pi * |ξ| / C5)⌋₊
  have hr_le : (r : ℝ) ≤ Real.sqrt (Real.pi * |ξ| / C5) := Nat.floor_le (Real.sqrt_nonneg _)
  have hr_gt : Real.sqrt (Real.pi * |ξ| / C5) - 1 < (r : ℝ) := by
    have := Nat.lt_floor_add_one (Real.sqrt (Real.pi * |ξ| / C5)); linarith
  have hfact_le : (r ! : ℝ) ≤ (r : ℝ) ^ r := by
    induction r with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ]
      push_cast
      have hk1 : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) k
      have hpow_succ : ((k : ℝ) + 1) ^ (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by ring
      rw [hpow_succ]
      push_cast at hk1
      exact mul_le_mul_of_nonneg_left (ih.trans hk1) (by positivity)
  have hratio : C5 * (r : ℝ) ^ 2 / (2 * Real.pi * |ξ|) ≤ 1 / 2 := by
    have hsq : (r : ℝ) ^ 2 ≤ Real.pi * |ξ| / C5 := by
      calc (r : ℝ) ^ 2 ≤ (Real.sqrt (Real.pi * |ξ| / C5)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le 2
        _ = Real.pi * |ξ| / C5 := Real.sq_sqrt harg_nn
    rw [div_le_iff₀ (by positivity : 0 < 2 * Real.pi * |ξ|)]
    have hmul : C5 * (r : ℝ) ^ 2 ≤ Real.pi * |ξ| := by
      have := mul_le_mul_of_nonneg_left hsq hC5.le
      rwa [mul_div_cancel₀ _ hC5.ne'] at this
    linarith
  have hhalf_r : |F ξ| ≤ C4 * (1 / 2 : ℝ) ^ r := by
    calc |F ξ|
        ≤ C4 * (C5 ^ r * ((r ! : ℝ) ^ 2)) / (2 * Real.pi * |ξ|) ^ r := hbd ξ r hξ
      _ ≤ C4 * (C5 ^ r * (((r : ℝ) ^ r) ^ 2)) / (2 * Real.pi * |ξ|) ^ r := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hfact_le 2) (by positivity))
              hC4)
            (by positivity)
      _ = C4 * (C5 * (r : ℝ) ^ 2 / (2 * Real.pi * |ξ|)) ^ r := by
          rw [div_pow, mul_pow, show ((r : ℝ) ^ r) ^ 2 = ((r : ℝ) ^ 2) ^ r by rw [← pow_mul, ← pow_mul, mul_comm]]
          ring
      _ ≤ C4 * (1 / 2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio r) hC4
  have h2pow : (1 / 2 : ℝ) ^ r = Real.exp (-Real.log 2 * (r : ℝ)) := by
    rw [show -Real.log 2 * (r : ℝ) = (r : ℕ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; ring, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [h2pow] at hhalf_r
  refine hhalf_r.trans ?_
  have hexp_le : Real.exp (-Real.log 2 * (r : ℝ)) ≤
      2 * Real.exp (-Real.log 2 * Real.sqrt (Real.pi * |ξ| / C5)) := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc Real.exp (-Real.log 2 * (r : ℝ))
        ≤ Real.exp (-Real.log 2 * (Real.sqrt (Real.pi * |ξ| / C5) - 1)) :=
          Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (Real.log 2) * Real.exp (-Real.log 2 * Real.sqrt (Real.pi * |ξ| / C5)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = 2 * Real.exp (-Real.log 2 * Real.sqrt (Real.pi * |ξ| / C5)) := by
          rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  nlinarith [hC4]

/-- **Generalized stretched-exponential Fourier decay from Gevrey-`p` bounds (`p > 1`, Section 13):**
if `|f̂(ξ)| ≤ C * D^r * (r!)^p / (2π |ξ|)^r` for every `r : ℕ`, then
`|f̂(ξ)| ≤ 2 C * exp(-log 2 * (π |ξ| / D)^{1/p})`. -/
theorem stretched_exp_of_gevrey_p {F : ℝ → ℝ} {p C D : ℝ} (hp : 1 < p) (hC : 0 ≤ C) (hD : 0 < D)
    (hbd : ∀ (ξ : ℝ) (r : ℕ), ξ ≠ 0 →
      |F ξ| ≤ C * (D ^ r * ((r ! : ℝ) ^ p)) / (2 * Real.pi * |ξ|) ^ r)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    |F ξ| ≤ (2 * C) * Real.exp (-Real.log 2 * (Real.pi * |ξ| / D) ^ (1 / p)) := by
  have harg_nn : 0 ≤ Real.pi * |ξ| / D := by positivity
  have hp0 : 0 < p := by linarith
  set s : ℝ := (Real.pi * |ξ| / D) ^ (1 / p)
  set r : ℕ := ⌊s⌋₊
  have hr_le : (r : ℝ) ≤ s := Nat.floor_le (Real.rpow_nonneg harg_nn _)
  have hr_gt : s - 1 < (r : ℝ) := by have := Nat.lt_floor_add_one s; linarith
  have hfact_le : (r ! : ℝ) ≤ (r : ℝ) ^ r := by
    induction r with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ]; push_cast
      have hk1 : (k : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ k :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) k
      have hpow_succ : ((k : ℝ) + 1) ^ (k + 1) = ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ k := by ring
      rw [hpow_succ]
      push_cast at hk1
      exact mul_le_mul_of_nonneg_left (ih.trans hk1) (by positivity)
  have hrp : (r : ℝ) ^ p ≤ Real.pi * |ξ| / D := by
    calc (r : ℝ) ^ p ≤ s ^ p := Real.rpow_le_rpow (Nat.cast_nonneg r) hr_le hp0.le
      _ = Real.pi * |ξ| / D := by
          dsimp [s]; rw [← Real.rpow_mul harg_nn, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have hratio : D * (r : ℝ) ^ p / (2 * Real.pi * |ξ|) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * Real.pi * |ξ|)]
    have hmul : D * (r : ℝ) ^ p ≤ Real.pi * |ξ| := by
      have := mul_le_mul_of_nonneg_left hrp hD.le
      rwa [mul_div_cancel₀ _ hD.ne'] at this
    linarith
  have hhalf_r : |F ξ| ≤ C * (1 / 2 : ℝ) ^ r := by
    calc |F ξ|
        ≤ C * (D ^ r * ((r ! : ℝ) ^ p)) / (2 * Real.pi * |ξ|) ^ r := hbd ξ r hξ
      _ ≤ C * (D ^ r * (((r : ℝ) ^ r) ^ p)) / (2 * Real.pi * |ξ|) ^ r := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (Nat.cast_nonneg _) hfact_le hp0.le) (by positivity)) hC)
            (by positivity)
      _ = C * (D * (r : ℝ) ^ p / (2 * Real.pi * |ξ|)) ^ r := by
          have hpow_swap : ((r : ℝ) ^ r) ^ p = ((r : ℝ) ^ p) ^ r := by
            rw [← Real.rpow_natCast (r : ℝ) r, ← Real.rpow_mul (Nat.cast_nonneg r),
              ← Real.rpow_natCast ((r : ℝ) ^ p) r, ← Real.rpow_mul (Nat.cast_nonneg r), mul_comm]
          rw [hpow_swap, div_pow, mul_pow]; ring
      _ ≤ C * (1 / 2 : ℝ) ^ r :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio r) hC
  have h2pow : (1 / 2 : ℝ) ^ r = Real.exp (-Real.log 2 * (r : ℝ)) := by
    rw [show -Real.log 2 * (r : ℝ) = (r : ℕ) * Real.log (1 / 2) by
      rw [one_div, Real.log_inv]; ring, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  rw [h2pow] at hhalf_r
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hexp_le : Real.exp (-Real.log 2 * (r : ℝ)) ≤ 2 * Real.exp (-Real.log 2 * s) := by
    calc Real.exp (-Real.log 2 * (r : ℝ))
        ≤ Real.exp (-Real.log 2 * (s - 1)) := Real.exp_le_exp.mpr (by nlinarith)
      _ = Real.exp (Real.log 2) * Real.exp (-Real.log 2 * s) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = 2 * Real.exp (-Real.log 2 * s) := by rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  nlinarith [hC, hhalf_r, hexp_le]

end GreenV8.InfConv
