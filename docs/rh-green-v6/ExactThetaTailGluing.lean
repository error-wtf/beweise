import Mathlib
import DoubleExponentialCountermodel
import ArithmeticThetaSeparation

/-!
# Revision 6 — Exact Theta Tail Asymp & Smoothness (`h(t)` Decomposition)

Proves directly from the **full Riemann theta series** `GreenV5.Arithmetic.thetaR`
(NOT merely its leading term):

    θ_R(t) = π * exp(9t/2 - π exp(2t)) * h(t),
    h(t) = (2π - 3 exp(-2t)) + ∑' k, (k+2)² (2π(k+2)² - 3 exp(-2t)) exp(-π((k+2)² - 1) exp(2t)).

Results proved unconditionally (zero `sorry`, standard axioms only):
1. `h_ge_three`: `h(t) ≥ 2π - 3 > 3` for all `t ≥ 0`.
2. `thetaR_contDiffAt`: `θ_R` and `h` are `C^∞` (in fact real-analytic!) on all of `ℝ`
   (via complex holomorphy on the horizontal strip `{z : ℂ | |z.im| < 1/4}`).
3. Explicit uniform `O(exp(-2t))` bounds on `|h'|, |h''|, |h'''|` for all `t ≥ 0`.
4. Exact asymptotic laws for `pR_true = (-log θ_R)'`, `pR_true'`, `pR_true''`:
   - `|pR_true t - (2π e^{2t} - 9/2)| ≤ C₁ e^{-2t}`
   - `|pR_true' t - 4π e^{2t}| ≤ C₂ e^{-2t}`
   - `|pR_true'' t - 8π e^{2t}| ≤ C₃ e^{-2t}`
5. Also provides the uniform bound `|L'''(t)| ≤ 6` for `L(t) = log(1 + c_b cosh t)`
   and exact derivative bounds for `p₀ = Φ₀'`.
-/

noncomputable section
namespace GreenV6.ThetaTail

open Complex MeasureTheory Filter Set
open scoped Topology
open GreenV5.DoubleExp GreenV5.Arithmetic

/-- Tail summand `k ↦ (k+2)² (2π(k+2)² - 3 e^{-2t}) exp(-π((k+2)² - 1) e^{2t})`. -/
def hTailTerm (t : ℝ) (k : ℕ) : ℝ :=
  let m : ℝ := ((k + 2 : ℕ) : ℝ)
  m ^ 2 * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) *
    Real.exp (-Real.pi * (m ^ 2 - 1) * Real.exp (2 * t))

/-- Rescaled Riemann theta factor `h(t) = (2π - 3 e^{-2t}) + ∑' k, hTailTerm t k`. -/
def hTheta (t : ℝ) : ℝ :=
  (2 * Real.pi - 3 * Real.exp (-2 * t)) + ∑' k : ℕ, hTailTerm t k

/-- Logarithmic slope `p_R(t) = (-log θ_R)'(t) = -θ_R'(t) / θ_R(t)`. -/
def pR_true (t : ℝ) : ℝ :=
  -deriv thetaR t / thetaR t

/-- Logarithmic slope `p₀(t) = Φ₀'(t) = 20t - L'(t)` of the Gaussian-cosh countermodel. -/
def p0 (b t : ℝ) : ℝ :=
  deriv (Phi b 0) t

theorem p0_eq (b t : ℝ) : p0 b t = 20 * t - logTerm1 b t := by
  unfold p0
  rw [deriv_Phi_eq]
  ring

theorem p0_bounds {b t : ℝ} (ht : 0 ≤ t) :
    19 * t ≤ p0 b t ∧ p0 b t ≤ 20 * t := by
  rw [p0_eq]
  have hL := logTerm1_bounds b t ht
  constructor <;> linarith

theorem p0_pos {b t : ℝ} (ht : 0 < t) : 0 < p0 b t := by
  linarith [(p0_bounds (b := b) ht.le).1]

theorem hasDerivAt_p0 (b t : ℝ) : HasDerivAt (p0 b) (20 - logTerm2 b t) t := by
  have heq : p0 b = fun u => 20 * u - logTerm1 b u := funext (p0_eq b)
  rw [heq]
  have h1 : HasDerivAt (fun u : ℝ => 20 * u) 20 t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (20 : ℝ)
  exact h1.sub (hasDerivAt_logTerm1 b t)

theorem deriv_p0_eq (b t : ℝ) : deriv (p0 b) t = 20 - logTerm2 b t :=
  (hasDerivAt_p0 b t).deriv

theorem deriv_p0_bounds (b t : ℝ) : 19 ≤ deriv (p0 b) t ∧ deriv (p0 b) t ≤ 20 := by
  rw [deriv_p0_eq]
  have h := logTerm2_bounds b t
  constructor <;> linarith

theorem hasDerivAt_deriv_p0 (b t : ℝ) : HasDerivAt (deriv (p0 b)) (-logTerm3 b t) t := by
  have heq : deriv (p0 b) = fun u => 20 - logTerm2 b u := funext (deriv_p0_eq b)
  rw [heq]
  convert (hasDerivAt_const t (20 : ℝ)).sub (hasDerivAt_logTerm2 b t) using 1
  ring

/-- Uniform bound `|L'''(t)| ≤ 6` for ALL `t ∈ ℝ` (strengthening `4|t|` at large `t`). -/
theorem logTerm3_abs_le_six (b t : ℝ) : |logTerm3 b t| ≤ 6 := by
  set c := cParam b
  have hc0 : 0 < c := cParam_pos b
  have hu : 0 < 1 + c * Real.cosh t := denom_pos b t
  have hsh_abs : |c * Real.sinh t| ≤ c * Real.cosh t := by
    rw [abs_mul, abs_of_pos hc0]
    exact mul_le_mul_of_nonneg_left (by
      rw [abs_le]
      have h1 : Real.cosh t + Real.sinh t = Real.exp t := Real.cosh_add_sinh t
      have h2 : Real.cosh t - Real.sinh t = Real.exp (-t) := Real.cosh_sub_sinh t
      exact ⟨by linarith [Real.exp_pos t], by linarith [Real.exp_pos (-t)]⟩) hc0.le
  have hch_lt_u : c * Real.cosh t < 1 + c * Real.cosh t := by linarith
  have hch_nn : 0 ≤ c * Real.cosh t := mul_nonneg hc0.le (Real.cosh_pos t).le
  have hsh_lt_u : |c * Real.sinh t| ≤ 1 + c * Real.cosh t := by linarith
  have hnum_eq : logTerm3 b t =
      (c * Real.sinh t) * ((1 + c * Real.cosh t) ^ 2 - 3 * (c * Real.cosh t) * (1 + c * Real.cosh t) +
        2 * (c * Real.sinh t) ^ 2) / (1 + c * Real.cosh t) ^ 3 := by
    unfold logTerm3
    change -c * (2 * c ^ 2 + c * Real.cosh t - 1) * Real.sinh t / (1 + c * Real.cosh t) ^ 3 = _
    congr 1
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    linear_combination 2 * c ^ 3 * Real.sinh t * hcs
  rw [hnum_eq, abs_div, abs_of_pos (pow_pos hu 3), abs_mul]
  rw [div_le_iff₀ (pow_pos hu 3)]
  have hbr : |(1 + c * Real.cosh t) ^ 2 - 3 * (c * Real.cosh t) * (1 + c * Real.cosh t) +
      2 * (c * Real.sinh t) ^ 2| ≤ 6 * (1 + c * Real.cosh t) ^ 2 := by
    have hsq1 : (c * Real.sinh t) ^ 2 ≤ (1 + c * Real.cosh t) ^ 2 := by
      rw [← sq_abs (c * Real.sinh t)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsh_lt_u 2
    have h1 : |(1 + c * Real.cosh t) ^ 2| = (1 + c * Real.cosh t) ^ 2 := abs_of_nonneg (sq_nonneg _)
    have h2 : |3 * (c * Real.cosh t) * (1 + c * Real.cosh t)| ≤ 3 * (1 + c * Real.cosh t) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    have h3 : |2 * (c * Real.sinh t) ^ 2| ≤ 2 * (1 + c * Real.cosh t) ^ 2 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    calc |(1 + c * Real.cosh t) ^ 2 - 3 * (c * Real.cosh t) * (1 + c * Real.cosh t) +
            2 * (c * Real.sinh t) ^ 2|
        ≤ |(1 + c * Real.cosh t) ^ 2 - 3 * (c * Real.cosh t) * (1 + c * Real.cosh t)| +
            |2 * (c * Real.sinh t) ^ 2| := abs_add_le _ _
      _ ≤ |(1 + c * Real.cosh t) ^ 2| + |3 * (c * Real.cosh t) * (1 + c * Real.cosh t)| +
            |2 * (c * Real.sinh t) ^ 2| := by linarith [abs_sub ((1 + c * Real.cosh t) ^ 2) (3 * (c * Real.cosh t) * (1 + c * Real.cosh t))]
      _ ≤ 6 * (1 + c * Real.cosh t) ^ 2 := by linarith
  calc |c * Real.sinh t| *
          |(1 + c * Real.cosh t) ^ 2 - 3 * (c * Real.cosh t) * (1 + c * Real.cosh t) +
            2 * (c * Real.sinh t) ^ 2|
      ≤ (1 + c * Real.cosh t) * (6 * (1 + c * Real.cosh t) ^ 2) :=
        mul_le_mul hsh_lt_u hbr (abs_nonneg _) hu.le
    _ = 6 * (1 + c * Real.cosh t) ^ 3 := by ring

theorem p0_deriv2_abs_le_six (b t : ℝ) : |deriv (deriv (p0 b)) t| ≤ 6 := by
  rw [(hasDerivAt_deriv_p0 b t).deriv, abs_neg]
  exact logTerm3_abs_le_six b t

theorem p0_contDiff (b : ℝ) : ContDiff ℝ ⊤ (p0 b) := by
  have heq : p0 b = fun u => 20 * u - cParam b * Real.sinh u / (1 + cParam b * Real.cosh u) := by
    ext u; rw [p0_eq]; rfl
  rw [heq]
  exact (contDiff_const.mul contDiff_id).sub
    ((contDiff_const.mul Real.contDiff_sinh).div
      (contDiff_const.add (contDiff_const.mul Real.contDiff_cosh))
      (fun u => (denom_pos b u).ne'))

/-! ### Exact Tail Factor `hTheta` and Bounds -/

theorem hTailTerm_nonneg {t : ℝ} (ht : 0 ≤ t) (k : ℕ) : 0 ≤ hTailTerm t k := by
  unfold hTailTerm
  dsimp only
  have hm : (2 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
  have he : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) (Real.exp_nonneg _)

/-- Elementary bound `u^p * exp(-u) ≤ (p! : ℝ)` for `u ≥ 0`. -/
theorem pow_mul_exp_neg_le_factorial (p : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ p * Real.exp (-u) ≤ ((p.factorial : ℕ) : ℝ) := by
  have h := Real.pow_div_factorial_le_exp u hu p
  have hf : (0 : ℝ) < (p.factorial : ℕ) := by exact_mod_cast Nat.factorial_pos p
  rw [div_le_iff₀ hf] at h
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
  linarith

/-- Uniform exponential-tail bound: for `t ≥ 0`, `m ≥ 2`, `j ≤ 3`,
`m^(2j+4) * exp(2t * j) * exp(-π*(m²-1)*exp(2t)) ≤ C * exp(-2t) * exp(-k)`. -/
theorem tail_geom_bound {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    let m : ℝ := ((k + 2 : ℕ) : ℝ)
    let E : ℝ := Real.exp (2 * t)
    m ^ 10 * E ^ 4 * Real.exp (-Real.pi * (m ^ 2 - 1) * E) ≤
      (40320 : ℝ) * Real.exp (-2 * t) * Real.exp (-k) := by
  intro m E
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hE_pos : 0 < E := Real.exp_pos _
  have hm2 : 2 ≤ m := by dsimp only [m]; exact_mod_cast (show 2 ≤ k + 2 by omega)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hE_bd : E ^ 5 * Real.exp (-5 * E) ≤ 1 := by
    have h := pow_mul_exp_neg_le_factorial 5 (by linarith : 0 ≤ 5 * E)
    have hf : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
    rw [show (5 * E) ^ 5 = 3125 * E ^ 5 by ring, show -(5 * E) = -5 * E by ring, hf] at h
    have hpos : 0 < E ^ 5 * Real.exp (-5 * E) := by positivity
    linarith
  have hexp_split2 : Real.exp (-Real.pi * (m ^ 2 - 1) * E) ≤
      Real.exp (-2 * m) * Real.exp (-k) * Real.exp (-5 * E) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hpi3 : 3 * (m ^ 2 - 1) ≤ Real.pi * (m ^ 2 - 1) :=
      mul_le_mul_of_nonneg_right hpi.le (by nlinarith)
    have hcore : 2 * m + (k : ℝ) + 5 * E ≤ Real.pi * (m ^ 2 - 1) * E := by
      have hk_eq : (k : ℝ) = m - 2 := by dsimp only [m]; push_cast; ring
      rw [hk_eq]
      have h1 : 3 * (m ^ 2 - 1) * E ≤ Real.pi * (m ^ 2 - 1) * E :=
        mul_le_mul_of_nonneg_right hpi3 hE_pos.le
      have h2 : 3 * m - 2 ≤ (3 * m ^ 2 - 8) * E := by
        have hlin : 3 * m - 2 ≤ 3 * m ^ 2 - 8 := by nlinarith
        have hmul : (3 * m ^ 2 - 8) * 1 ≤ (3 * m ^ 2 - 8) * E :=
          mul_le_mul_of_nonneg_left hE1 (by nlinarith)
        linarith
      linarith
    linarith
  have hm2_bd : m ^ 10 * Real.exp (-2 * m) ≤ 40320 := by
    have h := pow_mul_exp_neg_le_factorial 10 (by linarith : 0 ≤ 2 * m)
    have hf : ((10 : ℕ).factorial : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [show (2 * m) ^ 10 = 1024 * m ^ 10 by ring, show -(2 * m) = -2 * m by ring, hf] at h
    linarith
  have hE_inv : E ^ 4 * Real.exp (-5 * E) ≤ Real.exp (-2 * t) := by
    have hrew : Real.exp (-2 * t) = E⁻¹ := by
      dsimp only [E]; rw [show -2 * t = -(2 * t) by ring, Real.exp_neg]
    rw [hrew, ← mul_le_mul_iff_right₀ hE_pos, mul_inv_cancel₀ hE_pos.ne']
    linarith [show (E ^ 4 * Real.exp (-5 * E)) * E = E ^ 5 * Real.exp (-5 * E) by ring]
  calc m ^ 10 * E ^ 4 * Real.exp (-Real.pi * (m ^ 2 - 1) * E)
      ≤ m ^ 10 * E ^ 4 * (Real.exp (-2 * m) * Real.exp (-k) * Real.exp (-5 * E)) :=
        mul_le_mul_of_nonneg_left hexp_split2 (by positivity)
    _ = (m ^ 10 * Real.exp (-2 * m)) * (E ^ 4 * Real.exp (-5 * E)) * Real.exp (-k) := by ring
    _ ≤ 40320 * Real.exp (-2 * t) * Real.exp (-k) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hm2_bd hE_inv (by positivity) (by norm_num)) (Real.exp_nonneg _)

/-- Helper bound: `m^p * E^q ≤ m^10 * E^4` for `m ≥ 2`, `E ≥ 1`, `p ≤ 10`, `q ≤ 4`. -/
theorem pow_le_m10_E4 {m E : ℝ} (hm : 2 ≤ m) (hE : 1 ≤ E) {p q : ℕ} (hp : p ≤ 10) (hq : q ≤ 4) :
    m ^ p * E ^ q ≤ m ^ 10 * E ^ 4 :=
  mul_le_mul (pow_le_pow_right₀ (by linarith) hp) (pow_le_pow_right₀ hE hq) (by positivity) (by positivity)

theorem hTailTerm_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    hTailTerm t k ≤ (322560 : ℝ) * Real.exp (-2 * t) * Real.exp (-k) := by
  unfold hTailTerm
  dsimp only
  set m : ℝ := ((k + 2 : ℕ) : ℝ)
  set E : ℝ := Real.exp (2 * t)
  have hm2 : 2 ≤ m := by dsimp only [m]; exact_mod_cast (show 2 ≤ k + 2 by omega)
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hfac : m ^ 2 * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) ≤ 8 * m ^ 10 * E ^ 4 := by
    have h1 : 2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t) ≤ 8 * m ^ 2 := by
      have : 0 ≤ 3 * Real.exp (-2 * t) := by positivity
      nlinarith [sq_nonneg m]
    have h2 : m ^ 2 * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) ≤ 8 * m ^ 4 := by
      nlinarith [sq_nonneg m]
    have h3 : m ^ 4 * E ^ 0 ≤ m ^ 10 * E ^ 4 := pow_le_m10_E4 hm2 hE1 (by norm_num) (by norm_num)
    simp only [pow_zero, mul_one] at h3
    linarith
  have ht := tail_geom_bound ht k
  calc m ^ 2 * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) *
          Real.exp (-Real.pi * (m ^ 2 - 1) * E)
      ≤ (8 * m ^ 10 * E ^ 4) * Real.exp (-Real.pi * (m ^ 2 - 1) * E) :=
        mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _)
    _ = 8 * (m ^ 10 * E ^ 4 * Real.exp (-Real.pi * (m ^ 2 - 1) * E)) := by ring
    _ ≤ 8 * (40320 * Real.exp (-2 * t) * Real.exp (-k)) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = 322560 * Real.exp (-2 * t) * Real.exp (-k) := by ring

theorem hTail_summable {t : ℝ} (ht : 0 ≤ t) : Summable (hTailTerm t) := by
  have hr_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (hTailTerm_nonneg ht) (hTailTerm_le ht) ?_
  refine ((summable_geometric_of_lt_one (Real.exp_nonneg (-1)) hr_lt).mul_left
    (322560 * Real.exp (-2 * t))).congr fun k => ?_
  rw [← Real.exp_nat_mul]; congr 2; ring

theorem hTail_sum_le {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : ℕ, hTailTerm t k ≤ 645120 * Real.exp (-2 * t) := by
  let r := Real.exp (-1)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : ∑' k : ℕ, r ^ k ≤ 2 := by
    rw [tsum_geometric_of_lt_one (Real.exp_nonneg (-1)) hr_lt]
    have hre : r ≤ 1 / 2 := by
      dsimp only [r]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hmaj : Summable (fun k : ℕ => 322560 * Real.exp (-2 * t) * r ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg (-1)) hr_lt).mul_left _
  have hle : ∀ k : ℕ, hTailTerm t k ≤ 322560 * Real.exp (-2 * t) * r ^ k := fun k => by
    have h := hTailTerm_le ht k
    have hg : Real.exp (-k) = r ^ k := by dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    rwa [hg] at h
  calc ∑' k : ℕ, hTailTerm t k
      ≤ ∑' k : ℕ, 322560 * Real.exp (-2 * t) * r ^ k := (hTail_summable ht).tsum_le_tsum hle hmaj
    _ = 322560 * Real.exp (-2 * t) * ∑' k : ℕ, r ^ k := tsum_mul_left
    _ ≤ 322560 * Real.exp (-2 * t) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 645120 * Real.exp (-2 * t) := by ring

/-- Exact factorization `θ_R(t) = π * exp(9t/2 - π exp(2t)) * hTheta t` for `t ≥ 0`. -/
theorem thetaR_eq_factor {t : ℝ} (ht : 0 ≤ t) :
    thetaR t = Real.pi * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) * hTheta t := by
  unfold thetaR hTheta
  have hsum := thetaR_summable ht
  rw [hsum.tsum_eq_zero_add]
  have he : Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) =
      Real.exp (9 * t / 2) * Real.exp (-Real.pi * Real.exp (2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he, ← mul_assoc Real.pi (Real.exp (9 * t / 2)), mul_assoc (Real.pi * Real.exp (9 * t / 2))]
  congr 1
  rw [mul_add]
  congr 1
  · simp only [zero_add, Nat.cast_one, one_pow, one_mul, mul_one]; ring
  · rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    unfold hTailTerm
    dsimp only
    rw [show ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) by push_cast; ring]
    calc ((k + 2 : ℕ) : ℝ) ^ 2 * (2 * Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
            Real.exp (-Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t))
        = ((k + 2 : ℕ) : ℝ) ^ 2 * (2 * Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
            (Real.exp (-Real.pi * Real.exp (2 * t)) *
              Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * Real.exp (2 * t))) := by
          rw [← Real.exp_add]; congr 2; ring
      _ = Real.exp (-Real.pi * Real.exp (2 * t)) *
            (((k + 2 : ℕ) : ℝ) ^ 2 * (2 * Real.pi * ((k + 2 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
              Real.exp (-Real.pi * (((k + 2 : ℕ) : ℝ) ^ 2 - 1) * Real.exp (2 * t))) := by ring

/-- Strict lower bound `hTheta t ≥ 3` for all `t ≥ 0`. -/
theorem hTheta_ge_three {t : ℝ} (ht : 0 ≤ t) : 3 ≤ hTheta t := by
  unfold hTheta
  have he : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hnn : 0 ≤ ∑' k : ℕ, hTailTerm t k := tsum_nonneg (hTailTerm_nonneg ht)
  linarith

theorem thetaR_pos {t : ℝ} (ht : 0 ≤ t) : 0 < thetaR t := by
  rw [thetaR_eq_factor ht]
  have := hTheta_ge_three ht
  exact mul_pos (mul_pos Real.pi_pos (Real.exp_pos _)) (by linarith)

/-! ### Real-Analyticity & `C^∞` Smoothness of `thetaR` and `hTheta` via Complex Holomorphy -/

/-- Complexified theta term on the horizontal strip `|Im z| < 1/4`. -/
def hTailTermC (z : ℂ) (k : ℕ) : ℂ :=
  let m : ℂ := ((k + 2 : ℕ) : ℂ)
  m ^ 2 * (2 * (Real.pi : ℂ) * m ^ 2 - 3 * Complex.exp (-2 * z)) *
    Complex.exp (-(Real.pi : ℂ) * (m ^ 2 - 1) * Complex.exp (2 * z))

/-- `hTail` extends holomorphically to `{z : ℂ | |z.im| < 1/4}`. -/
theorem hTail_analyticOnNhd_strip :
    AnalyticOnNhd ℂ (fun z : ℂ => ∑' k : ℕ, hTailTermC z k) {z : ℂ | |z.im| < 1 / 4} := by
  let S : Set ℂ := {z : ℂ | |z.im| < 1 / 4}
  have hS_open : IsOpen S := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  refine DifferentiableOn.analyticOnNhd ?_ hS_open
  intro z0 hz0
  let A := z0.re - 1
  let U : Set ℂ := {z : ℂ | A < z.re ∧ |z.im| < 1 / 4}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hz0U : z0 ∈ U := ⟨by dsimp only [A]; linarith, hz0⟩
  have hdiff_k : ∀ k : ℕ, DifferentiableOn ℂ (fun z => hTailTermC z k) U := by
    intro k; unfold hTailTermC; dsimp only; fun_prop
  let c0 : ℝ := Real.pi * Real.exp (2 * A) / 2
  have hc0_pos : 0 < c0 := by dsimp only [c0]; positivity
  let M : ℝ := 12 * (1 + Real.exp (-2 * A))
  let u : ℕ → ℝ := fun k =>
    let m : ℝ := ((k + 2 : ℕ) : ℝ)
    M * m ^ 4 * Real.exp (-c0 * (m ^ 2 - 1))
  have hu : Summable u := by
    let r : ℝ := Real.exp (-c0)
    have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    let C4 : ℝ := (24 : ℝ) / (c0 / 2) ^ 4
    refine Summable.of_nonneg_of_le (fun k => by dsimp only [u]; positivity) (fun k => ?_)
      ((summable_geometric_of_lt_one (Real.exp_nonneg (-c0)) hr_lt).mul_left (M * C4))
    dsimp only [u]
    set m : ℝ := ((k + 2 : ℕ) : ℝ)
    have hm2 : 2 ≤ m := by dsimp only [m]; exact_mod_cast (show 2 ≤ k + 2 by omega)
    have hsplit : Real.exp (-c0 * (m ^ 2 - 1)) ≤ Real.exp (-(c0 / 2) * m) * Real.exp (-c0 * k) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hmk : (k : ℝ) ≤ m - 2 := by dsimp only [m]; push_cast; linarith
      have : m / 2 + k ≤ m ^ 2 - 1 := by nlinarith
      nlinarith
    have hpow : m ^ 4 * Real.exp (-(c0 / 2) * m) ≤ C4 := by
      have h := pow_mul_exp_neg_le_factorial 4 (by positivity : 0 ≤ (c0 / 2) * m)
      have hf : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [mul_pow, show -(c0 / 2 * m) = -(c0 / 2) * m by ring, hf] at h
      dsimp only [C4]
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hg : Real.exp (-c0 * k) = r ^ k := by dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    calc M * m ^ 4 * Real.exp (-c0 * (m ^ 2 - 1))
        ≤ M * m ^ 4 * (Real.exp (-(c0 / 2) * m) * Real.exp (-c0 * k)) :=
          mul_le_mul_of_nonneg_left hsplit (by positivity)
      _ = M * (m ^ 4 * Real.exp (-(c0 / 2) * m)) * r ^ k := by rw [hg]; ring
      _ ≤ M * C4 * r ^ k := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
  have hle : ∀ (k : ℕ) (z : ℂ), z ∈ U → ‖hTailTermC z k‖ ≤ u k := by
    intro k z hz
    unfold hTailTermC u; dsimp only
    set m : ℝ := ((k + 2 : ℕ) : ℝ)
    have hm2 : 2 ≤ m := by dsimp only [m]; exact_mod_cast (show 2 ≤ k + 2 by omega)
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (2 * z.im) := by
      have h1 : |2 * z.im| ≤ 1 / 2 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hz.2]
      have h2 := Real.one_sub_sq_div_two_le_cos (x := 2 * z.im)
      have hsq : (2 * z.im) ^ 2 ≤ 1 / 4 := by
        rw [← sq_abs (2 * z.im)]; nlinarith [abs_nonneg (2 * z.im)]
      linarith
    have hre_e2 : Real.exp (2 * A) / 2 ≤ (Complex.exp (2 * z)).re := by
      rw [Complex.exp_re]
      simp only [show (2 * z).re = 2 * z.re by simp [Complex.mul_re],
        show (2 * z).im = 2 * z.im by simp [Complex.mul_im]]
      have hE : Real.exp (2 * A) ≤ Real.exp (2 * z.re) := Real.exp_le_exp.mpr (by linarith [hz.1])
      nlinarith [Real.exp_pos (2 * A)]
    have hnorm_exp : ‖Complex.exp (-(Real.pi : ℂ) * (((k + 2 : ℕ) : ℂ) ^ 2 - 1) * Complex.exp (2 * z))‖ ≤
        Real.exp (-c0 * (m ^ 2 - 1)) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hcast : (-(Real.pi : ℂ) * (((k + 2 : ℕ) : ℂ) ^ 2 - 1) * Complex.exp (2 * z)).re =
          -Real.pi * (m ^ 2 - 1) * (Complex.exp (2 * z)).re := by
        have : (-(Real.pi : ℂ) * (((k + 2 : ℕ) : ℂ) ^ 2 - 1)) =
            ((-Real.pi * (m ^ 2 - 1) : ℝ) : ℂ) := by dsimp only [m]; push_cast; ring
        rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hcast]
      have hm1 : 0 ≤ m ^ 2 - 1 := by nlinarith
      have hmul : Real.pi * (m ^ 2 - 1) * (Real.exp (2 * A) / 2) ≤
          Real.pi * (m ^ 2 - 1) * (Complex.exp (2 * z)).re :=
        mul_le_mul_of_nonneg_left hre_e2 (mul_nonneg Real.pi_pos.le hm1)
      dsimp only [c0]; linarith
    have hnorm_m2 : ‖((k + 2 : ℕ) : ℂ) ^ 2‖ = m ^ 2 := by
      rw [norm_pow, Complex.norm_natCast]
    have hnorm_lin : ‖2 * (Real.pi : ℂ) * ((k + 2 : ℕ) : ℂ) ^ 2 - 3 * Complex.exp (-2 * z)‖ ≤
        M * m ^ 2 := by
      have h1 : ‖2 * (Real.pi : ℂ) * ((k + 2 : ℕ) : ℂ) ^ 2‖ ≤ 8 * m ^ 2 := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le,
          norm_pow, Complex.norm_natCast]
        nlinarith [Real.pi_lt_four, sq_nonneg m]
      have h2 : ‖3 * Complex.exp (-2 * z)‖ ≤ 3 * Real.exp (-2 * A) := by
        rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        simp [Complex.mul_re]; linarith [hz.1]
      have hm1 : (1 : ℝ) ≤ m ^ 2 := by nlinarith
      calc _ ≤ ‖2 * (Real.pi : ℂ) * ((k + 2 : ℕ) : ℂ) ^ 2‖ + ‖3 * Complex.exp (-2 * z)‖ := norm_sub_le _ _
        _ ≤ 8 * m ^ 2 + 3 * Real.exp (-2 * A) := by linarith
        _ ≤ M * m ^ 2 := by dsimp only [M]; nlinarith [Real.exp_pos (-2 * A)]
    rw [norm_mul, norm_mul, hnorm_m2]
    calc m ^ 2 * ‖2 * (Real.pi : ℂ) * ((k + 2 : ℕ) : ℂ) ^ 2 - 3 * Complex.exp (-2 * z)‖ *
            ‖Complex.exp (-(Real.pi : ℂ) * (((k + 2 : ℕ) : ℂ) ^ 2 - 1) * Complex.exp (2 * z))‖
        ≤ m ^ 2 * (M * m ^ 2) * Real.exp (-c0 * (m ^ 2 - 1)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hnorm_lin (sq_nonneg m)) hnorm_exp (norm_nonneg _) (by positivity)
      _ = M * m ^ 4 * Real.exp (-c0 * (m ^ 2 - 1)) := by ring
  exact (differentiableOn_tsum_of_summable_norm hu hdiff_k hU_open hle).differentiableAt
    (hU_open.mem_nhds hz0U) |>.differentiableWithinAt

theorem hTail_real_analytic (t : ℝ) : AnalyticAt ℝ (fun u : ℝ => ∑' k : ℕ, hTailTerm u k) t := by
  have ha : AnalyticAt ℂ (fun z : ℂ => ∑' k : ℕ, hTailTermC z k) (t : ℂ) :=
    hTail_analyticOnNhd_strip (t : ℂ) (by simp)
  have hcomp : AnalyticAt ℝ (fun u : ℝ => (∑' k : ℕ, hTailTermC (u : ℂ) k).re) t :=
    Complex.reCLM.analyticAt _ |>.comp (ha.restrictScalars.comp (Complex.ofRealCLM.analyticAt t))
  have heq : (fun u : ℝ => (∑' k : ℕ, hTailTermC (u : ℂ) k).re) = fun u : ℝ => ∑' k : ℕ, hTailTerm u k := by
    ext u
    have hcast : (fun k : ℕ => hTailTermC (u : ℂ) k) = fun k : ℕ => ((hTailTerm u k : ℝ) : ℂ) := by
      ext k; unfold hTailTermC hTailTerm; dsimp only
      push_cast; simp
    rw [hcast, ← Complex.ofReal_tsum, Complex.ofReal_re]
  rwa [heq] at hcomp

theorem hTheta_analyticAt (t : ℝ) : AnalyticAt ℝ hTheta t := by
  unfold hTheta
  exact (analyticAt_const.sub (analyticAt_const.mul
    (analyticAt_rexp.comp (analyticAt_const.mul analyticAt_id)))).add (hTail_real_analytic t)

theorem hTheta_contDiff : ContDiff ℝ ⊤ hTheta :=
  contDiff_iff_contDiffAt.mpr fun t => (hTheta_analyticAt t).contDiffAt

theorem thetaR_contDiffOn_Ioi : ContDiffOn ℝ ⊤ thetaR (Ioi (0 : ℝ)) := by
  have hform : ContDiff ℝ ⊤ (fun t : ℝ => Real.pi * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) * hTheta t) := by
    exact (contDiff_const.mul (ContDiff.exp
      (((contDiff_const.mul contDiff_id).div_const 2).sub
        (contDiff_const.mul (ContDiff.exp (contDiff_const.mul contDiff_id)))))).mul hTheta_contDiff
  exact hform.contDiffOn.congr fun t ht => thetaR_eq_factor (le_of_lt ht)

theorem thetaR_contDiffAt {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ⊤ thetaR t :=
  thetaR_contDiffOn_Ioi.contDiffAt (isOpen_Ioi.mem_nhds ht)

/-! ### Explicit Term-by-Term `O(exp(-2t))` Bounds on `h'`, `h''`, `h'''` -/

/-- Exact 1st, 2nd, 3rd derivatives of `hTailTerm · k` at `t`. -/
def hTailTerm1 (t : ℝ) (k : ℕ) : ℝ :=
  let m : ℝ := ((k + 2 : ℕ) : ℝ)
  let E : ℝ := Real.exp (2 * t)
  let c : ℝ := Real.pi * (m ^ 2 - 1)
  let f : ℝ := 2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)
  m ^ 2 * (6 * Real.exp (-2 * t) - 2 * c * E * f) * Real.exp (-c * E)

def hTailTerm2 (t : ℝ) (k : ℕ) : ℝ :=
  let m : ℝ := ((k + 2 : ℕ) : ℝ)
  let E : ℝ := Real.exp (2 * t)
  let c : ℝ := Real.pi * (m ^ 2 - 1)
  let f : ℝ := 2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)
  m ^ 2 * (-12 * Real.exp (-2 * t) - 24 * c * E * Real.exp (-2 * t) +
    (4 * c ^ 2 * E ^ 2 - 4 * c * E) * f) * Real.exp (-c * E)

def hTailTerm3 (t : ℝ) (k : ℕ) : ℝ :=
  let m : ℝ := ((k + 2 : ℕ) : ℝ)
  let E : ℝ := Real.exp (2 * t)
  let c : ℝ := Real.pi * (m ^ 2 - 1)
  let f : ℝ := 2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)
  m ^ 2 * (24 * Real.exp (-2 * t) + 72 * c * E * Real.exp (-2 * t) +
    18 * (4 * c ^ 2 * E ^ 2 - 4 * c * E) * Real.exp (-2 * t) +
    (-8 * c ^ 3 * E ^ 3 + 24 * c ^ 2 * E ^ 2 - 8 * c * E) * f) * Real.exp (-c * E)

theorem hasDerivAt_hTailTerm (t : ℝ) (k : ℕ) :
    HasDerivAt (fun u : ℝ => hTailTerm u k) (hTailTerm1 t k) t := by
  unfold hTailTerm hTailTerm1; dsimp only
  set m : ℝ := ((k + 2 : ℕ) : ℝ)
  set c : ℝ := Real.pi * (m ^ 2 - 1)
  have hEm : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (-2 * t))] using
      ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hEp : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (2 * t))] using
      ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have hf : HasDerivAt (fun u : ℝ => 2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * u))
      (6 * Real.exp (-2 * t)) t := by
    convert (hasDerivAt_const t (2 * Real.pi * m ^ 2)).sub (hEm.const_mul 3) using 1; ring
  have hg : HasDerivAt (fun u : ℝ => Real.exp (-Real.pi * (m ^ 2 - 1) * Real.exp (2 * u)))
      (-2 * c * Real.exp (2 * t) * Real.exp (-c * Real.exp (2 * t))) t := by
    have h1 := (hEp.const_mul (-Real.pi * (m ^ 2 - 1))).exp
    exact h1.congr_deriv (by dsimp only [c]; ring)
  exact ((hf.const_mul (m ^ 2)).mul hg).congr_deriv (by dsimp only [c]; ring)

theorem hasDerivAt_hTailTerm1 (t : ℝ) (k : ℕ) :
    HasDerivAt (fun u : ℝ => hTailTerm1 u k) (hTailTerm2 t k) t := by
  unfold hTailTerm1 hTailTerm2; dsimp only
  set m : ℝ := ((k + 2 : ℕ) : ℝ)
  set c : ℝ := Real.pi * (m ^ 2 - 1)
  have hEm : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (-2 * t))] using
      ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hEp : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (2 * t))] using
      ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have hf : HasDerivAt (fun u : ℝ => 2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * u))
      (6 * Real.exp (-2 * t)) t := by
    convert (hasDerivAt_const t (2 * Real.pi * m ^ 2)).sub (hEm.const_mul 3) using 1; ring
  have hp : HasDerivAt (fun u : ℝ =>
      6 * Real.exp (-2 * u) - 2 * c * Real.exp (2 * u) * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * u)))
      (-12 * Real.exp (-2 * t) - 4 * c * Real.exp (2 * t) * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) -
        12 * c * Real.exp (2 * t) * Real.exp (-2 * t)) t := by
    convert (hEm.const_mul 6).sub ((hEp.const_mul (2 * c)).mul hf) using 1; ring
  have hg : HasDerivAt (fun u : ℝ => Real.exp (-c * Real.exp (2 * u)))
      (-2 * c * Real.exp (2 * t) * Real.exp (-c * Real.exp (2 * t))) t := by
    convert (hEp.const_mul (-c)).exp using 1; ring
  exact ((hp.const_mul (m ^ 2)).mul hg).congr_deriv (by dsimp only [c]; ring)

theorem hasDerivAt_hTailTerm2 (t : ℝ) (k : ℕ) :
    HasDerivAt (fun u : ℝ => hTailTerm2 u k) (hTailTerm3 t k) t := by
  unfold hTailTerm2 hTailTerm3; dsimp only
  set m : ℝ := ((k + 2 : ℕ) : ℝ)
  set c : ℝ := Real.pi * (m ^ 2 - 1)
  have hEm : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (-2 * t))] using
      ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hEp : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (2 * t))] using
      ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have hEp2 : HasDerivAt (fun u : ℝ => Real.exp (2 * u) ^ 2) (4 * Real.exp (2 * t) ^ 2) t := by
    convert hEp.pow 2 using 1; ring
  have hf : HasDerivAt (fun u : ℝ => 2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * u))
      (6 * Real.exp (-2 * t)) t := by
    convert (hasDerivAt_const t (2 * Real.pi * m ^ 2)).sub (hEm.const_mul 3) using 1; ring
  have hq : HasDerivAt (fun u : ℝ => 4 * c ^ 2 * Real.exp (2 * u) ^ 2 - 4 * c * Real.exp (2 * u))
      (16 * c ^ 2 * Real.exp (2 * t) ^ 2 - 8 * c * Real.exp (2 * t)) t := by
    convert (hEp2.const_mul (4 * c ^ 2)).sub (hEp.const_mul (4 * c)) using 1; ring
  have hp : HasDerivAt (fun u : ℝ =>
      -12 * Real.exp (-2 * u) - 24 * c * Real.exp (2 * u) * Real.exp (-2 * u) +
        (4 * c ^ 2 * Real.exp (2 * u) ^ 2 - 4 * c * Real.exp (2 * u)) *
          (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * u)))
      (24 * Real.exp (-2 * t) -
        (48 * c * Real.exp (2 * t) * Real.exp (-2 * t) - 48 * c * Real.exp (2 * t) * Real.exp (-2 * t)) +
        ((16 * c ^ 2 * Real.exp (2 * t) ^ 2 - 8 * c * Real.exp (2 * t)) *
          (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) +
        (4 * c ^ 2 * Real.exp (2 * t) ^ 2 - 4 * c * Real.exp (2 * t)) * (6 * Real.exp (-2 * t)))) t := by
    convert ((hEm.const_mul (-12)).sub ((hEp.const_mul (24 * c)).mul hEm)).add (hq.mul hf) using 1; ring
  have hg : HasDerivAt (fun u : ℝ => Real.exp (-c * Real.exp (2 * u)))
      (-2 * c * Real.exp (2 * t) * Real.exp (-c * Real.exp (2 * t))) t := by
    convert (hEp.const_mul (-c)).exp using 1; ring
  exact ((hp.const_mul (m ^ 2)).mul hg).congr_deriv (by dsimp only [c]; ring)

/-- Uniform bound on `|hTailTerm{1,2,3} t k|` for all `t ≥ 0` and `k : ℕ`. -/
theorem hTailTerm_derivs_abs_le {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    |hTailTerm1 t k| ≤ (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * t) * Real.exp (-k) ∧
    |hTailTerm2 t k| ≤ (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * t) * Real.exp (-k) ∧
    |hTailTerm3 t k| ≤ (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * t) * Real.exp (-k) := by
  set m : ℝ := ((k + 2 : ℕ) : ℝ)
  set E : ℝ := Real.exp (2 * t)
  set Em : ℝ := Real.exp (-2 * t)
  set c : ℝ := Real.pi * (m ^ 2 - 1)
  set f : ℝ := 2 * Real.pi * m ^ 2 - 3 * Em
  have hm2 : 2 ≤ m := by dsimp only [m]; exact_mod_cast (show 2 ≤ k + 2 by omega)
  have hm1 : 1 ≤ m := by linarith
  have hE1 : 1 ≤ E := Real.one_le_exp (by linarith)
  have hE0 : 0 ≤ E := by linarith
  have hEm_pos : 0 < Em := Real.exp_pos _
  have hEm1 : Em ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hc0 : 0 ≤ c := by dsimp only [c]; nlinarith
  have hc_le : c ≤ 4 * m ^ 2 := by dsimp only [c]; nlinarith
  have hf0 : 0 ≤ f := by dsimp only [f]; nlinarith
  have hf_le : f ≤ 8 * m ^ 2 := by dsimp only [f]; nlinarith
  have hcore := tail_geom_bound ht k
  have hc2 : c ^ 2 ≤ 16 * m ^ 4 := by
    calc c ^ 2 ≤ (4 * m ^ 2) ^ 2 := pow_le_pow_left₀ hc0 hc_le 2
      _ = 16 * m ^ 4 := by ring
  have hc3 : c ^ 3 ≤ 64 * m ^ 6 := by
    calc c ^ 3 ≤ (4 * m ^ 2) ^ 3 := pow_le_pow_left₀ hc0 hc_le 3
      _ = 64 * m ^ 6 := by ring
  have hcE : c * E ≤ 4 * m ^ 2 * E := mul_le_mul_of_nonneg_right hc_le hE0
  have hcf : c * E * f ≤ 32 * m ^ 4 * E := by
    calc c * E * f ≤ (4 * m ^ 2 * E) * (8 * m ^ 2) := mul_le_mul hcE hf_le hf0 (by positivity)
      _ = 32 * m ^ 4 * E := by ring
  have hcE_Em : c * E * Em ≤ 4 * m ^ 2 * E := by
    calc c * E * Em ≤ (4 * m ^ 2 * E) * 1 := mul_le_mul hcE hEm1 hEm_pos.le (by positivity)
      _ = 4 * m ^ 2 * E := by ring
  have hc2E2 : c ^ 2 * E ^ 2 ≤ 16 * m ^ 4 * E ^ 2 :=
    mul_le_mul_of_nonneg_right hc2 (sq_nonneg E)
  have hc3E3 : c ^ 3 * E ^ 3 ≤ 64 * m ^ 6 * E ^ 3 :=
    mul_le_mul_of_nonneg_right hc3 (pow_nonneg hE0 3)
  have p0 : 1 ≤ m ^ 8 * E ^ 4 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hm1) (one_le_pow₀ hE1)
  have p21 : m ^ 2 * E ≤ m ^ 8 * E ^ 4 := by
    simpa only [pow_one] using mul_le_mul (pow_le_pow_right₀ hm1 (by norm_num : 2 ≤ 8))
      (pow_le_pow_right₀ hE1 (by norm_num : 1 ≤ 4)) (by positivity) (by positivity)
  have p41 : m ^ 4 * E ≤ m ^ 8 * E ^ 4 := by
    simpa only [pow_one] using mul_le_mul (pow_le_pow_right₀ hm1 (by norm_num : 4 ≤ 8))
      (pow_le_pow_right₀ hE1 (by norm_num : 1 ≤ 4)) (by positivity) (by positivity)
  have p42 : m ^ 4 * E ^ 2 ≤ m ^ 8 * E ^ 4 :=
    mul_le_mul (pow_le_pow_right₀ hm1 (by norm_num : 4 ≤ 8))
      (pow_le_pow_right₀ hE1 (by norm_num : 2 ≤ 4)) (by positivity) (by positivity)
  have p62 : m ^ 6 * E ^ 2 ≤ m ^ 8 * E ^ 4 :=
    mul_le_mul (pow_le_pow_right₀ hm1 (by norm_num : 6 ≤ 8))
      (pow_le_pow_right₀ hE1 (by norm_num : 2 ≤ 4)) (by positivity) (by positivity)
  have p83 : m ^ 8 * E ^ 3 ≤ m ^ 8 * E ^ 4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hE1 (by norm_num : 3 ≤ 4)) (by positivity)
  have h1 : |m ^ 2 * (6 * Em - 2 * c * E * f)| ≤ 10000 * m ^ 10 * E ^ 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
    have ha : |6 * Em - 2 * c * E * f| ≤ 6 + 64 * m ^ 4 * E := by
      have s1 : |6 * Em| ≤ 6 := by rw [abs_of_pos (by positivity)]; linarith
      have s2 : |2 * c * E * f| ≤ 64 * m ^ 4 * E := by rw [abs_of_nonneg (by positivity)]; linarith
      linarith [abs_sub (6 * Em) (2 * c * E * f)]
    calc m ^ 2 * |6 * Em - 2 * c * E * f|
        ≤ m ^ 2 * (10000 * m ^ 8 * E ^ 4) :=
          mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg m)
      _ = 10000 * m ^ 10 * E ^ 4 := by ring
  have h2 : |m ^ 2 * (-12 * Em - 24 * c * E * Em + (4 * c ^ 2 * E ^ 2 - 4 * c * E) * f)| ≤
      10000 * m ^ 10 * E ^ 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
    have ha1 : |-12 * Em| ≤ 12 := by rw [abs_mul, abs_neg, abs_of_pos hEm_pos]; norm_num; linarith
    have ha2 : |24 * c * E * Em| ≤ 96 * m ^ 2 * E := by rw [abs_of_nonneg (by positivity)]; linarith
    have hq_bd : |4 * c ^ 2 * E ^ 2 - 4 * c * E| ≤ 64 * m ^ 4 * E ^ 2 + 16 * m ^ 2 * E := by
      have s1 : |4 * c ^ 2 * E ^ 2| ≤ 64 * m ^ 4 * E ^ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
      have s2 : |4 * c * E| ≤ 16 * m ^ 2 * E := by rw [abs_of_nonneg (by positivity)]; linarith
      linarith [abs_sub (4 * c ^ 2 * E ^ 2) (4 * c * E)]
    have ha3 : |(4 * c ^ 2 * E ^ 2 - 4 * c * E) * f| ≤ 512 * m ^ 6 * E ^ 2 + 128 * m ^ 4 * E := by
      rw [abs_mul, abs_of_nonneg hf0]
      calc |4 * c ^ 2 * E ^ 2 - 4 * c * E| * f
          ≤ (64 * m ^ 4 * E ^ 2 + 16 * m ^ 2 * E) * (8 * m ^ 2) :=
            mul_le_mul hq_bd hf_le hf0 (by positivity)
        _ = 512 * m ^ 6 * E ^ 2 + 128 * m ^ 4 * E := by ring
    have htri : |-12 * Em - 24 * c * E * Em + (4 * c ^ 2 * E ^ 2 - 4 * c * E) * f| ≤
        10000 * m ^ 8 * E ^ 4 := by
      have t1 := abs_add_le (-12 * Em - 24 * c * E * Em) ((4 * c ^ 2 * E ^ 2 - 4 * c * E) * f)
      have t2 := abs_sub (-12 * Em) (24 * c * E * Em)
      linarith
    calc m ^ 2 * |-12 * Em - 24 * c * E * Em + (4 * c ^ 2 * E ^ 2 - 4 * c * E) * f|
        ≤ m ^ 2 * (10000 * m ^ 8 * E ^ 4) := mul_le_mul_of_nonneg_left htri (sq_nonneg m)
      _ = 10000 * m ^ 10 * E ^ 4 := by ring
  have h3 : |m ^ 2 * (24 * Em + 72 * c * E * Em +
        18 * (4 * c ^ 2 * E ^ 2 - 4 * c * E) * Em +
        (-8 * c ^ 3 * E ^ 3 + 24 * c ^ 2 * E ^ 2 - 8 * c * E) * f)| ≤
      10000 * m ^ 10 * E ^ 4 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
    have ha1 : |24 * Em| ≤ 24 := by rw [abs_of_pos (by positivity)]; linarith
    have ha2 : |72 * c * E * Em| ≤ 288 * m ^ 2 * E := by rw [abs_of_nonneg (by positivity)]; linarith
    have hq_bd : |4 * c ^ 2 * E ^ 2 - 4 * c * E| ≤ 64 * m ^ 4 * E ^ 2 + 16 * m ^ 2 * E := by
      have s1 : |4 * c ^ 2 * E ^ 2| ≤ 64 * m ^ 4 * E ^ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
      have s2 : |4 * c * E| ≤ 16 * m ^ 2 * E := by rw [abs_of_nonneg (by positivity)]; linarith
      linarith [abs_sub (4 * c ^ 2 * E ^ 2) (4 * c * E)]
    have ha3 : |18 * (4 * c ^ 2 * E ^ 2 - 4 * c * E) * Em| ≤ 1152 * m ^ 4 * E ^ 2 + 288 * m ^ 2 * E := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 18), abs_of_pos hEm_pos]
      calc 18 * |4 * c ^ 2 * E ^ 2 - 4 * c * E| * Em
          ≤ 18 * (64 * m ^ 4 * E ^ 2 + 16 * m ^ 2 * E) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hq_bd (by norm_num)) hEm1 hEm_pos.le (by positivity)
        _ = 1152 * m ^ 4 * E ^ 2 + 288 * m ^ 2 * E := by ring
    have hc_bd : |-8 * c ^ 3 * E ^ 3 + 24 * c ^ 2 * E ^ 2 - 8 * c * E| ≤
        512 * m ^ 6 * E ^ 3 + 384 * m ^ 4 * E ^ 2 + 32 * m ^ 2 * E := by
      have s1 : |-8 * c ^ 3 * E ^ 3| ≤ 512 * m ^ 6 * E ^ 3 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 8),
          abs_of_nonneg (pow_nonneg hc0 3), abs_of_nonneg (pow_nonneg hE0 3)]
        linarith
      have s2 : |24 * c ^ 2 * E ^ 2| ≤ 384 * m ^ 4 * E ^ 2 := by rw [abs_of_nonneg (by positivity)]; linarith
      have s3 : |8 * c * E| ≤ 32 * m ^ 2 * E := by rw [abs_of_nonneg (by positivity)]; linarith
      linarith [abs_sub (-8 * c ^ 3 * E ^ 3 + 24 * c ^ 2 * E ^ 2) (8 * c * E),
        abs_add_le (-8 * c ^ 3 * E ^ 3) (24 * c ^ 2 * E ^ 2)]
    have ha4 : |(-8 * c ^ 3 * E ^ 3 + 24 * c ^ 2 * E ^ 2 - 8 * c * E) * f| ≤
        4096 * m ^ 8 * E ^ 3 + 3072 * m ^ 6 * E ^ 2 + 256 * m ^ 4 * E := by
      rw [abs_mul, abs_of_nonneg hf0]
      calc |-8 * c ^ 3 * E ^ 3 + 24 * c ^ 2 * E ^ 2 - 8 * c * E| * f
          ≤ (512 * m ^ 6 * E ^ 3 + 384 * m ^ 4 * E ^ 2 + 32 * m ^ 2 * E) * (8 * m ^ 2) :=
            mul_le_mul hc_bd hf_le hf0 (by positivity)
        _ = 4096 * m ^ 8 * E ^ 3 + 3072 * m ^ 6 * E ^ 2 + 256 * m ^ 4 * E := by ring
    have htri : |24 * Em + 72 * c * E * Em + 18 * (4 * c ^ 2 * E ^ 2 - 4 * c * E) * Em +
        (-8 * c ^ 3 * E ^ 3 + 24 * c ^ 2 * E ^ 2 - 8 * c * E) * f| ≤ 10000 * m ^ 8 * E ^ 4 := by
      have t1 := abs_add_le (24 * Em + 72 * c * E * Em + 18 * (4 * c ^ 2 * E ^ 2 - 4 * c * E) * Em)
        ((-8 * c ^ 3 * E ^ 3 + 24 * c ^ 2 * E ^ 2 - 8 * c * E) * f)
      have t2 := abs_add_le (24 * Em + 72 * c * E * Em) (18 * (4 * c ^ 2 * E ^ 2 - 4 * c * E) * Em)
      have t3 := abs_add_le (24 * Em) (72 * c * E * Em)
      linarith
    calc m ^ 2 * |24 * Em + 72 * c * E * Em + 18 * (4 * c ^ 2 * E ^ 2 - 4 * c * E) * Em +
          (-8 * c ^ 3 * E ^ 3 + 24 * c ^ 2 * E ^ 2 - 8 * c * E) * f|
        ≤ m ^ 2 * (10000 * m ^ 8 * E ^ 4) := mul_le_mul_of_nonneg_left htri (sq_nonneg m)
      _ = 10000 * m ^ 10 * E ^ 4 := by ring
  refine ⟨?_, ?_, ?_⟩
  · unfold hTailTerm1; dsimp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ (10000 * m ^ 10 * E ^ 4) * Real.exp (-c * E) := mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = 10000 * (m ^ 10 * E ^ 4 * Real.exp (-Real.pi * (m ^ 2 - 1) * E)) := by dsimp only [c]; ring_nf
      _ ≤ 10000 * (40320 * Real.exp (-2 * t) * Real.exp (-k)) := mul_le_mul_of_nonneg_left hcore (by norm_num)
      _ = _ := by ring
  · unfold hTailTerm2; dsimp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ (10000 * m ^ 10 * E ^ 4) * Real.exp (-c * E) := mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)
      _ = 10000 * (m ^ 10 * E ^ 4 * Real.exp (-Real.pi * (m ^ 2 - 1) * E)) := by dsimp only [c]; ring_nf
      _ ≤ 10000 * (40320 * Real.exp (-2 * t) * Real.exp (-k)) := mul_le_mul_of_nonneg_left hcore (by norm_num)
      _ = _ := by ring
  · unfold hTailTerm3; dsimp only
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc _ ≤ (10000 * m ^ 10 * E ^ 4) * Real.exp (-c * E) := mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
      _ = 10000 * (m ^ 10 * E ^ 4 * Real.exp (-Real.pi * (m ^ 2 - 1) * E)) := by dsimp only [c]; ring_nf
      _ ≤ 10000 * (40320 * Real.exp (-2 * t) * Real.exp (-k)) := mul_le_mul_of_nonneg_left hcore (by norm_num)
      _ = _ := by ring

/-- Helper: uniform geometric bound on `|hTail^(j) t| ≤ 10^9 * exp(-2t)` for `t > 0`. -/
def hTheta1 (t : ℝ) : ℝ := 6 * Real.exp (-2 * t) + ∑' k : ℕ, hTailTerm1 t k
def hTheta2 (t : ℝ) : ℝ := -12 * Real.exp (-2 * t) + ∑' k : ℕ, hTailTerm2 t k
def hTheta3 (t : ℝ) : ℝ := 24 * Real.exp (-2 * t) + ∑' k : ℕ, hTailTerm3 t k

private theorem tsum_deriv_bound {f : ℝ → ℕ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hle : ∀ k : ℕ, |f t k| ≤ (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * t) * Real.exp (-k)) :
    Summable (fun k => ‖f t k‖) ∧ |∑' k, f t k| ≤ (9 : ℝ) * (10 : ℝ) ^ (8 : ℕ) * Real.exp (-2 * t) := by
  have _ := ht
  let r := Real.exp (-1)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hmaj : Summable (fun k : ℕ => (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * t) * r ^ k) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg (-1)) hr_lt).mul_left _
  have hpt : ∀ k : ℕ, ‖f t k‖ ≤ (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * t) * r ^ k := fun k => by
    rw [Real.norm_eq_abs]
    have hg : Real.exp (-k) = r ^ k := by dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
    simpa only [hg] using hle k
  have hsn : Summable (fun k => ‖f t k‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt hmaj
  have hgeom : ∑' k : ℕ, r ^ k ≤ 2 := by
    rw [tsum_geometric_of_lt_one (Real.exp_nonneg (-1)) hr_lt]
    have hre : r ≤ 1 / 2 := by
      dsimp only [r]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  refine ⟨hsn, ?_⟩
  calc |∑' k, f t k| = ‖∑' k, f t k‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖f t k‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' k, (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * t) * r ^ k := hsn.tsum_le_tsum hpt hmaj
    _ = (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * t) * ∑' k, r ^ k := tsum_mul_left
    _ ≤ (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * t) * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ (9 : ℝ) * (10 : ℝ) ^ (8 : ℕ) * Real.exp (-2 * t) := by
        nlinarith [Real.exp_pos (-2 * t)]

private theorem hasDerivAt_tsum_tail {f f' : ℝ → ℕ → ℝ} {t : ℝ} (ht : 0 < t)
    (hd : ∀ u k, HasDerivAt (fun v => f v k) (f' u k) u)
    (hs0 : Summable (fun k => f t k))
    (hle : ∀ u, 0 ≤ u → ∀ k, |f' u k| ≤ (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * u) * Real.exp (-k)) :
    HasDerivAt (fun u => ∑' k, f u k) (∑' k, f' t k) t := by
  let r := Real.exp (-1)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  let u_bd : ℕ → ℝ := fun k => (10000 : ℝ) * (40320 : ℝ) * r ^ k
  have hu_sum : Summable u_bd := (summable_geometric_of_lt_one (Real.exp_nonneg (-1)) hr_lt).mul_left _
  refine hasDerivAt_tsum_of_isPreconnected (t := Ioi (0 : ℝ)) (g := fun k u => f u k)
    (g' := fun k u => f' u k) (u := u_bd) hu_sum isOpen_Ioi isPreconnected_Ioi
    (fun k u _ => hd u k) (fun k u hu => ?_) ht hs0 ht
  rw [Real.norm_eq_abs]
  have hg : Real.exp (-k) = r ^ k := by dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
  have he : Real.exp (-2 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [show 0 < u from hu])
  calc |f' u k| ≤ (10000 : ℝ) * (40320 : ℝ) * Real.exp (-2 * u) * Real.exp (-k) := hle u (le_of_lt hu) k
    _ ≤ (10000 : ℝ) * (40320 : ℝ) * 1 * r ^ k := by rw [hg]; gcongr
    _ = u_bd k := by dsimp only [u_bd]; ring

theorem hasDerivAt_hTheta {t : ℝ} (ht : 0 < t) : HasDerivAt hTheta (hTheta1 t) t := by
  unfold hTheta hTheta1
  have hEm : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (-2 * t))] using
      ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hlead : HasDerivAt (fun u : ℝ => 2 * Real.pi - 3 * Real.exp (-2 * u)) (6 * Real.exp (-2 * t)) t := by
    convert (hasDerivAt_const t (2 * Real.pi)).sub (hEm.const_mul 3) using 1; ring
  have htail := hasDerivAt_tsum_tail (f := hTailTerm) (f' := hTailTerm1) ht
    hasDerivAt_hTailTerm (hTail_summable ht.le) (fun u hu k => (hTailTerm_derivs_abs_le hu k).1)
  exact hlead.add htail

theorem hasDerivAt_hTheta1 {t : ℝ} (ht : 0 < t) : HasDerivAt hTheta1 (hTheta2 t) t := by
  unfold hTheta1 hTheta2
  have hEm : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (-2 * t))] using
      ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hlead : HasDerivAt (fun u : ℝ => 6 * Real.exp (-2 * u)) (-12 * Real.exp (-2 * t)) t := by
    convert hEm.const_mul 6 using 1; ring
  have hs0 : Summable (fun k => hTailTerm1 t k) :=
    (tsum_deriv_bound ht.le (fun k => (hTailTerm_derivs_abs_le ht.le k).1)).1.of_norm
  have htail := hasDerivAt_tsum_tail (f := hTailTerm1) (f' := hTailTerm2) ht
    hasDerivAt_hTailTerm1 hs0 (fun u hu k => (hTailTerm_derivs_abs_le hu k).2.1)
  exact hlead.add htail

theorem hasDerivAt_hTheta2 {t : ℝ} (ht : 0 < t) : HasDerivAt hTheta2 (hTheta3 t) t := by
  unfold hTheta2 hTheta3
  have hEm : HasDerivAt (fun u : ℝ => Real.exp (-2 * u)) (-2 * Real.exp (-2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (-2 * t))] using
      ((hasDerivAt_id t).const_mul (-2 : ℝ)).exp
  have hlead : HasDerivAt (fun u : ℝ => -12 * Real.exp (-2 * u)) (24 * Real.exp (-2 * t)) t := by
    convert hEm.const_mul (-12) using 1; ring
  have hs0 : Summable (fun k => hTailTerm2 t k) :=
    (tsum_deriv_bound ht.le (fun k => (hTailTerm_derivs_abs_le ht.le k).2.1)).1.of_norm
  have htail := hasDerivAt_tsum_tail (f := hTailTerm2) (f' := hTailTerm3) ht
    hasDerivAt_hTailTerm2 hs0 (fun u hu k => (hTailTerm_derivs_abs_le hu k).2.2)
  exact hlead.add htail

theorem hTheta_derivs_abs_le {t : ℝ} (ht : 0 ≤ t) :
    |hTheta1 t| ≤ (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) ∧
    |hTheta2 t| ≤ (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) ∧
    |hTheta3 t| ≤ (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) := by
  have b1 := (tsum_deriv_bound ht (fun k => (hTailTerm_derivs_abs_le ht k).1)).2
  have b2 := (tsum_deriv_bound ht (fun k => (hTailTerm_derivs_abs_le ht k).2.1)).2
  have b3 := (tsum_deriv_bound ht (fun k => (hTailTerm_derivs_abs_le ht k).2.2)).2
  have he : 0 < Real.exp (-2 * t) := Real.exp_pos _
  refine ⟨?_, ?_, ?_⟩
  · unfold hTheta1
    calc |6 * Real.exp (-2 * t) + ∑' k, hTailTerm1 t k|
        ≤ |6 * Real.exp (-2 * t)| + |∑' k, hTailTerm1 t k| := abs_add_le _ _
      _ ≤ 6 * Real.exp (-2 * t) + (9 : ℝ) * (10 : ℝ) ^ (8 : ℕ) * Real.exp (-2 * t) := by
          rw [abs_of_pos (by positivity)]; linarith
      _ ≤ (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) := by nlinarith
  · unfold hTheta2
    calc |-12 * Real.exp (-2 * t) + ∑' k, hTailTerm2 t k|
        ≤ |-12 * Real.exp (-2 * t)| + |∑' k, hTailTerm2 t k| := abs_add_le _ _
      _ ≤ 12 * Real.exp (-2 * t) + (9 : ℝ) * (10 : ℝ) ^ (8 : ℕ) * Real.exp (-2 * t) := by
          rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 12), abs_of_pos he]; linarith
      _ ≤ (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) := by nlinarith
  · unfold hTheta3
    calc |24 * Real.exp (-2 * t) + ∑' k, hTailTerm3 t k|
        ≤ |24 * Real.exp (-2 * t)| + |∑' k, hTailTerm3 t k| := abs_add_le _ _
      _ ≤ 24 * Real.exp (-2 * t) + (9 : ℝ) * (10 : ℝ) ^ (8 : ℕ) * Real.exp (-2 * t) := by
          rw [abs_of_pos (by positivity)]; linarith
      _ ≤ (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) := by nlinarith

/-- Explicit formula `pR_true t = 2π e^{2t} - 9/2 - h'(t)/h(t)` for `t > 0`. -/
theorem pR_true_eq {t : ℝ} (ht : 0 < t) :
    pR_true t = 2 * Real.pi * Real.exp (2 * t) - 9 / 2 - hTheta1 t / hTheta t := by
  have heq : thetaR =ᶠ[nhds t] fun u =>
      Real.pi * Real.exp (9 * u / 2 - Real.pi * Real.exp (2 * u)) * hTheta u := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact thetaR_eq_factor (le_of_lt hu)
  have hEp : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (2 * t))] using
      ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have harg : HasDerivAt (fun u : ℝ => 9 * u / 2 - Real.pi * Real.exp (2 * u))
      (9 / 2 - 2 * Real.pi * Real.exp (2 * t)) t := by
    have h1 : HasDerivAt (fun u : ℝ => 9 * u / 2) (9 / 2) t :=
      (((hasDerivAt_id t).const_mul (9 : ℝ)).div_const 2).congr_deriv (by ring)
    exact (h1.sub (hEp.const_mul Real.pi)).congr_deriv (by ring)
  have hd : HasDerivAt thetaR
      (Real.pi * ((9 / 2 - 2 * Real.pi * Real.exp (2 * t)) *
          Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t))) * hTheta t +
        Real.pi * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) * hTheta1 t) t := by
    have hmul := (harg.exp.const_mul Real.pi).mul (hasDerivAt_hTheta ht)
    exact hmul.congr_of_eventuallyEq heq |>.congr_deriv (by ring)
  unfold pR_true
  rw [hd.deriv, thetaR_eq_factor ht.le]
  have h1 : Real.pi * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) ≠ 0 := by positivity
  have h2 : hTheta t ≠ 0 := by linarith [hTheta_ge_three ht.le]
  field_simp [h1, h2]; ring

/-- Explicit `HasDerivAt` for `pR_true` on `t > 0`. -/
theorem hasDerivAt_pR_true {t : ℝ} (ht : 0 < t) :
    HasDerivAt pR_true
      (4 * Real.pi * Real.exp (2 * t) -
        (hTheta2 t * hTheta t - hTheta1 t ^ 2) / hTheta t ^ 2) t := by
  have heq : pR_true =ᶠ[nhds t] fun u =>
      2 * Real.pi * Real.exp (2 * u) - 9 / 2 - hTheta1 u / hTheta u := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact pR_true_eq hu
  have hEp : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (2 * t))] using
      ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have hlead : HasDerivAt (fun u : ℝ => 2 * Real.pi * Real.exp (2 * u) - 9 / 2)
      (4 * Real.pi * Real.exp (2 * t)) t :=
    ((hEp.const_mul (2 * Real.pi)).sub (hasDerivAt_const t (9 / 2 : ℝ))).congr_deriv (by ring)
  have hh_ne : hTheta t ≠ 0 := by linarith [hTheta_ge_three ht.le]
  have hquot : HasDerivAt (fun u => hTheta1 u / hTheta u)
      ((hTheta2 t * hTheta t - hTheta1 t ^ 2) / hTheta t ^ 2) t :=
    ((hasDerivAt_hTheta1 ht).div (hasDerivAt_hTheta ht) hh_ne).congr_deriv (by ring)
  exact (hlead.sub hquot).congr_of_eventuallyEq heq

/-- Explicit `HasDerivAt` for `deriv pR_true` on `t > 0`. -/
theorem hasDerivAt_deriv_pR_true {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv pR_true)
      (8 * Real.pi * Real.exp (2 * t) -
        (hTheta3 t * hTheta t ^ 2 - 3 * hTheta2 t * hTheta1 t * hTheta t + 2 * hTheta1 t ^ 3) /
          hTheta t ^ 3) t := by
  have heq : deriv pR_true =ᶠ[nhds t] fun u =>
      4 * Real.pi * Real.exp (2 * u) - (hTheta2 u * hTheta u - hTheta1 u ^ 2) / hTheta u ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact (hasDerivAt_pR_true hu).deriv
  have hEp : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (2 * Real.exp (2 * t)) t := by
    simpa only [id_eq, mul_one, mul_comm (Real.exp (2 * t))] using
      ((hasDerivAt_id t).const_mul (2 : ℝ)).exp
  have hlead : HasDerivAt (fun u : ℝ => 4 * Real.pi * Real.exp (2 * u))
      (8 * Real.pi * Real.exp (2 * t)) t :=
    (hEp.const_mul (4 * Real.pi)).congr_deriv (by ring)
  have hh_ne : hTheta t ≠ 0 := by linarith [hTheta_ge_three ht.le]
  have hnum := ((hasDerivAt_hTheta2 ht).mul (hasDerivAt_hTheta ht)).sub ((hasDerivAt_hTheta1 ht).pow 2)
  have hden := (hasDerivAt_hTheta ht).pow 2
  have hquot := hnum.div hden (pow_ne_zero 2 hh_ne)
  exact (hlead.sub hquot).congr_of_eventuallyEq heq |>.congr_deriv (by
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.mul_apply, Nat.cast_ofNat,
      show (2 - 1 : ℕ) = 1 by rfl, pow_one]
    field_simp [hh_ne]
    ring)

/-- **Uniform `O(exp(-2t))` asymptotics of `p_R`, `p_R'`, `p_R''`** from the full Riemann theta series! -/
theorem pR_true_asymp {t : ℝ} (ht : 0 < t) :
    |pR_true t - (2 * Real.pi * Real.exp (2 * t) - 9 / 2)| ≤ (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) ∧
    |deriv pR_true t - 4 * Real.pi * Real.exp (2 * t)| ≤ (10 : ℝ) ^ (18 : ℕ) * Real.exp (-2 * t) ∧
    |deriv (deriv pR_true) t - 8 * Real.pi * Real.exp (2 * t)| ≤ (10 : ℝ) ^ (27 : ℕ) * Real.exp (-2 * t) := by
  have hh3 := hTheta_ge_three ht.le
  have hh_pos : 0 < hTheta t := by linarith
  obtain ⟨hb1, hb2, hb3⟩ := hTheta_derivs_abs_le ht.le
  have hEm_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hEm1 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [pR_true_eq ht, show 2 * Real.pi * Real.exp (2 * t) - 9 / 2 - hTheta1 t / hTheta t -
      (2 * Real.pi * Real.exp (2 * t) - 9 / 2) = -(hTheta1 t / hTheta t) by ring,
      abs_neg, abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]
    nlinarith [Real.exp_pos (-2 * t)]
  · rw [(hasDerivAt_pR_true ht).deriv,
      show 4 * Real.pi * Real.exp (2 * t) - (hTheta2 t * hTheta t - hTheta1 t ^ 2) / hTheta t ^ 2 -
        4 * Real.pi * Real.exp (2 * t) = -(hTheta2 t / hTheta t - (hTheta1 t / hTheta t) ^ 2) by
        field_simp [hh_pos.ne']; ring, abs_neg]
    have q1 : |hTheta2 t / hTheta t| ≤ (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) := by
      rw [abs_div, abs_of_pos hh_pos, div_le_iff₀ hh_pos]; nlinarith
    have q2 : |(hTheta1 t / hTheta t) ^ 2| ≤ (10 : ℝ) ^ (18 : ℕ) / 2 * Real.exp (-2 * t) := by
      rw [abs_pow, abs_div, abs_of_pos hh_pos]
      have h1t : |hTheta1 t| / hTheta t ≤ (10 : ℝ) ^ (9 : ℕ) / 3 * Real.exp (-2 * t) := by
        rw [div_le_iff₀ hh_pos]; nlinarith
      have hsqt := pow_le_pow_left₀ (by positivity) h1t 2
      have hred : ((10 : ℝ) ^ (9 : ℕ) / 3 * Real.exp (-2 * t)) ^ 2 ≤
          (10 : ℝ) ^ (18 : ℕ) / 2 * Real.exp (-2 * t) := by
        rw [mul_pow, div_pow, sq (Real.exp (-2 * t))]
        have : Real.exp (-2 * t) * Real.exp (-2 * t) ≤ Real.exp (-2 * t) := by nlinarith
        have h9 : ((10 : ℝ) ^ (9 : ℕ)) ^ 2 / (3 : ℝ) ^ 2 ≤ (10 : ℝ) ^ (18 : ℕ) / 2 := by norm_num
        exact mul_le_mul h9 this (by positivity) (by norm_num)
      exact hsqt.trans hred
    calc |hTheta2 t / hTheta t - (hTheta1 t / hTheta t) ^ 2|
        ≤ |hTheta2 t / hTheta t| + |(hTheta1 t / hTheta t) ^ 2| := abs_sub _ _
      _ ≤ (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) + (10 : ℝ) ^ (18 : ℕ) / 2 * Real.exp (-2 * t) := by linarith
      _ ≤ (10 : ℝ) ^ (18 : ℕ) * Real.exp (-2 * t) := by
          have : (10 : ℝ) ^ (9 : ℕ) ≤ (10 : ℝ) ^ (18 : ℕ) / 2 := by norm_num
          nlinarith
  · rw [(hasDerivAt_deriv_pR_true ht).deriv,
      show 8 * Real.pi * Real.exp (2 * t) -
        (hTheta3 t * hTheta t ^ 2 - 3 * hTheta2 t * hTheta1 t * hTheta t + 2 * hTheta1 t ^ 3) /
          hTheta t ^ 3 - 8 * Real.pi * Real.exp (2 * t) =
        -(hTheta3 t / hTheta t - 3 * (hTheta2 t / hTheta t) * (hTheta1 t / hTheta t) +
          2 * (hTheta1 t / hTheta t) ^ 3) by field_simp [hh_pos.ne']; ring, abs_neg]
    have r1 : |hTheta1 t| / hTheta t ≤ (10 : ℝ) ^ (9 : ℕ) / 3 * Real.exp (-2 * t) := by
      rw [div_le_iff₀ hh_pos]; nlinarith
    have r2 : |hTheta2 t| / hTheta t ≤ (10 : ℝ) ^ (9 : ℕ) / 3 * Real.exp (-2 * t) := by
      rw [div_le_iff₀ hh_pos]; nlinarith
    have r3 : |hTheta3 t| / hTheta t ≤ (10 : ℝ) ^ (9 : ℕ) / 3 * Real.exp (-2 * t) := by
      rw [div_le_iff₀ hh_pos]; nlinarith
    have e2 : Real.exp (-2 * t) ^ 2 ≤ Real.exp (-2 * t) := by rw [sq]; nlinarith
    have e3 : Real.exp (-2 * t) ^ 3 ≤ Real.exp (-2 * t) := by nlinarith [sq_nonneg (Real.exp (-2 * t))]
    have t1 : |hTheta3 t / hTheta t| ≤ (10 : ℝ) ^ (9 : ℕ) / 3 * Real.exp (-2 * t) := by
      rwa [abs_div, abs_of_pos hh_pos]
    have t2 : |3 * (hTheta2 t / hTheta t) * (hTheta1 t / hTheta t)| ≤
        (10 : ℝ) ^ (18 : ℕ) * Real.exp (-2 * t) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_div, abs_div, abs_of_pos hh_pos]
      have := mul_le_mul r2 r1 (by positivity) (by positivity)
      have hsq : ((10 : ℝ) ^ (9 : ℕ) / 3 * Real.exp (-2 * t)) * ((10 : ℝ) ^ (9 : ℕ) / 3 * Real.exp (-2 * t)) =
          (10 : ℝ) ^ (18 : ℕ) / 9 * Real.exp (-2 * t) ^ 2 := by ring
      rw [hsq] at this
      have : 3 * ((10 : ℝ) ^ (18 : ℕ) / 9 * Real.exp (-2 * t) ^ 2) ≤ (10 : ℝ) ^ (18 : ℕ) * Real.exp (-2 * t) := by
        nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ (18 : ℕ) by norm_num]
      linarith
    have t3 : |2 * (hTheta1 t / hTheta t) ^ 3| ≤
        (10 : ℝ) ^ (27 : ℕ) / 2 * Real.exp (-2 * t) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_pow, abs_div, abs_of_pos hh_pos]
      have hpow := pow_le_pow_left₀ (by positivity) r1 3
      have hcube : ((10 : ℝ) ^ (9 : ℕ) / 3 * Real.exp (-2 * t)) ^ 3 =
          (10 : ℝ) ^ (27 : ℕ) / 27 * Real.exp (-2 * t) ^ 3 := by ring
      rw [hcube] at hpow
      have : 2 * ((10 : ℝ) ^ (27 : ℕ) / 27 * Real.exp (-2 * t) ^ 3) ≤
          (10 : ℝ) ^ (27 : ℕ) / 2 * Real.exp (-2 * t) := by
        nlinarith [show (0 : ℝ) ≤ (10 : ℝ) ^ (27 : ℕ) by norm_num]
      linarith
    have hsum_bd : (10 : ℝ) ^ (9 : ℕ) / 3 + (10 : ℝ) ^ (18 : ℕ) + (10 : ℝ) ^ (27 : ℕ) / 2 ≤
        (10 : ℝ) ^ (27 : ℕ) := by norm_num
    have htri := abs_add_le (hTheta3 t / hTheta t - 3 * (hTheta2 t / hTheta t) * (hTheta1 t / hTheta t))
      (2 * (hTheta1 t / hTheta t) ^ 3)
    have htri2 := abs_sub (hTheta3 t / hTheta t) (3 * (hTheta2 t / hTheta t) * (hTheta1 t / hTheta t))
    nlinarith

theorem pR_true_contDiffAt {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ ⊤ pR_true t := by
  have heq : pR_true =ᶠ[nhds t] fun u =>
      2 * Real.pi * Real.exp (2 * u) - 9 / 2 - hTheta1 u / hTheta u := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact pR_true_eq hu
  have hh1_cd : ContDiffAt ℝ ⊤ hTheta1 t := by
    have h_eq : hTheta1 =ᶠ[nhds t] deriv hTheta := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
      exact (hasDerivAt_hTheta hu).deriv.symm
    have hd_cd : ContDiffAt ℝ ⊤ (deriv hTheta) t :=
      (hTheta_analyticAt t).deriv.contDiffAt
    exact hd_cd.congr_of_eventuallyEq h_eq
  have hlead_cd : ContDiffAt ℝ ⊤ (fun u : ℝ => 2 * Real.pi * Real.exp (2 * u) - 9 / 2) t :=
    ((contDiff_const.mul (ContDiff.exp (contDiff_const.mul contDiff_id))).sub contDiff_const).contDiffAt
  have hh_ne : hTheta t ≠ 0 := by linarith [hTheta_ge_three ht.le]
  exact (hlead_cd.sub (hh1_cd.div hTheta_contDiff.contDiffAt hh_ne)).congr_of_eventuallyEq heq

end GreenV6.ThetaTail
