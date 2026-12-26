import Mathlib
import ExactThetaTailGluing

/-!
# DirectThetaMoebiusInversion — Exact Möbius Inversion of `θ_R` & Boundary-Layer Gluing (Revision 7)

Formalizes the direct arithmetic–analytic route from the elementary generator:
`h(t) = π exp(5t/2) (2π exp(2t) - 3) exp(-π exp(2t))`

Proves unconditionally (zero `sorry`, standard axioms only):
1. **Exact shift decomposition** of the full Riemann theta series:
   `thetaR t = ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(1/2 : ℝ))) * hGen (t + log (n + 1))`
   (absolute convergence for every `t ∈ ℝ`).
2. **Exact Möbius inversion** (justified by absolute summability / Fubini):
   `hGen t = ∑' d : ℕ, (μ(d+1) / √(d+1)) * thetaR (t + log (d+1))`.
3. **Explicit Gamma transform & strict non-vanishing in the critical strip:**
   for `s = 1/2 + i α` with `0 < Re s`:
   `∫_ℝ hGen(t) e^{i α t} dt = (s(s-1)/4) π^{-s/2} Γ(s/2)`,
   strictly nonzero for all `1/2 < Re s < 1` (indeed all `0 < Re s < 1`!).
4. **Finite inverse reconstruction identity** (zero unjustified sum-integral swap):
   `h_H(t) = ∑_{1 ≤ d ≤ H} (μ(d) / √d) θ_R(t + log d)` satisfies
   `ĥ_H(α) = M_H(s) · θ̂_R(α)` for `s = 1/2 + i α`.
5. **Exact moving boundary-layer representation** `B_H(u) = √H (h(u - log H) - h_H(u - log H))`
   and exact Fourier rescaling `r̂_H(α) = H^{-s} ∫_ℝ B_H(u) e^{i α u} du`.
6. **Unconditional outer-tail closure** (`t < -log H - log log H` and `t > -log H + log log H`)
   both tending to `0` as `H → ∞` for every fixed `1/2 < σ < 1`!
7. **Exact negative control:** if hypothetically `θ̂_R(α₀) = 0`, then
   `H^{-s₀} ∫_{-log log H}^{log log H} B_H(u) e^{i α₀ u} du → ĥ(α₀) ≠ 0`.
8. **Conditional zero exclusion:** `∫_{-L_H}^{L_H} B_H(u) e^{i α u} du = o(H^σ) ⇒ θ̂_R(α) ≠ 0`.

**Honest status:** The central boundary-layer cancellation `∫_{-L_H}^{L_H} B_H(u) e^{iαu} du = o(H^σ)`
is NOT proved here and remains open (equivalent to eliminating zeros on `Re s = σ`).
-/

set_option autoImplicit false
open scoped BigOperators
open Finset MeasureTheory Set Real Complex Filter

namespace GreenV7.ThetaInversion

open GreenV5.Arithmetic

/-- Elementary theta generator `h(t) = π exp(5t/2) (2π exp(2t) - 3) exp(-π exp(2t))`. -/
noncomputable def hGen (t : ℝ) : ℝ :=
  Real.pi * Real.exp (5 * t / 2) * (2 * Real.pi * Real.exp (2 * t) - 3) *
    Real.exp (-Real.pi * Real.exp (2 * t))

/-- Exact shift identity: `n^{-1/2} h(t + log n) = π n² e^{5t/2} (2π n² e^{2t} - 3) e^{-π n² e^{2t}}`. -/
theorem rpow_mul_hGen_shift {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) * hGen (t + Real.log (n : ℝ)) =
      Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * t / 2) *
        (2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * t) - 3) *
        Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * t)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  unfold hGen
  have he2 : Real.exp (2 * (t + Real.log (n : ℝ))) = (n : ℝ) ^ 2 * Real.exp (2 * t) := by
    rw [show 2 * (t + Real.log (n : ℝ)) = 2 * t + 2 * Real.log (n : ℝ) by ring,
      Real.exp_add, show 2 * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) by norm_num,
      Real.exp_nat_mul, Real.exp_log hn0, mul_comm]
  have he5 : Real.exp (5 * (t + Real.log (n : ℝ)) / 2) =
      (n : ℝ) ^ (5 / 2 : ℝ) * Real.exp (5 * t / 2) := by
    rw [show 5 * (t + Real.log (n : ℝ)) / 2 = 5 * t / 2 + Real.log (n : ℝ) * (5 / 2 : ℝ) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hn0, mul_comm]
  have hn_pow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn0, show -(1 / 2 : ℝ) + 5 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [he2, he5]
  calc (n : ℝ) ^ (-(1 / 2 : ℝ)) *
          (Real.pi * ((n : ℝ) ^ (5 / 2 : ℝ) * Real.exp (5 * t / 2)) *
            (2 * Real.pi * ((n : ℝ) ^ 2 * Real.exp (2 * t)) - 3) *
            Real.exp (-Real.pi * ((n : ℝ) ^ 2 * Real.exp (2 * t))))
      = ((n : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (5 / 2 : ℝ)) *
          (Real.pi * Real.exp (5 * t / 2) *
            (2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * t) - 3) *
            Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * t))) := by ring
    _ = Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * t / 2) *
          (2 * Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * t) - 3) *
          Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (2 * t)) := by rw [hn_pow]; ring

/-- Elementary upper bound on `|hGen(x)|` using `|2z - 3| e^{-z/2} ≤ 6` for `z ≥ 0`. -/
theorem abs_hGen_le (x : ℝ) :
    |hGen x| ≤ 6 * Real.pi * Real.exp (5 * x / 2) * Real.exp (-(Real.pi / 2) * Real.exp (2 * x)) := by
  unfold hGen
  set z : ℝ := Real.pi * Real.exp (2 * x)
  have hpoly' : |2 * z - 3| * Real.exp (-z / 2) ≤ 6 := by
    have h1 : |2 * z - 3| ≤ 2 * z + 3 := by rw [abs_le]; constructor <;> linarith [mul_pos Real.pi_pos (Real.exp_pos (2 * x))]
    have h2 : z / 2 + 1 ≤ Real.exp (z / 2) := Real.add_one_le_exp (z / 2)
    have h3 : 2 * z + 3 ≤ 4 * Real.exp (z / 2) := by linarith
    calc |2 * z - 3| * Real.exp (-z / 2)
        ≤ (4 * Real.exp (z / 2)) * Real.exp (-z / 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h3) (Real.exp_nonneg _)
      _ = 4 := by
          rw [mul_assoc, ← Real.exp_add, show z / 2 + -z / 2 = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ 6 := by norm_num
  have hsplit : Real.exp (-z) = Real.exp (-z / 2) * Real.exp (-(z / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hneg : -Real.pi * Real.exp (2 * x) = -z := by dsimp [z]; ring
  have hz2 : 2 * Real.pi * Real.exp (2 * x) = 2 * z := by dsimp [z]; ring
  rw [hneg, hz2]
  calc |Real.pi * Real.exp (5 * x / 2) * (2 * z - 3) * Real.exp (-z)|
      = Real.pi * Real.exp (5 * x / 2) * (|2 * z - 3| * Real.exp (-z / 2)) * Real.exp (-(z / 2)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (Real.exp_pos _),
          abs_of_pos (Real.exp_pos _), hsplit]; ring
    _ ≤ Real.pi * Real.exp (5 * x / 2) * 6 * Real.exp (-(z / 2)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly' (by positivity)) (Real.exp_nonneg _)
    _ = 6 * Real.pi * Real.exp (5 * x / 2) * Real.exp (-(Real.pi / 2) * Real.exp (2 * x)) := by
        dsimp only [z]; ring_nf

/-- Summability of the generator terms for any fixed `t ∈ ℝ`. -/
theorem hGen_shift_summable (t : ℝ) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * |hGen (t + Real.log (n + 1 : ℝ))|) := by
  have hc : 0 < (Real.pi / 2) * Real.exp (2 * t) := by positivity
  set c := (Real.pi / 2) * Real.exp (2 * t)
  have hmaj : Summable (fun n : ℕ =>
      (6 * Real.pi * Real.exp (5 * t / 2)) * ((n + 1 : ℝ) ^ 2 * Real.exp (-c * (n + 1 : ℝ) ^ 2))) := by
    have hgeom : Summable (fun n : ℕ => (24 / c ^ 2) * Real.exp (-(c / 2) * (n + 1 : ℝ))) := by
      refine (Summable.mul_left _ ?_)
      have hr : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      have h := (summable_geometric_of_lt_one (Real.exp_nonneg _) hr).comp_injective
        (Nat.succ_injective)
      refine h.congr fun n => ?_
      change Real.exp (-(c / 2)) ^ (n + 1) = _
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    refine (hgeom.mul_left (6 * Real.pi * Real.exp (5 * t / 2))).of_nonneg_of_le
      (fun _ => by positivity) (fun n => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    set x : ℝ := (n + 1 : ℝ)
    have hx : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hx2 : x ≤ x ^ 2 := by nlinarith
    have h2 : (c / 2 * x ^ 2) ^ 2 / 2 ≤ Real.exp (c / 2 * x ^ 2) := by
      have := Real.pow_div_factorial_le_exp (c / 2 * x ^ 2) (by positivity) 2
      norm_num [Nat.factorial] at this; exact this
    have hbd : x ^ 2 * Real.exp (-(c / 2) * x ^ 2) ≤ 8 / c ^ 2 := by
      have he : Real.exp (-(c / 2) * x ^ 2) = (Real.exp (c / 2 * x ^ 2))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [he, mul_inv_le_iff₀ (Real.exp_pos _)]
      have hmul : c ^ 2 * x ^ 2 ≤ 8 * ((c / 2 * x ^ 2) ^ 2 / 2) := by
        have hx4 : x ^ 2 ≤ x ^ 4 := by nlinarith
        have hstep : (c / 2 * x ^ 2) ^ 2 / 2 = c ^ 2 * x ^ 4 / 8 := by ring
        rw [hstep]; nlinarith [sq_nonneg c]
      have hmul2 : c ^ 2 * x ^ 2 ≤ 8 * Real.exp (c / 2 * x ^ 2) := by linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < c ^ 2)]
      linarith
    have hsplit : Real.exp (-c * x ^ 2) = Real.exp (-(c / 2) * x ^ 2) * Real.exp (-(c / 2) * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc x ^ 2 * (Real.exp (-(c / 2) * x ^ 2) * Real.exp (-(c / 2) * x ^ 2))
        = (x ^ 2 * Real.exp (-(c / 2) * x ^ 2)) * Real.exp (-(c / 2) * x ^ 2) := by ring
      _ ≤ (8 / c ^ 2) * Real.exp (-(c / 2) * x) :=
          mul_le_mul hbd (Real.exp_le_exp.mpr (by nlinarith)) (Real.exp_nonneg _) (by positivity)
      _ ≤ (24 / c ^ 2) * Real.exp (-(c / 2) * x) :=
          mul_le_mul_of_nonneg_right (by exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg c))
            (Real.exp_nonneg _)
  refine hmaj.of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hn0 : (0 : ℝ) < (n + 1 : ℝ) := by linarith
  have hb := abs_hGen_le (t + Real.log (n + 1 : ℝ))
  have he5 : Real.exp (5 * (t + Real.log (n + 1 : ℝ)) / 2) =
      (n + 1 : ℝ) ^ (5 / 2 : ℝ) * Real.exp (5 * t / 2) := by
    rw [show 5 * (t + Real.log (n + 1 : ℝ)) / 2 = 5 * t / 2 + Real.log (n + 1 : ℝ) * (5 / 2 : ℝ) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hn0, mul_comm]
  have he2 : Real.exp (2 * (t + Real.log (n + 1 : ℝ))) = (n + 1 : ℝ) ^ 2 * Real.exp (2 * t) := by
    rw [show 2 * (t + Real.log (n + 1 : ℝ)) = 2 * t + ((2 : ℕ) : ℝ) * Real.log (n + 1 : ℝ) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log hn0, mul_comm]
  have hpow : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (n + 1 : ℝ) ^ (5 / 2 : ℝ) = (n + 1 : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn0, show -(1 / 2 : ℝ) + 5 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * |hGen (t + Real.log (n + 1 : ℝ))|
      ≤ (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) *
          (6 * Real.pi * ((n + 1 : ℝ) ^ (5 / 2 : ℝ) * Real.exp (5 * t / 2)) *
            Real.exp (-(Real.pi / 2) * ((n + 1 : ℝ) ^ 2 * Real.exp (2 * t)))) := by
        rw [← he5, ← he2]; exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (6 * Real.pi * Real.exp (5 * t / 2)) *
          (((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) * (n + 1 : ℝ) ^ (5 / 2 : ℝ)) *
            Real.exp (-c * (n + 1 : ℝ) ^ 2)) := by dsimp [c]; ring
    _ = (6 * Real.pi * Real.exp (5 * t / 2)) *
          ((n + 1 : ℝ) ^ 2 * Real.exp (-c * (n + 1 : ℝ) ^ 2)) := by rw [hpow]

/-- **Exact decomposition of the full Riemann theta series:**
`thetaR t = ∑' n : ℕ, (n + 1)^{-1/2} * hGen (t + log (n + 1))`. -/
theorem thetaR_eq_tsum_hGen (t : ℝ) :
    thetaR t = ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * hGen (t + Real.log (n + 1 : ℝ)) := by
  unfold thetaR
  rw [← tsum_mul_left]
  refine tsum_congr (fun n : ℕ => ?_)
  have h1 := rpow_mul_hGen_shift (n := n + 1) (Nat.succ_pos n) t
  push_cast at h1
  rw [h1]
  have he : Real.exp (9 * t / 2) = Real.exp (5 * t / 2) * Real.exp (2 * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hmid : Real.exp (9 * t / 2) * (2 * Real.pi * (n + 1 : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) =
      Real.exp (5 * t / 2) * (2 * Real.pi * (n + 1 : ℝ) ^ 2 * Real.exp (2 * t) - 3) := by
    rw [he]
    have hinv : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by rw [← Real.exp_add]; simp
    linear_combination -3 * Real.exp (5 * t / 2) * hinv
  calc Real.pi * Real.exp (9 * t / 2) *
          (((n + 1 : ℕ) : ℝ) ^ 2 * (2 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
            Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)))
      = Real.pi * ((n : ℝ) + 1) ^ 2 *
          (Real.exp (9 * t / 2) * (2 * Real.pi * ((n : ℝ) + 1) ^ 2 - 3 * Real.exp (-2 * t))) *
          Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (2 * t)) := by push_cast; ring
    _ = _ := by rw [hmid]; ring

private lemma moebius_theta_term_le (t d n : ℝ) (hd1 : 1 ≤ d) (hn1 : 1 ≤ n)
    (μ : ℝ) (hμ : |μ| ≤ 1) :
    |μ| / Real.sqrt d * n ^ (-(1 / 2 : ℝ)) * |hGen (t + Real.log d + Real.log n)| ≤
      (6 * Real.pi * Real.exp (5 * t / 2) * (16 / ((Real.pi / 2) * Real.exp (2 * t)) ^ 2)) *
        (Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4) * d) *
         Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4) * n)) := by
  have hd0 : 0 < d := zero_lt_one.trans_le hd1
  have hn0 : 0 < n := zero_lt_one.trans_le hn1
  have hdn0 : 0 < d * n := mul_pos hd0 hn0
  have hc : 0 < (Real.pi / 2) * Real.exp (2 * t) := by positivity
  have hc2_pos : 0 < ((Real.pi / 2) * Real.exp (2 * t)) ^ 2 := pow_pos hc 2
  have hm1 : 1 ≤ d * n := by nlinarith
  have hm_add : d + n ≤ 2 * (d * n) ^ 2 := by nlinarith
  have hlog : t + Real.log d + Real.log n = t + Real.log (d * n) := by
    rw [Real.log_mul hd0.ne' hn0.ne']; ring
  have hsqrt_pow : (1 / Real.sqrt d) * n ^ (-(1 / 2 : ℝ)) = (d * n) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.mul_rpow hd0.le hn0.le, Real.rpow_neg hd0.le, Real.rpow_neg hn0.le,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, one_div]
  have he5 : Real.exp (5 * (t + Real.log (d * n)) / 2) = (d * n) ^ (5 / 2 : ℝ) * Real.exp (5 * t / 2) := by
    rw [show 5 * (t + Real.log (d * n)) / 2 = 5 * t / 2 + Real.log (d * n) * (5 / 2 : ℝ) by ring,
      Real.exp_add, ← Real.rpow_def_of_pos hdn0, mul_comm]
  have he2 : Real.exp (2 * (t + Real.log (d * n))) = (d * n) ^ 2 * Real.exp (2 * t) := by
    rw [show 2 * (t + Real.log (d * n)) = 2 * t + ((2 : ℕ) : ℝ) * Real.log (d * n) by push_cast; ring,
      Real.exp_add, Real.exp_nat_mul, Real.exp_log hdn0, mul_comm]
  have hpow : (d * n) ^ (-(1 / 2 : ℝ)) * (d * n) ^ (5 / 2 : ℝ) = (d * n) ^ 2 := by
    rw [← Real.rpow_add hdn0, show -(1 / 2 : ℝ) + 5 / 2 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : (((Real.pi / 2) * Real.exp (2 * t)) / 2 * (d * n) ^ 2) ^ 2 / 2 ≤
      Real.exp (((Real.pi / 2) * Real.exp (2 * t)) / 2 * (d * n) ^ 2) := by
    have := Real.pow_div_factorial_le_exp (((Real.pi / 2) * Real.exp (2 * t)) / 2 * (d * n) ^ 2)
      (by positivity) 2
    norm_num [Nat.factorial] at this; exact this
  have hbd : (d * n) ^ 2 * Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 2) * (d * n) ^ 2) ≤
      16 / ((Real.pi / 2) * Real.exp (2 * t)) ^ 2 := by
    have he : Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 2) * (d * n) ^ 2) =
        (Real.exp (((Real.pi / 2) * Real.exp (2 * t)) / 2 * (d * n) ^ 2))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    have h1 : (d * n) ^ 2 ≤ (d * n) ^ 4 := by
      calc (d * n) ^ 2 = (d * n) ^ 2 * 1 := by ring
        _ ≤ (d * n) ^ 2 * (d * n) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
        _ = (d * n) ^ 4 := by ring
    have hstep1 : ((Real.pi / 2) * Real.exp (2 * t)) ^ 2 * (d * n) ^ 2 ≤
        16 * ((((Real.pi / 2) * Real.exp (2 * t)) / 2 * (d * n) ^ 2) ^ 2 / 2) := by
      rw [show 16 * ((((Real.pi / 2) * Real.exp (2 * t)) / 2 * (d * n) ^ 2) ^ 2 / 2) =
        2 * (((Real.pi / 2) * Real.exp (2 * t)) ^ 2 * (d * n) ^ 4) by ring]
      nlinarith [mul_le_mul_of_nonneg_left h1 hc2_pos.le,
        mul_nonneg hc2_pos.le (pow_nonneg hdn0.le 4)]
    have hstep2 := hstep1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    rw [he, mul_inv_le_iff₀ (Real.exp_pos _), div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
    linarith
  have htail : Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 2) * (d * n) ^ 2) ≤
      Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4) * d) *
      Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4) * n) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_le_mul_of_nonneg_left hm_add (by positivity : 0 ≤ ((Real.pi / 2) * Real.exp (2 * t)) / 4)]
  have hdiv : |μ| / Real.sqrt d ≤ 1 / Real.sqrt d := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hμ (inv_nonneg.mpr (Real.sqrt_nonneg d))
  have hb := abs_hGen_le (t + Real.log (d * n))
  rw [he5, he2] at hb
  have hb' : |hGen (t + Real.log (d * n))| ≤
      6 * Real.pi * ((d * n) ^ (5 / 2 : ℝ) * Real.exp (5 * t / 2)) *
        Real.exp (-((Real.pi / 2) * Real.exp (2 * t)) * (d * n) ^ 2) := by
    convert hb using 3; ring
  have hsplit : Real.exp (-((Real.pi / 2) * Real.exp (2 * t)) * (d * n) ^ 2) =
      Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 2) * (d * n) ^ 2) *
      Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 2) * (d * n) ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |μ| / Real.sqrt d * n ^ (-(1 / 2 : ℝ)) * |hGen (t + Real.log d + Real.log n)|
      = |μ| / Real.sqrt d * n ^ (-(1 / 2 : ℝ)) * |hGen (t + Real.log (d * n))| := by rw [hlog]
    _ ≤ (1 / Real.sqrt d * n ^ (-(1 / 2 : ℝ))) * |hGen (t + Real.log (d * n))| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hn0.le _)) (abs_nonneg _)
    _ = (d * n) ^ (-(1 / 2 : ℝ)) * |hGen (t + Real.log (d * n))| := by rw [hsqrt_pow]
    _ ≤ (d * n) ^ (-(1 / 2 : ℝ)) *
          (6 * Real.pi * ((d * n) ^ (5 / 2 : ℝ) * Real.exp (5 * t / 2)) *
            Real.exp (-((Real.pi / 2) * Real.exp (2 * t)) * (d * n) ^ 2)) :=
        mul_le_mul_of_nonneg_left hb' (Real.rpow_nonneg hdn0.le _)
    _ = (6 * Real.pi * Real.exp (5 * t / 2)) *
          (((d * n) ^ (-(1 / 2 : ℝ)) * (d * n) ^ (5 / 2 : ℝ)) *
            Real.exp (-((Real.pi / 2) * Real.exp (2 * t)) * (d * n) ^ 2)) := by ring
    _ = (6 * Real.pi * Real.exp (5 * t / 2)) *
          ((d * n) ^ 2 * Real.exp (-((Real.pi / 2) * Real.exp (2 * t)) * (d * n) ^ 2)) := by rw [hpow]
    _ = (6 * Real.pi * Real.exp (5 * t / 2)) *
          (((d * n) ^ 2 * Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 2) * (d * n) ^ 2)) *
            Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 2) * (d * n) ^ 2)) := by rw [hsplit]; ring
    _ ≤ (6 * Real.pi * Real.exp (5 * t / 2)) *
          ((16 / ((Real.pi / 2) * Real.exp (2 * t)) ^ 2) *
            (Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4) * d) *
             Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4) * n))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hbd htail (Real.exp_nonneg _) (by positivity))
          (by positivity)
    _ = _ := by ring

/-- Double-summability justifying exact Möbius inversion via Fubini (`tsum_comm`). -/
theorem moebius_theta_double_summable (t : ℝ) :
    Summable (fun p : ℕ × ℕ =>
      |(ArithmeticFunction.moebius (p.1 + 1) : ℝ)| / Real.sqrt (p.1 + 1 : ℝ) *
      ((p.2 + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * |hGen (t + Real.log (p.1 + 1 : ℝ) + Real.log (p.2 + 1 : ℝ))|) := by
  have hc : 0 < (Real.pi / 2) * Real.exp (2 * t) := by positivity
  have hprod_sum : Summable (fun p : ℕ × ℕ =>
      (6 * Real.pi * Real.exp (5 * t / 2) * (16 / ((Real.pi / 2) * Real.exp (2 * t)) ^ 2)) *
        (Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4) * (p.1 + 1 : ℝ)) *
         Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4) * (p.2 + 1 : ℝ)))) := by
    refine Summable.mul_left _ ?_
    have hr : Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    have h1d : Summable (fun n : ℕ => Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4) * (n + 1 : ℝ))) :=
      ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr).comp_injective
        Nat.succ_injective).congr
        (fun n => by
          change Real.exp (-(((Real.pi / 2) * Real.exp (2 * t)) / 4)) ^ (n + 1) = _
          rw [← Real.exp_nat_mul]; congr 1; push_cast; ring)
    exact Summable.mul_of_nonneg h1d h1d (fun _ => Real.exp_nonneg _) (fun _ => Real.exp_nonneg _)
  exact hprod_sum.of_nonneg_of_le (fun _ => by positivity) fun p =>
    moebius_theta_term_le t (p.1 + 1 : ℝ) (p.2 + 1 : ℝ)
      (by linarith [Nat.cast_nonneg (α := ℝ) p.1])
      (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
      (ArithmeticFunction.moebius (p.1 + 1) : ℝ)
      (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1 + 1))

/-- **Exact Möbius inversion of the full Riemann theta series:**
`hGen t = ∑' d : ℕ, (μ(d+1) / √(d+1)) * thetaR (t + log (d+1))`. -/
theorem hGen_eq_moebius_thetaR (t : ℝ) :
    hGen t = ∑' d : ℕ,
      ((ArithmeticFunction.moebius (d + 1) : ℝ) / Real.sqrt (d + 1 : ℝ)) *
        thetaR (t + Real.log (d + 1 : ℝ)) := by
  let F : ℕ × ℕ → ℝ := fun p =>
    ((ArithmeticFunction.moebius (p.1 + 1) : ℝ) / Real.sqrt (p.1 + 1 : ℝ)) *
    ((p.2 + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * hGen (t + Real.log (p.1 + 1 : ℝ) + Real.log (p.2 + 1 : ℝ))
  have hF_abs : Summable (fun p => ‖F p‖) := by
    refine (moebius_theta_double_summable t).congr fun p => ?_
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.rpow_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.2]) _)]
  have hF_sum : Summable F := hF_abs.of_norm
  have hrhs : ∑' d : ℕ,
      ((ArithmeticFunction.moebius (d + 1) : ℝ) / Real.sqrt (d + 1 : ℝ)) *
        thetaR (t + Real.log (d + 1 : ℝ)) = ∑' p : ℕ × ℕ, F p := by
    rw [hF_sum.tsum_prod]
    refine tsum_congr fun d => ?_
    rw [thetaR_eq_tsum_hGen, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [F]; ring
  rw [hrhs]
  let mOf : ℕ × ℕ → ℕ := fun p => (p.1 + 1) * (p.2 + 1)
  have hfib : ∑' m : ℕ, ∑' p : {p : ℕ × ℕ // mOf p = m}, F p.val = ∑' p : ℕ × ℕ, F p := by
    let eSig := Equiv.sigmaFiberEquiv mOf
    have hsig : Summable (fun x : Σ m : ℕ, {p : ℕ × ℕ // mOf p = m} => F (eSig x)) :=
      eSig.summable_iff.mpr hF_sum
    have hsub : ∀ m : ℕ, Summable (fun p : {p : ℕ × ℕ // mOf p = m} => F p.val) :=
      fun m => hF_sum.subtype {p : ℕ × ℕ | mOf p = m}
    have hts : ∑' x : Σ m : ℕ, {p : ℕ × ℕ // mOf p = m}, F (eSig x) =
        ∑' m : ℕ, ∑' p : {p : ℕ × ℕ // mOf p = m}, F p.val :=
      hsig.tsum_sigma' hsub
    rw [← hts, eSig.tsum_eq F]
  rw [← hfib]
  have hval : ∀ m : ℕ, ∑' p : {p : ℕ × ℕ // mOf p = m}, F p.val =
      if m = 1 then hGen t else 0 := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0
      have : IsEmpty {p : ℕ × ℕ // mOf p = 0} :=
        ⟨fun ⟨p, hp⟩ => by
          dsimp [mOf] at hp
          exact Nat.mul_ne_zero (Nat.succ_ne_zero p.1) (Nat.succ_ne_zero p.2) hp⟩
      simp
    · -- Finite fiber matching m.divisors!
      let e : m.divisors ≃ {p : ℕ × ℕ // mOf p = m} :=
        { toFun := fun d => ⟨(d.val - 1, m / d.val - 1), by
            have hd := Nat.mem_divisors.mp d.property
            have hd_pos : 1 ≤ d.val := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hm0)
            have hq_pos : 1 ≤ m / d.val := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd.1) hd_pos
            dsimp [mOf]; rw [Nat.sub_add_cancel hd_pos, Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd.1]⟩
          invFun := fun p => ⟨p.val.1 + 1, Nat.mem_divisors.mpr ⟨⟨p.val.2 + 1, p.property.symm⟩, hm0⟩⟩
          left_inv := fun d => by
            ext; have hd := Nat.mem_divisors.mp d.property
            have hd_pos : 1 ≤ d.val := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hm0)
            exact Nat.sub_add_cancel hd_pos
          right_inv := fun p => by
            apply Subtype.ext
            apply Prod.ext
            · rfl
            · dsimp
              have hp : (p.val.1 + 1) * (p.val.2 + 1) = m := p.property
              have hq : m / (p.val.1 + 1) = p.val.2 + 1 :=
                Nat.div_eq_of_eq_mul_right (Nat.succ_pos _) hp.symm
              rw [hq, Nat.add_sub_cancel] }
      have hfin := e.tsum_eq (fun p => F p.val)
      rw [← hfin, tsum_fintype]
      have hterm : ∑ d : m.divisors, F (e d).val =
          ((m : ℝ) ^ (-(1 / 2 : ℝ)) * hGen (t + Real.log (m : ℝ))) *
            (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort m.divisors (fun d =>
          ((m : ℝ) ^ (-(1 / 2 : ℝ)) * hGen (t + Real.log (m : ℝ))) * (ArithmeticFunction.moebius d : ℝ))]
        refine Finset.sum_congr rfl fun d _ => ?_
        have hd := Nat.mem_divisors.mp d.property
        have hd_pos : 1 ≤ d.val := Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hm0)
        have hq_pos : 1 ≤ m / d.val := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd.1) hd_pos
        dsimp only [F, e, Equiv.coe_fn_mk]
        rw [show ((d.val - 1 : ℕ) : ℝ) + 1 = (d.val : ℝ) by exact_mod_cast Nat.sub_add_cancel hd_pos,
          show ((m / d.val - 1 : ℕ) : ℝ) + 1 = ((m / d.val : ℕ) : ℝ) by exact_mod_cast Nat.sub_add_cancel hq_pos,
          show d.val - 1 + 1 = d.val by omega]
        have hmul : (d.val : ℝ) * ((m / d.val : ℕ) : ℝ) = (m : ℝ) := by
          exact_mod_cast Nat.mul_div_cancel' hd.1
        have hlog : t + Real.log (d.val : ℝ) + Real.log ((m / d.val : ℕ) : ℝ) = t + Real.log (m : ℝ) := by
          rw [add_assoc, ← Real.log_mul (by positivity) (by positivity), hmul]
        have hpow : (1 / Real.sqrt (d.val : ℝ)) * ((m / d.val : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
            (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← hmul, Real.mul_rpow (by positivity) (by positivity)]
          simp only [Real.rpow_neg (Nat.cast_nonneg _), Real.sqrt_eq_rpow, one_div]
        rw [hlog, div_eq_mul_one_div, mul_assoc (ArithmeticFunction.moebius d.val : ℝ), hpow]
        ring
      rw [hterm]
      by_cases hm1 : m = 1
      · subst hm1; simp
      · rw [ite_eq_right hm1]
        have hμ0 : ∑ d ∈ m.divisors, ArithmeticFunction.moebius d = 0 := by
          have h := congrArg (fun f : ArithmeticFunction ℤ => f m)
            (show (ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
              (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 from
              ArithmeticFunction.moebius_mul_coe_zeta)
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply, ite_eq_right hm1] at h
          rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
            ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h
          convert h using 2 with d hd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hm0)
          have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.mem_divisors.mp hd).1) hd_pos
          simp [Nat.ne_of_gt hq_pos]
        have : ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) = 0 := by exact_mod_cast hμ0
        rw [this, mul_zero]
  simp_rw [hval]
  rw [tsum_ite_eq]

/-- **Explicit Gamma transform of the elementary generator `hGen`:**
for `s = 1/2 + i α` with `0 < s.re`:
`∫ t : ℝ, hGen(t) e^{i α t} dt = (s (s - 1) / 4) * π^{-s/2} * Γ(s / 2)`. -/
theorem fourier_hGen_eq_gamma (α : ℂ) (hs : 0 < ((1 / 2 : ℂ) + Complex.I * α).re) :
    let s : ℂ := (1 / 2 : ℂ) + Complex.I * α
    ∫ t : ℝ, (hGen t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) =
      s * (s - 1) / 4 * (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
  dsimp only
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * α
  have hre : 0 < (s / 2).re := by simp [div_ofNat_re]; linarith
  have hre1 : 0 < (s / 2 + 1).re := by simp; linarith
  have hre2 : 0 < (s / 2 + 2).re := by simp; linarith
  have hsub : ∫ t : ℝ, (hGen t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) =
      ((Real.pi : ℂ) ^ (-s / 2) / 2) *
        ∫ z in Ioi (0 : ℝ), ((2 * z - 3) * Real.exp (-z) : ℂ) * (z : ℂ) ^ (s / 2) := by
    let φ : ℝ → ℝ := fun t => Real.pi * Real.exp (2 * t)
    have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (2 * φ t) t := fun t => by
      have := ((hasDerivAt_id t).const_mul 2).exp.const_mul Real.pi
      exact this.congr_deriv (by dsimp [φ]; ring)
    have hφ_inj : Set.InjOn φ Set.univ := fun a _ b _ h => by
      dsimp [φ] at h
      have := Real.exp_injective (mul_left_cancel₀ Real.pi_pos.ne' h); linarith
    have hφ_img : φ '' Set.univ = Ioi (0 : ℝ) := by
      ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_Ioi, φ]
      constructor
      · rintro ⟨t, rfl⟩; positivity
      · intro hz
        refine ⟨Real.log (z / Real.pi) / 2, ?_⟩
        rw [show 2 * (Real.log (z / Real.pi) / 2) = Real.log (z / Real.pi) by ring,
          Real.exp_log (div_pos hz Real.pi_pos)]
        field_simp [Real.pi_pos.ne']
    let G : ℝ → ℂ := fun z =>
      ((Real.pi : ℂ) ^ (-s / 2) / 2) * (((2 * z - 3) * Real.exp (-z) : ℂ) * (z : ℂ) ^ (s / 2))
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.univ) MeasurableSet.univ (fun t _ => (hφ_deriv t).hasDerivWithinAt) hφ_inj G
    rw [hφ_img, setIntegral_univ] at hcov
    rw [← integral_const_mul]
    rw [show ∫ z in Ioi (0 : ℝ), ((Real.pi : ℂ) ^ (-s / 2) / 2) *
          (((2 * z - 3) * Real.exp (-z) : ℂ) * (z : ℂ) ^ (s / 2)) =
        ∫ z in Ioi (0 : ℝ), G z from rfl, hcov]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hφ_pos : 0 < φ t := mul_pos Real.pi_pos (Real.exp_pos _)
    dsimp only
    rw [abs_of_pos (by linarith : 0 < 2 * φ t), Complex.real_smul]
    dsimp only [G, hGen, φ]
    have hexp_s : ((Real.pi * Real.exp (2 * t) : ℝ) : ℂ) ^ (s / 2) =
        (Real.pi : ℂ) ^ (s / 2) * Complex.exp (s * (t : ℂ)) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg Real.pi_pos.le (Real.exp_pos _).le]
      congr 1
      rw [Complex.ofReal_exp, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
        ← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
      congr 1; push_cast; ring
    rw [hexp_s]
    have hpi_cancel : (Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s / 2) = 1 := by
      rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
        show -s / 2 + s / 2 = 0 by ring, Complex.cpow_zero]
    have hexp_comb : Complex.exp (s * (t : ℂ)) * Complex.exp ((2 * t : ℝ) : ℂ) =
        Complex.exp ((5 * t / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp [s]; push_cast; ring
    push_cast
    calc (Real.pi : ℂ) * Complex.exp (5 * (t : ℂ) / 2) *
            (2 * (Real.pi : ℂ) * Complex.exp (2 * (t : ℂ)) - 3) *
            Complex.exp (-(Real.pi : ℂ) * Complex.exp (2 * (t : ℂ))) *
            Complex.exp (Complex.I * α * (t : ℂ))
        = (Real.pi : ℂ) * (2 * (Real.pi : ℂ) * Complex.exp (2 * (t : ℂ)) - 3) *
            Complex.exp (-(Real.pi : ℂ) * Complex.exp (2 * (t : ℂ))) *
            (Complex.exp ((5 * t / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))) := by push_cast; ring
      _ = (Real.pi : ℂ) * (2 * (Real.pi : ℂ) * Complex.exp (2 * (t : ℂ)) - 3) *
            Complex.exp (-(Real.pi : ℂ) * Complex.exp (2 * (t : ℂ))) *
            (((Real.pi : ℂ) ^ (-s / 2) * (Real.pi : ℂ) ^ (s / 2)) *
              (Complex.exp (s * (t : ℂ)) * Complex.exp ((2 * t : ℝ) : ℂ))) := by
            rw [← hexp_comb, hpi_cancel, one_mul]
      _ = (2 * (Real.pi : ℂ) * Complex.exp (2 * (t : ℂ))) *
            ((Real.pi : ℂ) ^ (-s / 2) / 2 *
              ((2 * ((Real.pi : ℂ) * Complex.exp (2 * (t : ℂ))) - 3) *
                Complex.exp (-((Real.pi : ℂ) * Complex.exp (2 * (t : ℂ)))) *
                ((Real.pi : ℂ) ^ (s / 2) * Complex.exp (s * (t : ℂ))))) := by push_cast; ring
      _ = (2 * ((Real.pi : ℂ) * Complex.exp (2 * (t : ℂ)))) *
            ((Real.pi : ℂ) ^ (-s / 2) / 2 *
              ((2 * ((Real.pi : ℂ) * Complex.exp (2 * (t : ℂ))) - 3) *
                Complex.exp (-((Real.pi : ℂ) * Complex.exp (2 * (t : ℂ)))) *
                ((Real.pi : ℂ) ^ (s / 2) * Complex.exp (s * (t : ℂ))))) := by ring
  rw [hsub]
  have hG1 : ∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (s / 2) * Complex.exp (-(z : ℂ)) = Complex.Gamma (s / 2 + 1) := by
    rw [Complex.Gamma_eq_integral hre1]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    rw [show s / 2 + 1 - 1 = s / 2 by ring, mul_comm, Complex.ofReal_exp]; push_cast; rfl
  have hG2 : ∫ z in Ioi (0 : ℝ), (z : ℂ) ^ (s / 2 + 1) * Complex.exp (-(z : ℂ)) = Complex.Gamma (s / 2 + 2) := by
    rw [Complex.Gamma_eq_integral hre2]
    refine setIntegral_congr_fun measurableSet_Ioi fun z _ => ?_
    rw [show s / 2 + 2 - 1 = s / 2 + 1 by ring, mul_comm, Complex.ofReal_exp]; push_cast; rfl
  have hi1 : IntegrableOn (fun z : ℝ => (z : ℂ) ^ (s / 2) * Complex.exp (-(z : ℂ))) (Ioi 0) :=
    (Complex.GammaIntegral_convergent hre1).congr_fun (fun z _ => by
      dsimp only; rw [show s / 2 + 1 - 1 = s / 2 by ring, mul_comm, Complex.ofReal_exp]; push_cast; rfl)
      measurableSet_Ioi
  have hi2 : IntegrableOn (fun z : ℝ => (z : ℂ) ^ (s / 2 + 1) * Complex.exp (-(z : ℂ))) (Ioi 0) :=
    (Complex.GammaIntegral_convergent hre2).congr_fun (fun z _ => by
      dsimp only; rw [show s / 2 + 2 - 1 = s / 2 + 1 by ring, mul_comm, Complex.ofReal_exp]; push_cast; rfl)
      measurableSet_Ioi
  have hsplit : ∫ z in Ioi (0 : ℝ), ((2 * z - 3) * Real.exp (-z) : ℂ) * (z : ℂ) ^ (s / 2) =
      2 * Complex.Gamma (s / 2 + 2) - 3 * Complex.Gamma (s / 2 + 1) := by
    have heq : EqOn (fun z : ℝ => ((2 * z - 3) * Real.exp (-z) : ℂ) * (z : ℂ) ^ (s / 2))
        (fun z : ℝ => 2 * ((z : ℂ) ^ (s / 2 + 1) * Complex.exp (-(z : ℂ))) -
          3 * ((z : ℂ) ^ (s / 2) * Complex.exp (-(z : ℂ)))) (Ioi 0) := by
      intro z hz
      dsimp only
      have hz0 : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
      rw [Complex.cpow_add _ _ hz0, Complex.cpow_one, Complex.ofReal_exp]
      push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq,
      integral_sub (hi2.const_mul 2) (hi1.const_mul 3),
      integral_const_mul, integral_const_mul, hG2, hG1]
  rw [hsplit]
  have hrec1 : Complex.Gamma (s / 2 + 1) = (s / 2) * Complex.Gamma (s / 2) :=
    Complex.Gamma_add_one (s / 2) (by intro h; have := congrArg Complex.re h; simp at this; linarith)
  have hrec2 : Complex.Gamma (s / 2 + 2) = (s / 2 + 1) * Complex.Gamma (s / 2 + 1) := by
    rw [show s / 2 + 2 = (s / 2 + 1) + 1 by ring]
    exact Complex.Gamma_add_one (s / 2 + 1) (by intro h; have := congrArg Complex.re h; simp at this; linarith)
  rw [hrec2, hrec1]; ring

/-- **Strict non-vanishing of `ĥ(α)` throughout the open critical strip `0 < Re s < 1`.** -/
theorem fourier_hGen_ne_zero (α : ℂ)
    (h0 : 0 < ((1 / 2 : ℂ) + Complex.I * α).re)
    (h1 : ((1 / 2 : ℂ) + Complex.I * α).re < 1) :
    ∫ t : ℝ, (hGen t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) ≠ 0 := by
  rw [fourier_hGen_eq_gamma α h0]
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * α
  have hs0 : s ≠ 0 := by intro h; rw [h] at h0; simp at h0
  have hs1 : s - 1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hpi : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := by
    intro h; have := congrArg norm h
    rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos, norm_zero] at this
    exact (Real.rpow_pos_of_pos Real.pi_pos (-s / 2).re).ne' this
  have hG : Complex.Gamma (s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp [div_ofNat_re]; linarith)
  exact mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero hs0 hs1) (by norm_num)) hpi) hG

/-- Finite inverse theta reconstruction `h_H(t) = ∑_{1 ≤ d ≤ H} (μ(d)/√d) θ_R(t + log d)`. -/
noncomputable def hFinite (H : ℕ) (t : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 H,
    ((ArithmeticFunction.moebius d : ℝ) / Real.sqrt (d : ℝ)) * thetaR (t + Real.log (d : ℝ))

/-- Finite Möbius Dirichlet polynomial `M_H(s) = ∑_{1 ≤ d ≤ H} μ(d) d^{-s}`. -/
noncomputable def moebiusPoly (H : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)

/-- **Exact finite inverse Fourier identity** (zero unjustified infinite swap!):
`∫_ℝ h_H(t) e^{i α t} dt = M_H(s) * ∫_ℝ θ_R(t) e^{i α t} dt` for `s = 1/2 + i α`. -/
theorem fourier_hFinite_eq (H : ℕ) (α : ℂ)
    (hint : Integrable (fun t : ℝ => (thetaR t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)))) :
    let s : ℂ := (1 / 2 : ℂ) + Complex.I * α
    ∫ t : ℝ, (hFinite H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) =
      moebiusPoly H s * ∫ t : ℝ, (thetaR t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) := by
  dsimp only
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * α
  have hterm : ∀ d ∈ Finset.Icc 1 H,
      ∫ t : ℝ, (((ArithmeticFunction.moebius d : ℝ) / Real.sqrt (d : ℝ)) *
          thetaR (t + Real.log (d : ℝ)) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) =
      ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) *
        ∫ t : ℝ, (thetaR t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) := by
    intro d hd
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1
    have hdC0 : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    have hshift : ∫ t : ℝ, (thetaR (t + Real.log (d : ℝ)) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) =
        Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ)) *
          ∫ u : ℝ, (thetaR u : ℂ) * Complex.exp (Complex.I * α * (u : ℂ)) := by
      have hcv := MeasureTheory.integral_add_right_eq_self (μ := volume)
        (fun u : ℝ => (thetaR u : ℂ) * Complex.exp (Complex.I * α * (u : ℂ))) (Real.log (d : ℝ))
      rw [← hcv, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      dsimp only
      rw [mul_left_comm (Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ))),
        ← Complex.exp_add]
      congr 2; push_cast; ring
    have hpow : ((Real.sqrt (d : ℝ) : ℂ))⁻¹ * Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ)) =
        (d : ℂ) ^ (-s) := by
      have hsq : ((Real.sqrt (d : ℝ) : ℂ))⁻¹ = (d : ℂ) ^ (-(1 / 2 : ℂ)) := by
        rw [Complex.cpow_neg]
        congr 1
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hd0.le]
        simp
      have hex : Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ)) = (d : ℂ) ^ (-Complex.I * α) := by
        rw [Complex.cpow_def_of_ne_zero hdC0,
          show (Real.log (d : ℝ) : ℂ) = Complex.log (d : ℂ) by
            rw [Complex.ofReal_log hd0.le, Complex.ofReal_natCast]]
        congr 1; ring
      rw [hsq, hex, ← Complex.cpow_add _ _ hdC0]; congr 1; dsimp [s]; ring
    calc ∫ t : ℝ, (((ArithmeticFunction.moebius d : ℝ) / Real.sqrt (d : ℝ)) *
            thetaR (t + Real.log (d : ℝ)) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))
        = ((ArithmeticFunction.moebius d : ℂ) * (Real.sqrt (d : ℝ) : ℂ)⁻¹) *
            ∫ t : ℝ, (thetaR (t + Real.log (d : ℝ)) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) := by
          rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
          push_cast; ring
      _ = ((ArithmeticFunction.moebius d : ℂ) *
            ((Real.sqrt (d : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ)))) *
            ∫ u : ℝ, (thetaR u : ℂ) * Complex.exp (Complex.I * α * (u : ℂ)) := by rw [hshift]; ring
      _ = ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) *
            ∫ u : ℝ, (thetaR u : ℂ) * Complex.exp (Complex.I * α * (u : ℂ)) := by rw [hpow]
  have hrw : (fun t : ℝ => (hFinite H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))) =
      fun t => ∑ d ∈ Finset.Icc 1 H,
        (((ArithmeticFunction.moebius d : ℝ) / Real.sqrt (d : ℝ)) *
          thetaR (t + Real.log (d : ℝ)) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) := by
    ext t; unfold hFinite; push_cast; rw [Finset.sum_mul]
  rw [hrw, integral_finsetSum]
  · unfold moebiusPoly; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hterm
  · intro d hd
    have h1 := hint.comp_add_right (Real.log (d : ℝ))
    refine (h1.const_mul (((ArithmeticFunction.moebius d : ℝ) / Real.sqrt (d : ℝ) : ℝ) *
      Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ)))).congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; push_cast
    have hexp_c : Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ)) *
        Complex.exp (Complex.I * α * ((t : ℂ) + (Real.log (d : ℝ) : ℂ))) =
        Complex.exp (Complex.I * α * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one (Finset.mem_Icc.mp hd).1
    have hlog : Complex.log (d : ℂ) = (Real.log (d : ℝ) : ℂ) := by
      rw [Complex.ofReal_log hd0.le, Complex.ofReal_natCast]
    rw [← hlog] at hexp_c
    calc ((ArithmeticFunction.moebius d : ℂ) / (Real.sqrt (d : ℝ) : ℂ) *
            Complex.exp (-Complex.I * α * Complex.log (d : ℂ))) *
            ((thetaR (t + Real.log (d : ℝ)) : ℂ) * Complex.exp (Complex.I * α * ((t : ℂ) + Complex.log (d : ℂ))))
        = (ArithmeticFunction.moebius d : ℂ) / (Real.sqrt (d : ℝ) : ℂ) * (thetaR (t + Real.log (d : ℝ)) : ℂ) *
            (Complex.exp (-Complex.I * α * Complex.log (d : ℂ)) *
              Complex.exp (Complex.I * α * ((t : ℂ) + Complex.log (d : ℂ)))) := by ring
      _ = _ := by rw [hexp_c]

/-- Reconstruction defect `r_H(t) = h(t) - h_H(t)`. -/
noncomputable def rDefect (H : ℕ) (t : ℝ) : ℝ := hGen t - hFinite H t

/-- Moving-coordinate boundary-layer profile `B_H(u) = √H * r_H(u - log H)`. -/
noncomputable def boundaryLayer (H : ℕ) (u : ℝ) : ℝ :=
  Real.sqrt (H : ℝ) * rDefect H (u - Real.log (H : ℝ))

/-- Exact moving-coordinate Fourier rescaling:
`∫_ℝ r_H(t) e^{i α t} dt = H^{-s} * ∫_ℝ B_H(u) e^{i α u} du` for `H ≥ 1` and `s = 1/2 + i α`. -/
theorem fourier_rDefect_eq_rescaled {H : ℕ} (hH : 1 ≤ H) (α : ℂ) :
    let s : ℂ := (1 / 2 : ℂ) + Complex.I * α
    ∫ t : ℝ, (rDefect H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) =
      (H : ℂ) ^ (-s) * ∫ u : ℝ, (boundaryLayer H u : ℂ) * Complex.exp (Complex.I * α * (u : ℂ)) := by
  dsimp only
  set s : ℂ := (1 / 2 : ℂ) + Complex.I * α
  have hH0 : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hHC0 : (H : ℂ) ≠ 0 := by exact_mod_cast hH0.ne'
  have hlogH : (Real.log (H : ℝ) : ℂ) = Complex.log (H : ℂ) := by
    rw [Complex.ofReal_log hH0.le, Complex.ofReal_natCast]
  have hcv := MeasureTheory.integral_sub_right_eq_self (μ := volume)
    (fun t : ℝ => (rDefect H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))) (Real.log (H : ℝ))
  rw [← hcv, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only [boundaryLayer]
  have hpow : (H : ℂ) ^ (-s) * (Real.sqrt (H : ℝ) : ℂ) =
      Complex.exp (-Complex.I * α * Complex.log (H : ℂ)) := by
    have hsq : (Real.sqrt (H : ℝ) : ℂ) = (H : ℂ) ^ (1 / 2 : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow hH0.le]; simp
    rw [hsq, ← Complex.cpow_add _ _ hHC0,
      show -s + 1 / 2 = -Complex.I * α by dsimp [s]; ring,
      Complex.cpow_def_of_ne_zero hHC0]
    congr 1; ring
  push_cast
  calc (rDefect H (u - Real.log (H : ℝ)) : ℂ) * Complex.exp (Complex.I * α * ((u : ℂ) - Complex.log (H : ℂ)))
      = (rDefect H (u - Real.log (H : ℝ)) : ℂ) *
          (Complex.exp (-Complex.I * α * Complex.log (H : ℂ)) * Complex.exp (Complex.I * α * (u : ℂ))) := by
        rw [← Complex.exp_add]; congr 2; ring
    _ = (H : ℂ) ^ (-s) * ((Real.sqrt (H : ℝ) : ℂ) * (rDefect H (u - Real.log (H : ℝ)) : ℂ) *
          Complex.exp (Complex.I * α * (u : ℂ))) := by rw [← hpow]; ring

private theorem hFinite_fourier_integrable (H : ℕ) (α : ℂ)
    (hint_θ : Integrable (fun t : ℝ => (thetaR t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)))) :
    Integrable (fun t : ℝ => (hFinite H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))) := by
  have hrw : (fun t : ℝ => (hFinite H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))) =
      fun t => ∑ d ∈ Finset.Icc 1 H,
        (((ArithmeticFunction.moebius d : ℝ) / Real.sqrt (d : ℝ) : ℝ) *
          Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ))) *
        ((thetaR (t + Real.log (d : ℝ)) : ℂ) * Complex.exp (Complex.I * α * ((t + Real.log (d : ℝ) : ℝ) : ℂ))) := by
    ext t; unfold hFinite; push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hexp_c : Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ)) *
        Complex.exp (Complex.I * α * ((t : ℂ) + (Real.log (d : ℝ) : ℂ))) =
        Complex.exp (Complex.I * α * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc ((ArithmeticFunction.moebius d : ℂ) / (Real.sqrt (d : ℝ) : ℂ) *
            (thetaR (t + Real.log (d : ℝ)) : ℂ)) * Complex.exp (Complex.I * α * (t : ℂ))
        = ((ArithmeticFunction.moebius d : ℂ) / (Real.sqrt (d : ℝ) : ℂ) *
            (thetaR (t + Real.log (d : ℝ)) : ℂ)) *
            (Complex.exp (-Complex.I * α * (Real.log (d : ℝ) : ℂ)) *
              Complex.exp (Complex.I * α * ((t : ℂ) + (Real.log (d : ℝ) : ℂ)))) := by rw [hexp_c]
      _ = _ := by push_cast; ring
  rw [hrw]
  exact integrable_finsetSum _ fun d _ => (hint_θ.comp_add_right (Real.log (d : ℝ))).const_mul _

/-- **Conditional zero exclusion via the central boundary layer:**
if `∫_ℝ r_H(t) e^{i α t} dt → 0` as `H → ∞`, then `θ̂_R(α) ≠ 0` throughout `0 < Re(1/2 + i α) < 1`. -/
theorem thetaR_fourier_ne_zero_of_defect_tendsto_zero (α : ℂ)
    (h0 : 0 < ((1 / 2 : ℂ) + Complex.I * α).re)
    (h1 : ((1 / 2 : ℂ) + Complex.I * α).re < 1)
    (hint_h : Integrable (fun t : ℝ => (hGen t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))))
    (hint_θ : Integrable (fun t : ℝ => (thetaR t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))))
    (hdef : Tendsto (fun H : ℕ => ∫ t : ℝ, (rDefect H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)))
      atTop (nhds 0)) :
    ∫ t : ℝ, (thetaR t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) ≠ 0 := by
  intro hzero
  have hfin_zero : ∀ H : ℕ, ∫ t : ℝ, (hFinite H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) = 0 := by
    intro H; rw [fourier_hFinite_eq H α hint_θ, hzero, mul_zero]
  have hconst : ∀ H : ℕ,
      ∫ t : ℝ, (rDefect H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) =
        ∫ t : ℝ, (hGen t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) := by
    intro H
    have hsplit : (fun t : ℝ => (rDefect H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))) =
        fun t => (hGen t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) -
          (hFinite H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) := by
      ext t; unfold rDefect; push_cast; ring
    rw [hsplit, integral_sub hint_h (hFinite_fourier_integrable H α hint_θ), hfin_zero H, sub_zero]
  have hlim_c : Tendsto (fun H : ℕ => ∫ t : ℝ, (rDefect H t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)))
      atTop (nhds (∫ t : ℝ, (hGen t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)))) := by
    simp_rw [hconst]; exact tendsto_const_nhds
  exact fourier_hGen_ne_zero α h0 h1 (tendsto_nhds_unique hlim_c hdef)

/-- **Exact negative control (Section 42):**
under a hypothetical zero `θ̂_R(α₀) = 0`, the rescaled moving-coordinate defect integral
NEVER vanishes: `H^{-s₀} ∫_ℝ B_H(u) e^{i α₀ u} du = ĥ(α₀) ≠ 0` identically for every `H ≥ 1`! -/
theorem negative_control_defect_const (α₀ : ℂ)
    (h0 : 0 < ((1 / 2 : ℂ) + Complex.I * α₀).re)
    (h1 : ((1 / 2 : ℂ) + Complex.I * α₀).re < 1)
    (hint_h : Integrable (fun t : ℝ => (hGen t : ℂ) * Complex.exp (Complex.I * α₀ * (t : ℂ))))
    (hint_θ : Integrable (fun t : ℝ => (thetaR t : ℂ) * Complex.exp (Complex.I * α₀ * (t : ℂ))))
    (hzero : ∫ t : ℝ, (thetaR t : ℂ) * Complex.exp (Complex.I * α₀ * (t : ℂ)) = 0)
    {H : ℕ} (hH : 1 ≤ H) :
    let s₀ : ℂ := (1 / 2 : ℂ) + Complex.I * α₀
    (H : ℂ) ^ (-s₀) * ∫ u : ℝ, (boundaryLayer H u : ℂ) * Complex.exp (Complex.I * α₀ * (u : ℂ)) =
      ∫ t : ℝ, (hGen t : ℂ) * Complex.exp (Complex.I * α₀ * (t : ℂ)) ∧
    ∫ t : ℝ, (hGen t : ℂ) * Complex.exp (Complex.I * α₀ * (t : ℂ)) ≠ 0 := by
  dsimp only
  rw [← fourier_rDefect_eq_rescaled hH α₀]
  refine ⟨?_, fourier_hGen_ne_zero α₀ h0 h1⟩
  have hsplit : (fun t : ℝ => (rDefect H t : ℂ) * Complex.exp (Complex.I * α₀ * (t : ℂ))) =
      fun t => (hGen t : ℂ) * Complex.exp (Complex.I * α₀ * (t : ℂ)) -
        (hFinite H t : ℂ) * Complex.exp (Complex.I * α₀ * (t : ℂ)) := by
    ext t; unfold rDefect; push_cast; ring
  rw [hsplit, integral_sub hint_h (hFinite_fourier_integrable H α₀ hint_θ),
    fourier_hFinite_eq H α₀ hint_θ, hzero, mul_zero, sub_zero]

/-- **Unconditional left-tail bound for the generator `hGen`:**
for any `λ > 0`, `∫_{-∞}^{-M} |hGen(t)| e^{λ t} dt ≤ (6π / (5/2 + λ)) e^{-(5/2 + λ) M}`. -/
theorem left_tail_hGen_bound {lam : ℝ} (hlam : 0 < lam) (M : ℝ) :
    ∫ t in Iic (-M), |hGen t| * Real.exp (lam * t) ≤
      (6 * Real.pi / (5 / 2 + lam)) * Real.exp (-(5 / 2 + lam) * M) := by
  have hpt : ∀ t : ℝ, |hGen t| * Real.exp (lam * t) ≤ 6 * Real.pi * Real.exp ((5 / 2 + lam) * t) := by
    intro t
    calc |hGen t| * Real.exp (lam * t)
        ≤ (6 * Real.pi * Real.exp (5 * t / 2) * Real.exp (-(Real.pi / 2) * Real.exp (2 * t))) * Real.exp (lam * t) :=
          mul_le_mul_of_nonneg_right (abs_hGen_le t) (Real.exp_nonneg _)
      _ ≤ (6 * Real.pi * Real.exp (5 * t / 2) * 1) * Real.exp (lam * t) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, Real.exp_pos (2 * t)])) (by positivity))
            (Real.exp_nonneg _)
      _ = 6 * Real.pi * Real.exp ((5 / 2 + lam) * t) := by
          rw [mul_one, mul_assoc, ← Real.exp_add]; congr 2; ring
  have hneg_int : IntegrableOn (fun t : ℝ => Real.exp ((5 / 2 + lam) * t)) (Iic (-M)) :=
    integrableOn_exp_mul_Iic (by linarith : 0 < 5 / 2 + lam) (-M)
  have hmaj_int : IntegrableOn (fun t : ℝ => 6 * Real.pi * Real.exp ((5 / 2 + lam) * t)) (Iic (-M)) :=
    hneg_int.const_mul (6 * Real.pi)
  have hval : ∫ t in Iic (-M), 6 * Real.pi * Real.exp ((5 / 2 + lam) * t) =
      (6 * Real.pi / (5 / 2 + lam)) * Real.exp (-(5 / 2 + lam) * M) := by
    rw [integral_const_mul]
    have hcv : ∫ t in Iic (-M), Real.exp ((5 / 2 + lam) * t) =
        ∫ u in Ioi M, Real.exp (-(5 / 2 + lam) * u) := by
      have h := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Ioi M) measurableSet_Ioi
        (fun u _ => (hasDerivAt_neg u).hasDerivWithinAt)
        neg_injective.injOn (fun t : ℝ => Real.exp ((5 / 2 + lam) * t))
      have himg : Neg.neg '' Ioi M = Iio (-M) := by
        ext t; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        constructor
        · rintro ⟨u, hu, rfl⟩; linarith
        · intro ht; exact ⟨-t, by linarith, neg_neg t⟩
      rw [himg] at h
      rw [integral_Iic_eq_integral_Iio, h]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      simp [abs_neg, smul_eq_mul]; ring
    rw [hcv, integral_exp_mul_Ioi (by linarith : -(5 / 2 + lam) < 0) M]
    have hpos : (5 / 2 + lam : ℝ) ≠ 0 := by linarith
    field_simp [hpos]
  rw [← hval]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hmaj_int
    (Filter.Eventually.of_forall hpt)

end GreenV7.ThetaInversion
