import Mathlib
import DoubleExponentialCountermodel

/-!
# ArithmeticThetaSeparation — Finite Trapezoid Bound, Möbius Cancellation & Theta Dichotomy

Formalizes the unconditional arithmetic separation between the true Riemann theta kernel `θ_R`
and BOTH countermodel families `θ_{b,0}` and `θ_{b,δ}` (`δ > 0`):
1. Exact finite trapezoid remainder identity and bound `‖ζ(s) - Z_N(s)‖ ≤ D_N(s)` for all
   `0 < Re(s), s ≠ 1`, `N ≥ 1` (proved unconditionally via integration by parts and analytic
   continuation — zero external zeta oracle).
2. Exact finite Möbius-preconditioned Dirichlet cancellation:
   `truncCoeff H N 1 = 1` and `truncCoeff H N k = 0` for all `1 < k ≤ min(H, N)`,
   yielding the general exclusion rule `Re(M_H(s) Z_N(s)) > ‖M_H(s)‖ D_N(s) ⇒ ζ(s) ≠ 0`,
   strictly extending `Re(Z_N(s)) > D_N(s)` into points where `Re(ζ(s)) < 0`.
3. Exact asymptotic dichotomy separating the true Riemann kernel `θ_R` from ALL `(b, d)`
   with `d ≥ 0`: `θ_{b,d}(t) / θ_R(t)` diverges to `+∞` for `0 ≤ d < 2π` and tends to `0`
   for `d ≥ 2π` (even at `d = 2π`, due to the subleading `-10t²` term!).
4. Prime-phase multiplicativity linking Dirichlet modes `n^(-s)` to unique prime factorization,
   and finite Vaughan algebraic identity on `ArithmeticFunction ℤ`.

No claim of a proof of RH, PNT, Mertens, or the unconditional `A11-DIRECT` producer is made.
-/

namespace GreenV5.Arithmetic

open Real Complex MeasureTheory Filter Topology ArithmeticFunction
open scoped BigOperators

noncomputable section

/-! ### 1. Exact Finite Trapezoid Identity and Bound -/

/-- Finite trapezoid approximation to `ζ(s)`:
`Z_N(s) = ∑_{n=1}^N n^(-s) + N^(-s) * (N/(s-1) - 1/2)`. -/
def Z_N (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) +
    (N : ℂ) ^ (-s) * ((N : ℂ) / (s - 1) - 1 / 2)

/-- Rigorous trapezoid remainder bound `D_N(s) = ‖s(s+1)‖ N^(-σ-1) / (8(σ+1))`. -/
def D_N (N : ℕ) (s : ℂ) : ℝ :=
  ‖s * (s + 1)‖ * (N : ℝ) ^ (-s.re - 1) / (8 * (s.re + 1))

/-- Exact trapezoid remainder kernel on `[n, n+1]`. -/
def trapKern (n : ℕ) (x : ℝ) : ℝ :=
  (x - (n : ℝ)) * ((n : ℝ) + 1 - x) / 2

theorem trapKern_nonneg_le {n : ℕ} {x : ℝ} (h1 : (n : ℝ) ≤ x) (h2 : x ≤ (n : ℝ) + 1) :
    0 ≤ trapKern n x ∧ trapKern n x ≤ 1 / 8 := by
  unfold trapKern
  constructor
  · exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
  · nlinarith [sq_nonneg (x - (n : ℝ) - 1 / 2)]

/-- Helper: `HasDerivAt` for `x ↦ (x : ℂ)^w` at `x > 0`. -/
theorem hasDerivAt_ofReal_cpow (w : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (t : ℂ) ^ w) (w * (x : ℂ) ^ (w - 1)) x := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ w) (w * (x : ℂ) ^ (w - 1)) (x : ℂ) := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id (x : ℂ)).cpow_const (Or.inl (by simpa using hx))
  simpa only [Function.comp_def] using h1.comp_ofReal

/-- Single-interval trapezoid identity for `f(x) = x^(-s)` on `[n, n+1]`, `n ≥ 1`. -/
theorem trapezoid_step_identity {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) / 2 -
      ∫ x in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (-s) =
    s * (s + 1) *
      ∫ x in (n : ℝ)..((n : ℝ) + 1), (trapKern n x : ℂ) * (x : ℂ) ^ (-s - 2) := by
  have hpos : ∀ x ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1), 0 < x := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith)] at hx
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hx.1]
  let G : ℝ → ℂ := fun x =>
    (((x - (n : ℝ) - 1 / 2) : ℝ) : ℂ) * (x : ℂ) ^ (-s) -
      ((trapKern n x : ℂ) * s) * (x : ℂ) ^ (-s - 1)
  have hG_deriv : ∀ x ∈ Set.uIcc (n : ℝ) ((n : ℝ) + 1),
      HasDerivAt G
        ((x : ℂ) ^ (-s) + s * (s + 1) * ((trapKern n x : ℂ) * (x : ℂ) ^ (-s - 2))) x := by
    intro x hx
    have hxp := hpos x hx
    have hK_real : HasDerivAt (trapKern n) (-(x - (n : ℝ) - 1 / 2)) x := by
      unfold trapKern
      have ha : HasDerivAt (fun t : ℝ => t - (n : ℝ)) 1 x := by
        simpa only [Pi.sub_def, id_eq, sub_zero] using (hasDerivAt_id x).sub (hasDerivAt_const x (n : ℝ))
      have hb : HasDerivAt (fun t : ℝ => (n : ℝ) + 1 - t) (-1) x := by
        simpa only [Pi.sub_def, id_eq, zero_sub] using (hasDerivAt_const x ((n : ℝ) + 1)).sub (hasDerivAt_id x)
      convert (ha.mul hb).div_const 2 using 1; ring
    have hK : HasDerivAt (fun t : ℝ => (trapKern n t : ℂ))
        ((-(x - (n : ℝ) - 1 / 2) : ℝ) : ℂ) x := hK_real.ofReal_comp
    have hlin_real : HasDerivAt (fun t : ℝ => t - (n : ℝ) - 1 / 2) 1 x := by
      simpa only [Pi.sub_def, id_eq, sub_zero] using
        ((hasDerivAt_id x).sub (hasDerivAt_const x (n : ℝ))).sub (hasDerivAt_const x (1 / 2 : ℝ))
    have hlin : HasDerivAt (fun t : ℝ => (((t - (n : ℝ) - 1 / 2) : ℝ) : ℂ)) 1 x := by
      simpa only [Complex.ofReal_one] using hlin_real.ofReal_comp
    have h1 := hlin.mul (hasDerivAt_ofReal_cpow (-s) hxp)
    have h2 := (hK.mul_const s).mul (hasDerivAt_ofReal_cpow (-s - 1) hxp)
    convert h1.sub h2 using 1
    rw [show -s - 1 - 1 = -s - 2 by ring]
    push_cast; ring
  have hcont_pow : ∀ w : ℂ, ContinuousOn (fun x : ℝ => (x : ℂ) ^ w) (Set.uIcc (n : ℝ) ((n : ℝ) + 1)) := by
    intro w x hx
    exact (hasDerivAt_ofReal_cpow w (hpos x hx)).continuousAt.continuousWithinAt
  have hint1 : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (-s)) MeasureTheory.volume
      (n : ℝ) ((n : ℝ) + 1) := (hcont_pow (-s)).intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun x : ℝ => s * (s + 1) * ((trapKern n x : ℂ) * (x : ℂ) ^ (-s - 2)))
      MeasureTheory.volume (n : ℝ) ((n : ℝ) + 1) := by
    refine ContinuousOn.intervalIntegrable ?_
    exact continuousOn_const.mul ((by unfold trapKern; fun_prop :
      ContinuousOn (fun x : ℝ => (trapKern n x : ℂ)) _).mul (hcont_pow (-s - 2)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul] at hftc
  have hGn : G (n : ℝ) = -((n : ℂ) ^ (-s)) / 2 := by
    dsimp only [G, trapKern]
    push_cast; ring
  have hGn1 : G ((n : ℝ) + 1) = (((n + 1 : ℕ) : ℂ) ^ (-s)) / 2 := by
    dsimp only [G, trapKern]
    push_cast; ring
  rw [hGn, hGn1] at hftc
  linear_combination -hftc

/-- Single-interval norm bound for the trapezoid remainder (`0 < Re(s)`). -/
theorem trapezoid_step_bound {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) / 2 -
      ∫ x in (n : ℝ)..((n : ℝ) + 1), (x : ℂ) ^ (-s)‖ ≤
    ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
      ((n : ℝ) ^ (-s.re - 1) - ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
  rw [trapezoid_step_identity hn s, norm_mul]
  have hpos_int : ∀ x ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), 0 < x := by
    intro x hx
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [hx.1]
  have hbound : ‖∫ x in (n : ℝ)..((n : ℝ) + 1), (trapKern n x : ℂ) * (x : ℂ) ^ (-s - 2)‖ ≤
      ∫ x in (n : ℝ)..((n : ℝ) + 1), (1 / 8 : ℝ) * x ^ (-s.re - 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_ ?_
    · filter_upwards with x hx
      have hxp : 0 < x := hpos_int x ⟨hx.1.le, hx.2⟩
      have hK := trapKern_nonneg_le hx.1.le hx.2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hK.1,
        Complex.norm_cpow_eq_rpow_re_of_pos hxp]
      have hre : (-s - 2).re = -s.re - 2 := by simp
      rw [hre]
      exact mul_le_mul_of_nonneg_right hK.2 (Real.rpow_nonneg hxp.le _)
    · refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun x hx => ?_)
      rw [Set.uIcc_of_le (by linarith)] at hx
      exact Or.inl (hpos_int x hx).ne'
  have hint_eval : ∫ x in (n : ℝ)..((n : ℝ) + 1), (1 / 8 : ℝ) * x ^ (-s.re - 2) =
      (1 / (8 * (s.re + 1))) *
        ((n : ℝ) ^ (-s.re - 1) - ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
    rw [intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ => -(x ^ (-s.re - 1)) / (s.re + 1))
      (f' := fun x : ℝ => x ^ (-s.re - 2))
      (a := (n : ℝ)) (b := (n : ℝ) + 1)
      (fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hxp := hpos_int x hx
        have hd := ((Real.hasDerivAt_rpow_const (Or.inl hxp.ne') (p := -s.re - 1)).neg).div_const
          (s.re + 1)
        convert hd using 1
        rw [show -s.re - 1 - 1 = -s.re - 2 by ring]
        field_simp [show s.re + 1 ≠ 0 by linarith]; ring)
      (ContinuousOn.intervalIntegrable fun x hx => by
        rw [Set.uIcc_of_le (by linarith)] at hx
        exact (ContinuousAt.rpow_const continuousAt_id (Or.inl (hpos_int x hx).ne')).continuousWithinAt)
    rw [hftc]; push_cast
    field_simp [show s.re + 1 ≠ 0 by linarith]
    ring
  rw [hint_eval] at hbound
  calc ‖s * (s + 1)‖ * ‖∫ x in (n : ℝ)..((n : ℝ) + 1), (trapKern n x : ℂ) * (x : ℂ) ^ (-s - 2)‖
      ≤ ‖s * (s + 1)‖ * ((1 / (8 * (s.re + 1))) *
          ((n : ℝ) ^ (-s.re - 1) - ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1))) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
          ((n : ℝ) ^ (-s.re - 1) - ((n + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by ring

/-- Exact remainder term `R_trap N s := ∑' k, trapRemTerm N s k`. -/
def trapRemTerm (N : ℕ) (s : ℂ) (k : ℕ) : ℂ :=
  ((N + k : ℕ) : ℂ) ^ (-s) / 2 + ((N + k + 1 : ℕ) : ℂ) ^ (-s) / 2 -
    ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)

def trapRem (N : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, trapRemTerm N s k

theorem norm_trapRemTerm_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖trapRemTerm N s k‖ ≤
      ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
        (((N + k : ℕ) : ℝ) ^ (-s.re - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := by
  have h1 : trapRemTerm N s k =
      (((N + k : ℕ) : ℂ) ^ (-s) + ((N + k + 1 : ℕ) : ℂ) ^ (-s)) / 2 -
        ∫ x in ((N + k : ℕ) : ℝ)..(((N + k : ℕ) : ℝ) + 1), (x : ℂ) ^ (-s) := by
    unfold trapRemTerm; push_cast; ring
  rw [h1]
  exact trapezoid_step_bound (by omega) hs

theorem summable_telescope_rpow {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    HasSum (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-a) - ((N + k + 1 : ℕ) : ℝ) ^ (-a))
      ((N : ℝ) ^ (-a)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have ht : ∀ m : ℕ,
        ∑ k ∈ Finset.range m, (((N + k : ℕ) : ℝ) ^ (-a) - ((N + k + 1 : ℕ) : ℝ) ^ (-a)) =
          (N : ℝ) ^ (-a) - ((N + m : ℕ) : ℝ) ^ (-a) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [ht]
    have hzero : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℝ) ^ (-a)) atTop (nhds 0) := by
      have h1 : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat N).congr fun m => add_comm m N)
      exact (tendsto_rpow_neg_atTop ha).comp h1
    simpa only [sub_zero] using hzero.const_sub ((N : ℝ) ^ (-a))
  · intro k
    have hpos : (0 : ℝ) < (N + k : ℕ) := by exact_mod_cast (show 0 < N + k by omega)
    have hle : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
    have := Real.rpow_le_rpow_of_nonpos hpos hle (by linarith : -a ≤ 0)
    linarith

/-- Uniform remainder bound `‖trapRem N s‖ ≤ D_N N s` for ALL `0 < s.re`, `N ≥ 1`. -/
theorem norm_trapRem_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    ‖trapRem N s‖ ≤ D_N N s := by
  have htel := summable_telescope_rpow hN (by linarith : 0 < s.re + 1)
  have hmaj : HasSum
      (fun k : ℕ => ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
        (((N + k : ℕ) : ℝ) ^ (-s.re - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re - 1)))
      (D_N N s) := by
    have := htel.mul_left (‖s * (s + 1)‖ / (8 * (s.re + 1)))
    convert this using 1
    · ext k; congr 3 <;> ring
    · unfold D_N; rw [show -(s.re + 1) = -s.re - 1 by ring]; ring
  have hsum_norm : Summable (fun k : ℕ => ‖trapRemTerm N s k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_trapRemTerm_le hN hs) hmaj.summable
  calc ‖trapRem N s‖ ≤ ∑' k : ℕ, ‖trapRemTerm N s k‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
          (((N + k : ℕ) : ℝ) ^ (-s.re - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) :=
        hsum_norm.tsum_le_tsum (norm_trapRemTerm_le hN hs) hmaj.summable
    _ = D_N N s := hmaj.tsum_eq

/-- Exact identity `ζ(s) = Z_N(s) + trapRem N s` on `1 < Re(s)`. -/
theorem riemannZeta_eq_Z_N_add_trapRem_gt_one {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = Z_N N s + trapRem N s := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; norm_num at hs
  have hsre0 : 0 < s.re := by linarith
  have hsum_all : Summable (fun m : ℕ => (m : ℂ) ^ (-s)) :=
    (Complex.summable_one_div_nat_cpow.mpr hs).congr fun m => by rw [Complex.cpow_neg, one_div]
  have hzeta : riemannZeta s = ∑' m : ℕ, (m : ℂ) ^ (-s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    exact tsum_congr fun m => by rw [Complex.cpow_neg, one_div]
  have hpart : ∀ m : ℕ,
      ∑ k ∈ Finset.range m, trapRemTerm N s k =
        (∑ k ∈ Finset.range m, ((N + k + 1 : ℕ) : ℂ) ^ (-s)) +
          (N : ℂ) ^ (-s) / 2 - ((N + m : ℕ) : ℂ) ^ (-s) / 2 -
          (N : ℂ) ^ (-s) * (N : ℂ) / (s - 1) +
          ((N + m : ℕ) : ℂ) ^ (-s) * ((N + m : ℕ) : ℂ) / (s - 1) := by
    intro m
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, add_zero, zero_add]; ring
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      unfold trapRemTerm
      have hint_eq : ∫ x in ((N + m : ℕ) : ℝ)..((N + m + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s) =
          ((N + m + 1 : ℕ) : ℂ) ^ (-s) * ((N + m + 1 : ℕ) : ℂ) / (1 - s) -
            ((N + m : ℕ) : ℂ) ^ (-s) * ((N + m : ℕ) : ℂ) / (1 - s) := by
        have hpos : ∀ x ∈ Set.uIcc ((N + m : ℕ) : ℝ) ((N + m + 1 : ℕ) : ℝ), 0 < x := by
          intro x hx
          have hle : ((N + m : ℕ) : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
          rw [Set.uIcc_of_le hle] at hx
          have h1 : (1 : ℝ) ≤ (N + m : ℕ) := by exact_mod_cast (show 1 ≤ N + m by omega)
          linarith [hx.1]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ => (x : ℂ) ^ (1 - s) / (1 - s))
          (f' := fun x : ℝ => (x : ℂ) ^ (-s))
          (fun x hx => by
            have h1 := (hasDerivAt_ofReal_cpow (1 - s) (hpos x hx)).div_const (1 - s)
            convert h1 using 1
            have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
            rw [show 1 - s - 1 = -s by ring]; field_simp [h1s])
          (ContinuousOn.intervalIntegrable fun x hx =>
            (hasDerivAt_ofReal_cpow (-s) (hpos x hx)).continuousAt.continuousWithinAt)
        rw [hftc]
        have hpow_split : ∀ k : ℕ, 1 ≤ k → (k : ℂ) ^ (1 - s) = (k : ℂ) ^ (-s) * (k : ℂ) := by
          intro k hk
          have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [show (1 - s : ℂ) = -s + 1 by ring, Complex.cpow_add _ _ hk0, Complex.cpow_one]
        push_cast
        have h1 := hpow_split (N + m + 1) (by omega)
        have h2 := hpow_split (N + m) (by omega)
        push_cast at h1 h2
        rw [h1, h2]
      rw [hint_eq]
      have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
      have h1s' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
      field_simp [hs1', h1s']; push_cast; ring
  have hsum_rem : Summable (trapRemTerm N s) := by
    have htel := (summable_telescope_rpow hN (by linarith : 0 < s.re + 1)).mul_left
      (‖s * (s + 1)‖ / (8 * (s.re + 1)))
    refine Summable.of_norm_bounded (g := fun k => ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
      (((N + k : ℕ) : ℝ) ^ (-s.re - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re - 1))) ?_
      (norm_trapRemTerm_le hN hsre0)
    exact htel.summable.congr fun k => by congr 3 <;> ring
  have ht_rem : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, trapRemTerm N s k)
      atTop (nhds (trapRem N s)) := hsum_rem.hasSum.tendsto_sum_nat
  have ht_tail : Tendsto (fun m : ℕ => ∑ k ∈ Finset.range m, ((N + k + 1 : ℕ) : ℂ) ^ (-s))
      atTop (nhds (∑' k : ℕ, ((N + k + 1 : ℕ) : ℂ) ^ (-s))) :=
    (hsum_all.comp_injective (fun a b h => by omega)).hasSum.tendsto_sum_nat
  have ht_b1 : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℂ) ^ (-s) / 2) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℝ) ^ (-s.re) / 2) atTop (nhds 0) := by
      have hcast : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat N).congr fun m => add_comm m N)
      have hpow : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℝ) ^ (-s.re)) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop hsre0).comp hcast
      simpa only [zero_div] using hpow.div_const 2
    refine h1.congr fun m => ?_
    have hmp : (0 : ℝ) < (N + m : ℕ) := by exact_mod_cast (show 0 < N + m by omega)
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hmp,
      Complex.neg_re, Complex.norm_ofNat]
  have ht_b2 : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℂ) ^ (-s) * ((N + m : ℕ) : ℂ) / (s - 1))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℝ) ^ (-(s.re - 1)) / ‖s - 1‖)
        atTop (nhds 0) := by
      have hcast : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat N).congr fun m => add_comm m N)
      have hpow : Tendsto (fun m : ℕ => ((N + m : ℕ) : ℝ) ^ (-(s.re - 1))) atTop (nhds 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < s.re - 1)).comp hcast
      simpa only [zero_div] using hpow.div_const ‖s - 1‖
    refine h1.congr fun m => ?_
    have hmp : (0 : ℝ) < (N + m : ℕ) := by exact_mod_cast (show 0 < N + m by omega)
    rw [norm_div, norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hmp,
      Complex.neg_re, Complex.norm_real, Real.norm_of_nonneg hmp.le]
    congr 1
    rw [show ((N + m : ℕ) : ℝ) ^ (-s.re) * ((N + m : ℕ) : ℝ) =
      ((N + m : ℕ) : ℝ) ^ (-s.re) * ((N + m : ℕ) : ℝ) ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_add hmp]
    congr 1; ring
  have ht_rhs := (((ht_tail.add_const ((N : ℂ) ^ (-s) / 2)).sub ht_b1).sub_const
    ((N : ℂ) ^ (-s) * (N : ℂ) / (s - 1))).add ht_b2
  have hrem_eq : trapRem N s =
      (∑' k : ℕ, ((N + k + 1 : ℕ) : ℂ) ^ (-s)) + (N : ℂ) ^ (-s) / 2 -
        (N : ℂ) ^ (-s) * (N : ℂ) / (s - 1) := by
    have := tendsto_nhds_unique (ht_rem.congr fun m => hpart m) ht_rhs
    simpa only [sub_zero, add_zero] using this
  have hsplit : ∑' m : ℕ, (m : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + ∑' k : ℕ, ((N + k + 1 : ℕ) : ℂ) ^ (-s) := by
    rw [← hsum_all.sum_add_tsum_nat_add (N + 1)]
    congr 1
    · rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < N + 1)]
      have h0 : ((0 : ℕ) : ℂ) ^ (-s) = 0 := by simp [Complex.zero_cpow (neg_ne_zero.mpr hs0)]
      rw [h0, zero_add]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    · refine tsum_congr fun k => ?_; congr 2; omega
  rw [hzeta, hsplit, hrem_eq]
  unfold Z_N
  ring

/-- Helper: `s ↦ ∫ x in a..b, (x : ℂ)^(-s)` is entire for `0 < a ≤ b`. -/
theorem intervalIntegral_cpow_differentiable {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Differentiable ℂ (fun s : ℂ => ∫ x in a..b, (x : ℂ) ^ (-s)) := by
  intro s0
  have hmem : Metric.ball s0 1 ∈ nhds s0 := Metric.ball_mem_nhds s0 zero_lt_one
  have heq : (fun s : ℂ => ∫ x in a..b, (x : ℂ) ^ (-s)) =
      fun s : ℂ => ∫ x in Set.Ioc a b, (x : ℂ) ^ (-s) := by
    ext s; exact intervalIntegral.integral_of_le hab
  rw [heq]
  let L : ℝ := max (|Real.log a|) (|Real.log b|)
  let M : ℝ := L * (1 + max (a ^ (-(s0.re + 1))) (a ^ (-(s0.re - 1))) +
    max (b ^ (-(s0.re + 1))) (b ^ (-(s0.re - 1))))
  have hcont_pow : ∀ s : ℂ, ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.Icc a b) := by
    intro s x hx
    exact (hasDerivAt_ofReal_cpow (-s) (lt_of_lt_of_le ha hx.1)).continuousAt.continuousWithinAt
  have hcont_d : ∀ s : ℂ, ContinuousOn (fun x : ℝ => -Complex.log (x : ℂ) * (x : ℂ) ^ (-s))
      (Set.Icc a b) := by
    intro s x hx
    have hxp : 0 < x := lt_of_lt_of_le ha hx.1
    have hcl : ContinuousAt (fun t : ℝ => Complex.log (t : ℂ)) x := by
      have heq : (fun t : ℝ => Complex.log (t : ℂ)) =ᶠ[nhds x]
          fun t : ℝ => ((Real.log t : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hxp] with t ht
        exact (Complex.ofReal_log (le_of_lt ht)).symm
      exact ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hxp.ne'))).congr heq.symm
    exact (hcl.neg.mul (hasDerivAt_ofReal_cpow (-s) hxp).continuousAt).continuousWithinAt
  have hmem_int : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (-s0)) (Set.Ioc a b) :=
    ((hcont_pow s0).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume.restrict (Set.Ioc a b))
    (F := fun (s : ℂ) (x : ℝ) => (x : ℂ) ^ (-s))
    (F' := fun (s : ℂ) (x : ℝ) => -Complex.log (x : ℂ) * (x : ℂ) ^ (-s))
    (bound := fun _ : ℝ => M) hmem
    (Eventually.of_forall fun s =>
      ((hcont_pow s).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    hmem_int
    (((hcont_d s0).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ?_
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    ?_).2.differentiableAt
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx s hs => ?_
    have hxp : 0 < x := lt_trans ha hx.1
    have hdist : ‖s - s0‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hre_diff : |s.re - s0.re| ≤ 1 := by
      have := Complex.abs_re_le_norm (s - s0); rw [Complex.sub_re] at this; linarith
    have hre_lo : s0.re - 1 ≤ s.re := by linarith [(abs_le.mp hre_diff).1]
    have hre_hi : s.re ≤ s0.re + 1 := by linarith [(abs_le.mp hre_diff).2]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hxp, Complex.neg_re,
      ← Complex.ofReal_log hxp.le, Complex.norm_real, Real.norm_eq_abs]
    have hlog_le : |Real.log x| ≤ L := by
      have h1 : Real.log a ≤ Real.log x := Real.log_le_log ha hx.1.le
      have h2 : Real.log x ≤ Real.log b := Real.log_le_log hxp hx.2
      rw [abs_le]
      exact ⟨by linarith [neg_abs_le (Real.log a), le_max_left |Real.log a| |Real.log b|],
             by linarith [le_abs_self (Real.log b), le_max_right |Real.log a| |Real.log b|]⟩
    have hpow_le : x ^ (-s.re) ≤ 1 +
        max (a ^ (-(s0.re + 1))) (a ^ (-(s0.re - 1))) +
        max (b ^ (-(s0.re + 1))) (b ^ (-(s0.re - 1))) := by
      have hA_nn : 0 ≤ max (a ^ (-(s0.re + 1))) (a ^ (-(s0.re - 1))) :=
        le_max_of_le_left (Real.rpow_nonneg ha.le _)
      have hB_nn : 0 ≤ max (b ^ (-(s0.re + 1))) (b ^ (-(s0.re - 1))) :=
        le_max_of_le_left (Real.rpow_nonneg (lt_of_lt_of_le ha hab).le _)
      by_cases h1x : x ≤ 1
      · by_cases hneg : -s.re ≤ 0
        · have h1 : x ^ (-s.re) ≤ a ^ (-s.re) := Real.rpow_le_rpow_of_nonpos ha hx.1.le hneg
          have h2 : a ^ (-s.re) ≤ max (a ^ (-(s0.re + 1))) (a ^ (-(s0.re - 1))) := by
            rcases le_total a 1 with ha1 | ha1
            · exact (Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)).trans (le_max_left _ _)
            · exact (Real.rpow_le_rpow_of_exponent_le ha1 (by linarith)).trans (le_max_right _ _)
          linarith
        · linarith [Real.rpow_le_one hxp.le h1x (by linarith : 0 ≤ -s.re)]
      · have hx1 : 1 ≤ x := le_of_not_ge h1x
        by_cases hneg : -s.re ≤ 0
        · linarith [Real.rpow_le_one_of_one_le_of_nonpos hx1 hneg]
        · have h1 : x ^ (-s.re) ≤ b ^ (-s.re) := Real.rpow_le_rpow hxp.le hx.2 (by linarith)
          have h2 : b ^ (-s.re) ≤ max (b ^ (-(s0.re + 1))) (b ^ (-(s0.re - 1))) :=
            (Real.rpow_le_rpow_of_exponent_le (hx1.trans hx.2) (by linarith)).trans (le_max_right _ _)
          linarith
    exact mul_le_mul hlog_le hpow_le (Real.rpow_nonneg hxp.le _) (by positivity)
  · refine (ae_restrict_mem measurableSet_Ioc).mono fun x hx s _ => ?_
    have hxp : 0 < x := lt_trans ha hx.1
    have hcp : HasDerivAt (fun w : ℂ => (x : ℂ) ^ (-w))
        ((x : ℂ) ^ (-s) * Complex.log (x : ℂ) * (-1)) s :=
      (hasDerivAt_id s).neg.const_cpow (Or.inl (by simpa using hxp.ne'))
    convert hcp using 1; ring

/-- Helper: `s ↦ (m : ℂ)^(-s)` is entire for `m ≥ 1`. -/
theorem nat_cpow_neg_differentiable {m : ℕ} (hm : 1 ≤ m) :
    Differentiable ℂ (fun s : ℂ => (m : ℂ) ^ (-s)) := by
  intro s
  have hre : 0 < (m : ℂ).re := by
    rw [Complex.natCast_re]; exact_mod_cast (show 0 < m by omega)
  exact (differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl hre)

/-- `trapRem N` is holomorphic on `{s : ℂ | 0 < s.re}` (uniform Weierstrass M-test on bounded strips). -/
theorem trapRem_differentiableOn {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (trapRem N) {s : ℂ | 0 < s.re} := by
  intro s0 hs0
  have hε : 0 < s0.re / 2 := by change 0 < s0.re at hs0; linarith
  let ε := s0.re / 2
  have hε_pos : 0 < ε := hε
  let R := ‖s0‖ + 1
  let U : Set ℂ := {s : ℂ | ε < s.re ∧ ‖s‖ < R}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hs0U : s0 ∈ U := ⟨by dsimp only [ε]; linarith, by dsimp only [R]; linarith⟩
  have hdiff_term : ∀ k : ℕ, DifferentiableOn ℂ (trapRemTerm N · k) U := by
    intro k
    have hint_diff : Differentiable ℂ (fun s : ℂ =>
        ∫ x in ((N + k : ℕ) : ℝ)..((N + k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s)) :=
      intervalIntegral_cpow_differentiable (by exact_mod_cast (show 0 < N + k by omega))
        (by exact_mod_cast (Nat.le_succ _))
    unfold trapRemTerm
    exact ((((nat_cpow_neg_differentiable (show 1 ≤ N + k by omega)).div_const 2).add
      ((nat_cpow_neg_differentiable (show 1 ≤ N + k + 1 by omega)).div_const 2)).sub
      hint_diff).differentiableOn
  let u : ℕ → ℝ := fun k => (R * (R + 1)) / 8 * ((N + k : ℕ) : ℝ) ^ (-ε - 2)
  have hu : Summable u := by
    have hbase : Summable (fun m : ℕ => ((m : ℝ) ^ (ε + 2))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by linarith)
    have hshift : Summable (fun k : ℕ => ((N + k : ℕ) : ℝ) ^ (-ε - 2)) := by
      refine ((summable_nat_add_iff N).mpr hbase).congr fun k => ?_
      rw [show k + N = N + k by omega]
      have : (0 : ℝ) < (N + k : ℕ) := by exact_mod_cast (show 0 < N + k by omega)
      rw [← Real.rpow_neg this.le]; congr 1; ring
    exact hshift.mul_left ((R * (R + 1)) / 8)
  have hle : ∀ (k : ℕ) (s : ℂ), s ∈ U → ‖trapRemTerm N s k‖ ≤ u k := by
    intro k s hs
    have hsε : ε < s.re := hs.1
    have hsr_pos : 0 < s.re + 1 := by linarith
    have h1 := norm_trapRemTerm_le hN (lt_trans hε hsε) k
    have hprod_le : ‖s * (s + 1)‖ ≤ R * (R + 1) := by
      rw [norm_mul]
      exact mul_le_mul hs.2.le ((norm_add_le s 1).trans (by rw [norm_one]; linarith [hs.2]))
        (norm_nonneg _) (by positivity)
    have hgap : ((N + k : ℕ) : ℝ) ^ (-s.re - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re - 1) ≤
        (s.re + 1) * ((N + k : ℕ) : ℝ) ^ (-ε - 2) := by
      have hpos : (0 : ℝ) < (N + k : ℕ) := by exact_mod_cast (show 0 < N + k by omega)
      have hge1 : (1 : ℝ) ≤ (N + k : ℕ) := by exact_mod_cast (show 1 ≤ N + k by omega)
      have hderiv_fn : ∀ x ∈ Set.Icc ((N + k : ℕ) : ℝ) ((N + k + 1 : ℕ) : ℝ),
          HasDerivWithinAt (fun t : ℝ => t ^ (-s.re - 1))
            ((-s.re - 1) * x ^ (-s.re - 2))
            (Set.Icc ((N + k : ℕ) : ℝ) ((N + k + 1 : ℕ) : ℝ)) x := by
        intro x hx
        have h := Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hpos hx.1).ne') (p := -s.re - 1)
        exact (by convert h using 1; rw [show -s.re - 1 - 1 = -s.re - 2 by ring] :
          HasDerivAt (fun t : ℝ => t ^ (-s.re - 1)) ((-s.re - 1) * x ^ (-s.re - 2)) x).hasDerivWithinAt
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun x : ℝ => x ^ (-s.re - 1))
        (f' := fun x : ℝ => (-s.re - 1) * x ^ (-s.re - 2))
        (s := Set.Icc ((N + k : ℕ) : ℝ) ((N + k + 1 : ℕ) : ℝ))
        (C := (s.re + 1) * ((N + k : ℕ) : ℝ) ^ (-ε - 2))
        hderiv_fn
        (fun x hx => by
          have hxp := lt_of_lt_of_le hpos hx.1
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hxp _),
            show -s.re - 1 = -(s.re + 1) by ring, abs_neg, abs_of_pos hsr_pos]
          have hp1 : x ^ (-s.re - 2) ≤ ((N + k : ℕ) : ℝ) ^ (-s.re - 2) :=
            Real.rpow_le_rpow_of_nonpos hpos hx.1 (by linarith)
          have hp2 : ((N + k : ℕ) : ℝ) ^ (-s.re - 2) ≤ ((N + k : ℕ) : ℝ) ^ (-ε - 2) :=
            Real.rpow_le_rpow_of_exponent_le hge1 (by linarith)
          exact mul_le_mul_of_nonneg_left (hp1.trans hp2) hsr_pos.le)
        (convex_Icc _ _)
        (Set.left_mem_Icc.mpr (by exact_mod_cast (Nat.le_succ _)))
        (Set.right_mem_Icc.mpr (by exact_mod_cast (Nat.le_succ _)))
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show ((N + k + 1 : ℕ) : ℝ) - ((N + k : ℕ) : ℝ) = 1
        by push_cast; ring, abs_one, mul_one] at hmvt
      linarith [(abs_le.mp hmvt).1]
    have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
    calc ‖trapRemTerm N s k‖
        ≤ ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
            (((N + k : ℕ) : ℝ) ^ (-s.re - 1) - ((N + k + 1 : ℕ) : ℝ) ^ (-s.re - 1)) := h1
      _ ≤ (R * (R + 1)) / (8 * (s.re + 1)) * ((s.re + 1) * ((N + k : ℕ) : ℝ) ^ (-ε - 2)) :=
          mul_le_mul (div_le_div_of_nonneg_right hprod_le (by linarith)) hgap
            (by
              have hpos : (0 : ℝ) < (N + k : ℕ) := by exact_mod_cast (show 0 < N + k by omega)
              have hle' : ((N + k : ℕ) : ℝ) ≤ ((N + k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ _)
              linarith [Real.rpow_le_rpow_of_nonpos hpos hle' (by linarith : -s.re - 1 ≤ 0)])
            (by positivity)
      _ = u k := by dsimp only [u]; field_simp [hsr_pos.ne']
  have hdiffU : DifferentiableOn ℂ (trapRem N) U :=
    differentiableOn_tsum_of_summable_norm hu hdiff_term hU_open hle
  exact (hdiffU.differentiableAt (hU_open.mem_nhds hs0U)).differentiableWithinAt

/-- Analytic continuation of `riemannZeta s = Z_N N s + trapRem N s` to ALL `0 < Re(s), s ≠ 1`! -/
theorem riemannZeta_eq_Z_N_add_trapRem {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = Z_N N s + trapRem N s := by
  let Ω : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_compl_singleton
  have hΩ_conn : IsPreconnected Ω := by
    have hseg : ∀ {u v : ℂ}, u ∈ Ω → v ∈ Ω →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - (t : ℂ)) * u + (t : ℂ) * v ≠ 1) →
        JoinedIn Ω u v := by
      intro u v hu hv hne1
      refine ⟨⟨⟨fun t => (1 - ((t : ℝ) : ℂ)) * u + ((t : ℝ) : ℂ) * v, by fun_prop⟩,
        by simp, by simp⟩, fun t => ?_⟩
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have hre : 0 < ((1 - ((t : ℝ) : ℂ)) * u + ((t : ℝ) : ℂ) * v).re := by
        simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
          sub_zero, zero_mul]
        have hu1 : 0 < u.re := hu.1
        have hv1 : 0 < v.re := hv.1
        rcases eq_or_lt_of_le ht0 with h0 | h0
        · rw [← h0]; linarith
        · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hu1.le, mul_pos h0 hv1]
      exact ⟨hre, hne1 t t.2⟩
    have hbase : (2 : ℂ) + Complex.I ∈ Ω :=
      ⟨by norm_num, by intro h; have := congrArg Complex.im h; norm_num at this⟩
    have hjoin : ∀ z ∈ Ω, JoinedIn Ω z ((2 : ℂ) + Complex.I) := by
      intro z hz
      by_cases hp : 0 < z.im
      · refine hseg hz hbase fun t ht heq => ?_
        have him := congrArg Complex.im heq
        simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
          Complex.I_im, Complex.im_ofNat, sub_zero, zero_mul, zero_add] at him
        rcases eq_or_lt_of_le ht.1 with h0 | h0
        · rw [← h0] at him; linarith
        · linarith [mul_nonneg (sub_nonneg.mpr ht.2) hp.le, mul_pos h0 (by norm_num : (0 : ℝ) < 1)]
      · by_cases hn : z.im < 0
        · have hm : (2 : ℂ) - Complex.I ∈ Ω :=
            ⟨by norm_num, by intro h; have := congrArg Complex.im h; norm_num at this⟩
          have hj1 : JoinedIn Ω z ((2 : ℂ) - Complex.I) := by
            refine hseg hz hm fun t ht heq => ?_
            have him := congrArg Complex.im heq
            simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.sub_re,
              Complex.one_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_im,
              Complex.I_im, Complex.im_ofNat, sub_zero, zero_mul, zero_sub] at him
            rcases eq_or_lt_of_le ht.1 with h0 | h0
            · rw [← h0] at him; linarith
            · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hn.le,
                mul_pos h0 (by norm_num : (0 : ℝ) < 1)]
          have hj2 : JoinedIn Ω ((2 : ℂ) - Complex.I) ((2 : ℂ) + Complex.I) := by
            refine hseg hm hbase fun t _ heq => ?_
            have hre := congrArg Complex.re heq
            simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
              Complex.I_re, Complex.re_ofNat, sub_zero, zero_mul] at hre
            linarith
          exact hj1.trans hj2
        · have him0 : z.im = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
          have hre_ne : z.re ≠ 1 := fun h => hz.2 (Complex.ext h (by simp [him0]))
          have hm : z + Complex.I ∈ Ω :=
            ⟨by simp [hz.1], by intro h; have := congrArg Complex.im h; simp [him0] at this⟩
          have hj1 : JoinedIn Ω z (z + Complex.I) := by
            refine hseg hz hm fun t _ heq => ?_
            have hre := congrArg Complex.re heq
            simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
              Complex.I_re] at hre
            exact hre_ne (by linarith)
          have hj2 : JoinedIn Ω (z + Complex.I) ((2 : ℂ) + Complex.I) := by
            refine hseg hm hbase fun t _ heq => ?_
            have him := congrArg Complex.im heq
            simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.one_re,
              Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im,
              Complex.I_im, Complex.im_ofNat, him0] at him
            linarith
          exact hj1.trans hj2
    exact (show IsPathConnected Ω from ⟨(2 : ℂ) + Complex.I, hbase, fun z hz => (hjoin z hz).symm⟩).isConnected.isPreconnected
  have hZ_diff : DifferentiableOn ℂ (Z_N N) Ω := by
    intro z hz
    unfold Z_N
    have hsum : DifferentiableAt ℂ (fun w : ℂ => ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) z :=
      DifferentiableAt.fun_sum fun n hn =>
        nat_cpow_neg_differentiable (Finset.mem_Icc.mp hn).1 z
    have htail : DifferentiableAt ℂ
        (fun w : ℂ => (N : ℂ) ^ (-w) * ((N : ℂ) / (w - 1) - 1 / 2)) z :=
      (nat_cpow_neg_differentiable hN z).mul
        (((differentiableAt_const (N : ℂ)).div (differentiableAt_id.sub (differentiableAt_const (1 : ℂ)))
          (sub_ne_zero.mpr hz.2)).sub (differentiableAt_const (1 / 2 : ℂ)))
    exact (hsum.add htail).differentiableWithinAt
  have hR_diff : DifferentiableOn ℂ (fun z => Z_N N z + trapRem N z) Ω :=
    hZ_diff.add ((trapRem_differentiableOn hN).mono fun _ hz => hz.1)
  have hζ_diff : DifferentiableOn ℂ riemannZeta Ω :=
    fun z hz => (differentiableAt_riemannZeta hz.2).differentiableWithinAt
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (hζ_diff.analyticOnNhd hΩ_open) (hR_diff.analyticOnNhd hΩ_open) hΩ_conn
    (z₀ := (2 : ℂ)) ⟨by norm_num, by norm_num⟩ ?_
  · exact hEq ⟨hs, hs1⟩
  · filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact riemannZeta_eq_Z_N_add_trapRem_gt_one hN hz

/-- **Unconditional trapezoid error bound** `‖ζ(s) - Z_N(s)‖ ≤ D_N(s)` for ALL `0 < Re(s), s ≠ 1`! -/
theorem trapezoid_error_bound {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - Z_N N s‖ ≤ D_N N s := by
  rw [riemannZeta_eq_Z_N_add_trapRem hN hs hs1, add_sub_cancel_left]
  exact norm_trapRem_le hN hs

/-- Special case on `1 < Re(s)`. -/
theorem trapezoid_error_bound_gt_one {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s - Z_N N s‖ ≤ D_N N s :=
  trapezoid_error_bound hN (by linarith) (fun h => by rw [h] at hs; norm_num at hs)

/-! ### 2. Exact Finite Möbius Preconditioning & Exclusion Rule -/

/-- Prime-phase multiplicativity: `n ↦ n^(-s)` splits across factors `m, n ≥ 1`. -/
theorem nat_cpow_neg_mul {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (s : ℂ) :
    ((m * n : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
  have hmp : (0 : ℝ) < m := by exact_mod_cast hm
  have hnp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n]
  have h1 := Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hmp hnp).ne') (-s)
  have h2 := Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hmp.ne') (-s)
  have h3 := Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hnp.ne') (-s)
  rw [← Complex.ofReal_mul, h1, h2, h3, ← Complex.exp_add, ← add_mul,
    Complex.ofReal_mul, Complex.log_ofReal_mul hmp (Complex.ofReal_ne_zero.mpr hnp.ne'),
    Complex.ofReal_log hmp.le]

/-- Truncated Möbius Dirichlet polynomial `M_H(s) = ∑_{d=1}^H μ(d) d^(-s)`. -/
def moebiusPoly (H : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)

/-- Truncated Dirichlet product coefficient `c_{H,N}(k) = ∑_{d|k, 1≤d≤H, k/d≤N} μ(d)`. -/
def truncCoeff (H N k : ℕ) : ℤ :=
  ∑ d ∈ Finset.Icc 1 H, if d ∣ k ∧ k / d ≤ N then ArithmeticFunction.moebius d else 0

/-- Exact multiplication expansion `M_H(s) * ∑_{n=1}^N n^(-s) = ∑_{k=1}^{HN} c_{H,N}(k) k^(-s)`. -/
theorem moebius_mul_dirichlet_eq (H N : ℕ) (s : ℂ) :
    moebiusPoly H s * (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) =
      ∑ k ∈ Finset.Icc 1 (H * N), (truncCoeff H N k : ℂ) * (k : ℂ) ^ (-s) := by
  unfold moebiusPoly truncCoeff
  rw [Finset.sum_mul]
  calc ∑ d ∈ Finset.Icc 1 H,
          (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
            ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)
      = ∑ d ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.moebius d : ℂ) * ((d * n : ℕ) : ℂ) ^ (-s) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [nat_cpow_neg_mul (Finset.mem_Icc.mp hd).1 (Finset.mem_Icc.mp hn).1 s]; ring
    _ = ∑ d ∈ Finset.Icc 1 H, ∑ k ∈ Finset.Icc 1 (H * N),
          (if d ∣ k ∧ k / d ≤ N then (ArithmeticFunction.moebius d : ℂ) else 0) *
            (k : ℂ) ^ (-s) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
        have hd_le : d ≤ H := (Finset.mem_Icc.mp hd).2
        symm
        calc ∑ k ∈ Finset.Icc 1 (H * N),
                (if d ∣ k ∧ k / d ≤ N then (ArithmeticFunction.moebius d : ℂ) else 0) *
                  (k : ℂ) ^ (-s)
            = ∑ k ∈ (Finset.Icc 1 (H * N)).filter (fun k => d ∣ k ∧ k / d ≤ N),
                (ArithmeticFunction.moebius d : ℂ) * (k : ℂ) ^ (-s) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun k _ => ?_; split_ifs <;> simp
          _ = ∑ n ∈ Finset.Icc 1 N,
                (ArithmeticFunction.moebius d : ℂ) * ((d * n : ℕ) : ℂ) ^ (-s) := by
              refine Finset.sum_nbij (fun k => k / d) ?_ ?_ ?_ ?_
              · intro k hk
                simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
                refine ⟨?_, hk.2.2⟩
                obtain ⟨q, rfl⟩ := hk.2.1
                rw [Nat.mul_div_cancel_left q hd_pos]
                by_contra hq
                have : q = 0 := by omega
                subst this; simp at hk
              · intro k₁ hk₁ k₂ hk₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hk₁ hk₂
                dsimp only at heq
                rw [← Nat.mul_div_cancel' hk₁.2.1, ← Nat.mul_div_cancel' hk₂.2.1, heq]
              · intro n hn
                have hn' := Finset.mem_Icc.mp (Finset.mem_coe.mp hn)
                refine ⟨d * n, ?_, Nat.mul_div_cancel_left n hd_pos⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
                refine ⟨⟨Nat.mul_pos hd_pos hn'.1, Nat.mul_le_mul hd_le hn'.2⟩,
                  dvd_mul_right d n, ?_⟩
                rw [Nat.mul_div_cancel_left n hd_pos]; exact hn'.2
              · intro k hk
                simp only [Finset.mem_filter] at hk
                rw [Nat.mul_div_cancel' hk.2.1]
    _ = ∑ k ∈ Finset.Icc 1 (H * N), (truncCoeff H N k : ℂ) * (k : ℂ) ^ (-s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_mul]; congr 1
        rw [truncCoeff, Int.cast_sum]
        refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> simp

/-- Constant term `c_{H,N}(1) = 1` for `H ≥ 1, N ≥ 1`. -/
theorem truncCoeff_one {H N : ℕ} (hH : 1 ≤ H) (hN : 1 ≤ N) :
    truncCoeff H N 1 = 1 := by
  unfold truncCoeff
  rw [Finset.sum_eq_single 1]
  · simp [hN]
  · intro d hd hd1
    have hnd : ¬ (d ∣ 1) := fun h => hd1 (Nat.dvd_one.mp h)
    simp [hnd]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hH⟩) h

/-- **Exact finite Möbius cancellation**: for EVERY `1 < k ≤ min(H, N)`, `c_{H,N}(k) = 0`! -/
theorem truncCoeff_eq_zero {H N k : ℕ} (hk1 : 1 < k) (hk : k ≤ min H N) :
    truncCoeff H N k = 0 := by
  unfold truncCoeff
  have hkH : k ≤ H := hk.trans (min_le_left _ _)
  have hkN : k ≤ N := hk.trans (min_le_right _ _)
  have heq : (∑ d ∈ Finset.Icc 1 H, if d ∣ k ∧ k / d ≤ N then ArithmeticFunction.moebius d else 0) =
      ∑ d ∈ k.divisors, ArithmeticFunction.moebius d := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd, _⟩; exact ⟨hd, by omega⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hkH⟩,
        hd, (Nat.div_le_self k d).trans hkN⟩
  rw [heq]
  have hmul : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k = 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
    simp [show k ≠ 1 by omega]
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d q =>
    ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) q)] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Nat.mem_divisors.mp hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (by omega)
  have hq : k / d ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (by omega) hd'.1) hd_pos; omega
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right hq, Nat.cast_one, mul_one]

/-- **General Möbius-Preconditioned Exclusion Rule**:
If `‖ζ(s) - Z_N(s)‖ ≤ D_N(s)` and `Re(M_H(s) * Z_N(s)) > ‖M_H(s)‖ * D_N(s)`, then `ζ(s) ≠ 0`! -/
theorem zeta_ne_zero_of_moebius_trapezoid
    {H N : ℕ} {s : ℂ}
    (hrem : ‖riemannZeta s - Z_N N s‖ ≤ D_N N s)
    (hpos : ‖moebiusPoly H s‖ * D_N N s < (moebiusPoly H s * Z_N N s).re) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hdiff : ‖moebiusPoly H s * riemannZeta s - moebiusPoly H s * Z_N N s‖ ≤
      ‖moebiusPoly H s‖ * D_N N s := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left hrem (norm_nonneg _)
  rw [hz, mul_zero, zero_sub, norm_neg] at hdiff
  have hre : (moebiusPoly H s * Z_N N s).re ≤ ‖moebiusPoly H s * Z_N N s‖ :=
    Complex.re_le_norm _
  linarith

/-- Unpreconditioned special case (`H = 1`, `M_1(s) = 1`). -/
theorem zeta_ne_zero_of_trapezoid_re {N : ℕ} {s : ℂ}
    (hrem : ‖riemannZeta s - Z_N N s‖ ≤ D_N N s)
    (hpos : D_N N s < (Z_N N s).re) :
    riemannZeta s ≠ 0 := by
  have hM1 : moebiusPoly 1 s = 1 := by simp [moebiusPoly]
  exact zeta_ne_zero_of_moebius_trapezoid (H := 1) hrem (by simpa [hM1] using hpos)

/-- Connection to Revision 4's Arb box certificate (`Re Z_256 > 25/12`, `D_256 ≤ 1/12 ⇒ Re ζ > 2`). -/
theorem riemannZeta_re_gt_two_of_box {N : ℕ} {s : ℂ}
    (hrem : ‖riemannZeta s - Z_N N s‖ ≤ D_N N s)
    (hZ : 25 / 12 < (Z_N N s).re) (hD : D_N N s ≤ 1 / 12) :
    2 < (riemannZeta s).re ∧ riemannZeta s ≠ 0 := by
  have hre_diff : |(riemannZeta s).re - (Z_N N s).re| ≤ 1 / 12 := by
    calc |(riemannZeta s).re - (Z_N N s).re|
        = |(riemannZeta s - Z_N N s).re| := by simp
      _ ≤ ‖riemannZeta s - Z_N N s‖ := Complex.abs_re_le_norm _
      _ ≤ D_N N s := hrem
      _ ≤ 1 / 12 := hD
  have hgt : 2 < (riemannZeta s).re := by linarith [(abs_le.mp hre_diff).1]
  exact ⟨hgt, fun hz => by rw [hz, Complex.zero_re] at hgt; norm_num at hgt⟩

/-! ### 3. Exact Asymptotic Dichotomy: `θ_R` vs ALL `(b, d)` with `d ≥ 0` -/

/-- The true Riemann theta kernel `θ_R(t)`. -/
def thetaR (t : ℝ) : ℝ :=
  Real.pi * Real.exp (9 * t / 2) *
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 *
      (2 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t))

theorem thetaR_term_nonneg {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 *
      (2 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) := by
  have h1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    nlinarith
  have h2 : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  exact mul_nonneg (mul_nonneg (by positivity) (by nlinarith)) (Real.exp_nonneg _)

/-- Helper bound: `m^4 * exp(-m) ≤ 24` for all `m : ℝ ≥ 0`. -/
theorem pow4_exp_neg_le (m : ℝ) (hm : 0 ≤ m) : m ^ 4 * Real.exp (-m) ≤ 24 := by
  have h := Real.pow_div_factorial_le_exp m hm 4
  have h1 : m ^ 4 ≤ 24 * Real.exp m := by
    have hfp : (4 : ℕ).factorial = 24 := by decide
    rw [hfp] at h
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 24)).mp h |>.trans_eq (mul_comm _ _)
  calc m ^ 4 * Real.exp (-m) ≤ (24 * Real.exp m) * Real.exp (-m) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
    _ = 24 * (Real.exp m * Real.exp (-m)) := by ring
    _ = 24 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

theorem thetaR_summable {t : ℝ} (ht : 0 ≤ t) :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 *
      (2 * Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
      Real.exp (-Real.pi * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t))) := by
  have hE : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  let r := Real.exp (-1)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  refine Summable.of_nonneg_of_le (thetaR_term_nonneg ht) (fun n => ?_)
    ((summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left (48 * Real.pi))
  set m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm1 : 1 ≤ m := by dsimp only [m]; exact_mod_cast Nat.succ_pos n
  have hfactor : m ^ 2 * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) ≤ 2 * Real.pi * m ^ 4 := by
    have : 0 ≤ 3 * Real.exp (-2 * t) := by positivity
    nlinarith [sq_nonneg m]
  have hexp_le : Real.exp (-Real.pi * m ^ 2 * Real.exp (2 * t)) ≤
      Real.exp (-m) * Real.exp (-n) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hpi : 3 < Real.pi := Real.pi_gt_three
    have hm2 : m ≤ m ^ 2 := by nlinarith
    have hmn : (n : ℝ) ≤ m := by dsimp only [m]; push_cast; linarith
    have h1 : m ^ 2 ≤ m ^ 2 * Real.exp (2 * t) := le_mul_of_one_le_right (sq_nonneg m) hE
    nlinarith
  have hpow : m ^ 4 * Real.exp (-m) ≤ 24 := pow4_exp_neg_le m (by linarith)
  calc m ^ 2 * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) *
          Real.exp (-Real.pi * m ^ 2 * Real.exp (2 * t))
      ≤ (2 * Real.pi * m ^ 4) * (Real.exp (-m) * Real.exp (-n)) :=
        mul_le_mul hfactor hexp_le (Real.exp_nonneg _) (by positivity)
    _ = 2 * Real.pi * (m ^ 4 * Real.exp (-m)) * Real.exp (-n) := by ring
    _ ≤ 2 * Real.pi * 24 * r ^ n := by
        have hgeom : Real.exp (-n) = r ^ n := by
          dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hgeom]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = 48 * Real.pi * r ^ n := by ring

/-- Leading-mode lower bound for `thetaR` (`t ≥ 0`). -/
theorem thetaR_lower {t : ℝ} (ht : 0 ≤ t) :
    Real.pi * (2 * Real.pi - 3) * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) ≤ thetaR t := by
  unfold thetaR
  have h0 := (thetaR_summable ht).le_tsum 0 (fun n _ => thetaR_term_nonneg ht n)
  have ht0 : (2 * Real.pi - 3) * Real.exp (-Real.pi * Real.exp (2 * t)) ≤
      ((0 + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
        Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) := by
    have he : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    simp only [zero_add, Nat.cast_one, one_pow, one_mul, mul_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  calc Real.pi * (2 * Real.pi - 3) * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t))
      = Real.pi * Real.exp (9 * t / 2) *
          ((2 * Real.pi - 3) * Real.exp (-Real.pi * Real.exp (2 * t))) := by
        rw [show 9 * t / 2 - Real.pi * Real.exp (2 * t) =
          9 * t / 2 + -Real.pi * Real.exp (2 * t) by ring, Real.exp_add]; ring
    _ ≤ Real.pi * Real.exp (9 * t / 2) * _ :=
        mul_le_mul_of_nonneg_left (ht0.trans h0) (by positivity)

/-- Two-sided upper bound for `thetaR` (`t ≥ 0`). -/
theorem thetaR_upper {t : ℝ} (ht : 0 ≤ t) :
    thetaR t ≤ 192 * Real.pi ^ 2 * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) := by
  unfold thetaR
  have hE : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith)
  let r := Real.exp (-1)
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom_sum : ∑' n : ℕ, r ^ n ≤ 2 := by
    rw [tsum_geometric_of_lt_one (Real.exp_nonneg _) hr_lt]
    have hre : r ≤ 1 / 2 := by
      dsimp only [r]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [inv_le_comm₀ (by linarith) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsum_s := thetaR_summable ht
  rw [hsum_s.tsum_eq_zero_add]
  have ht0 : ((0 + 1 : ℕ) : ℝ) ^ 2 *
      (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
      Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) ≤
      2 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) := by
    simp only [zero_add, Nat.cast_one, one_pow, one_mul, mul_one]
    have : 0 ≤ 3 * Real.exp (-2 * t) := by positivity
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
  have htail_pt : ∀ k : ℕ,
      ((k + 1 + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
        Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) ≤
      48 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) * r ^ k := by
    intro k
    set m : ℝ := ((k + 1 + 1 : ℕ) : ℝ)
    have hm2 : 2 ≤ m := by dsimp only [m]; exact_mod_cast (show 2 ≤ k + 2 by omega)
    have hfactor : m ^ 2 * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) ≤ 2 * Real.pi * m ^ 4 := by
      have : 0 ≤ 3 * Real.exp (-2 * t) := by positivity
      nlinarith [sq_nonneg m]
    have hexp_le : Real.exp (-Real.pi * m ^ 2 * Real.exp (2 * t)) ≤
        Real.exp (-Real.pi * Real.exp (2 * t)) * (Real.exp (-m) * Real.exp (-k)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hmk : (k : ℝ) ≤ m := by dsimp only [m]; push_cast; linarith
      have hsq : m ≤ m ^ 2 - 1 := by nlinarith
      have h1 : m ^ 2 - 1 ≤ (m ^ 2 - 1) * Real.exp (2 * t) :=
        le_mul_of_one_le_right (by nlinarith) hE
      nlinarith
    have hpow := pow4_exp_neg_le m (by linarith)
    calc m ^ 2 * (2 * Real.pi * m ^ 2 - 3 * Real.exp (-2 * t)) *
            Real.exp (-Real.pi * m ^ 2 * Real.exp (2 * t))
        ≤ (2 * Real.pi * m ^ 4) *
            (Real.exp (-Real.pi * Real.exp (2 * t)) * (Real.exp (-m) * Real.exp (-k))) :=
          mul_le_mul hfactor hexp_le (Real.exp_nonneg _) (by positivity)
      _ = 2 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) *
            (m ^ 4 * Real.exp (-m)) * Real.exp (-k) := by ring
      _ ≤ 2 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) * 24 * r ^ k := by
          have hg : Real.exp (-k) = r ^ k := by dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
          rw [hg]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
      _ = 48 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) * r ^ k := by ring
  have htail_sum : ∑' k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
        Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) ≤
      96 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) := by
    have hmaj := (summable_geometric_of_lt_one (Real.exp_nonneg _) hr_lt).mul_left
      (48 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)))
    calc _ ≤ ∑' k : ℕ, 48 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) * r ^ k :=
          (hsum_s.comp_injective Nat.succ_injective).tsum_le_tsum htail_pt hmaj
      _ = 48 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) * ∑' k : ℕ, r ^ k :=
          tsum_mul_left
      _ ≤ 48 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) * 2 :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ = 96 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) := by ring
  have hcomb : ((0 + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
        Real.exp (-Real.pi * ((0 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) +
      ∑' k : ℕ, ((k + 1 + 1 : ℕ) : ℝ) ^ 2 *
        (2 * Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 - 3 * Real.exp (-2 * t)) *
        Real.exp (-Real.pi * ((k + 1 + 1 : ℕ) : ℝ) ^ 2 * Real.exp (2 * t)) ≤
      192 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) := by
    have hpos_pe : 0 ≤ Real.pi * Real.exp (-Real.pi * Real.exp (2 * t)) := by positivity
    linarith [ht0, htail_sum]
  calc Real.pi * Real.exp (9 * t / 2) * _
      ≤ Real.pi * Real.exp (9 * t / 2) *
          (192 * Real.pi * Real.exp (-Real.pi * Real.exp (2 * t))) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = 192 * Real.pi ^ 2 * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t)) := by
        rw [show 9 * t / 2 - Real.pi * Real.exp (2 * t) =
          9 * t / 2 + -Real.pi * Real.exp (2 * t) by ring, Real.exp_add]; ring

/-- Helper: `c * exp(2t) - 10t² - a*t → +∞` as `t → +∞` for any `c > 0, a : ℝ`. -/
theorem tendsto_exp_two_sub_quad_atTop {c a : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => c * Real.exp (2 * t) - 10 * t ^ 2 - a * t) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id (α := ℝ))
  filter_upwards [eventually_ge_atTop (max 1 (2 * (11 + |a|) / c))] with t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have htM : 2 * (11 + |a|) / c ≤ t := (le_max_right _ _).trans ht
  have hcm : 2 * (11 + |a|) ≤ c * t := by
    rw [div_le_iff₀ hc] at htM; linarith
  have hdom : (2 * t) ^ 4 / 24 ≤ Real.exp (2 * t) := by
    have h := Real.pow_div_factorial_le_exp (2 * t) (by linarith) 4
    have hfp : (4 : ℕ).factorial = 24 := by decide
    rwa [hfp] at h
  have hlin : (2 * t) ^ 4 / 24 = (2 / 3 : ℝ) * t ^ 4 := by ring
  rw [hlin] at hdom
  have hcoef : 11 + |a| ≤ 2 * c / 3 * t := by
    have : 0 ≤ 11 + |a| := by positivity
    linarith
  have ha_bd : a * t ≤ |a| * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (le_abs_self a) (by linarith : 0 ≤ t)
    have h2 : |a| * t ≤ |a| * t ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg a)
    exact h1.trans h2
  have ht23 : t ^ 2 ≤ t ^ 3 := by nlinarith [sq_nonneg t]
  have hmain : (11 + |a|) * t ^ 2 ≤ c * ((2 / 3 : ℝ) * t ^ 4) := by
    calc (11 + |a|) * t ^ 2 ≤ (2 * c / 3 * t) * t ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
      _ ≤ (2 * c / 3 * t) * t ^ 3 :=
          mul_le_mul_of_nonneg_left ht23 (by positivity)
      _ = c * ((2 / 3 : ℝ) * t ^ 4) := by ring
  have hce : c * ((2 / 3 : ℝ) * t ^ 4) ≤ c * Real.exp (2 * t) :=
    mul_le_mul_of_nonneg_left hdom hc.le
  change t ≤ c * Real.exp (2 * t) - 10 * t ^ 2 - a * t
  have hsq : t ≤ t ^ 2 := by nlinarith
  linarith

/-- **Complete asymptotic dichotomy**: NO parameter pair `(b, d)` with `d ≥ 0` in either
countermodel family (`d = 0` Gaussian-cosh or `d > 0` doubly exponential) matches `θ_R`:
- For `0 ≤ d < 2π` (including ALL `0 ≤ d ≤ 1/4`), `θ_{b,d}(t) / θ_R(t) → +∞`.
- For `d ≥ 2π` (even at `d = 2π`, due to `-10t²`!), `θ_{b,d}(t) / θ_R(t) → 0`. -/
theorem ratio_dichotomy_lt_two_pi {b d : ℝ} (hd0 : 0 ≤ d) (hd1 : d < 2 * Real.pi) :
    Tendsto (fun t : ℝ => GreenV5.DoubleExp.profile b d t / thetaR t) atTop atTop := by
  have hc : 0 < Real.pi - d / 2 := by linarith
  have hpoly : Tendsto (fun t : ℝ =>
      (Real.pi - d / 2) * Real.exp (2 * t) - 10 * t ^ 2 - 9 * t / 2 - d / 2) atTop atTop :=
    ((tendsto_exp_two_sub_quad_atTop (a := 9 / 2) hc).atTop_add
      (tendsto_const_nhds (x := -(d / 2)))).congr (fun t => by ring)
  have hlow : Tendsto (fun t : ℝ => (1 / (192 * Real.pi ^ 2)) *
      Real.exp ((Real.pi - d / 2) * Real.exp (2 * t) - 10 * t ^ 2 - 9 * t / 2 - d / 2))
      atTop atTop :=
    (Real.tendsto_exp_atTop.comp hpoly).const_mul_atTop (by positivity)
  refine tendsto_atTop_mono' atTop ?_ hlow
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hlo := GreenV5.DoubleExp.double_exp_lower hd0 t (b := b)
  have hup := thetaR_upper ht
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have htr_pos : 0 < thetaR t :=
    lt_of_lt_of_le (mul_pos (mul_pos Real.pi_pos (by linarith)) (Real.exp_pos _)) (thetaR_lower ht)
  rw [abs_of_nonneg ht] at hlo
  calc (1 / (192 * Real.pi ^ 2)) *
          Real.exp ((Real.pi - d / 2) * Real.exp (2 * t) - 10 * t ^ 2 - 9 * t / 2 - d / 2)
      = Real.exp (-(d / 2) * Real.exp (2 * t) - d / 2 - 10 * t ^ 2) /
          (192 * Real.pi ^ 2 * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t))) := by
        rw [show (Real.pi - d / 2) * Real.exp (2 * t) - 10 * t ^ 2 - 9 * t / 2 - d / 2 =
          (-(d / 2) * Real.exp (2 * t) - d / 2 - 10 * t ^ 2) -
          (9 * t / 2 - Real.pi * Real.exp (2 * t)) by ring, Real.exp_sub]
        ring
    _ ≤ GreenV5.DoubleExp.profile b d t / thetaR t :=
        div_le_div₀ (GreenV5.DoubleExp.profile_pos b d t).le hlo htr_pos hup

theorem ratio_dichotomy_ge_two_pi {b d : ℝ} (hd : 2 * Real.pi ≤ d) :
    Tendsto (fun t : ℝ => GreenV5.DoubleExp.profile b d t / thetaR t) atTop (nhds 0) := by
  have hd0 : 0 ≤ d := by linarith [Real.pi_pos]
  have hlim : Tendsto (fun t : ℝ => (2 / (Real.pi * (2 * Real.pi - 3))) * Real.exp (-t))
      atTop (nhds 0) := by
    have h := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul
      (2 / (Real.pi * (2 * Real.pi - 3)))
    simpa only [Function.comp_def, mul_zero] using h
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hup := GreenV5.DoubleExp.double_exp_upper hd0 t (b := b)
  have hlo := thetaR_lower ht
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hden_pos : 0 < Real.pi * (2 * Real.pi - 3) := mul_pos Real.pi_pos (by linarith)
  have htr_pos : 0 < thetaR t := lt_of_lt_of_le (mul_pos hden_pos (Real.exp_pos _)) hlo
  rw [abs_of_nonneg ht] at hup
  rw [Real.norm_of_nonneg (div_nonneg (GreenV5.DoubleExp.profile_pos b d t).le htr_pos.le)]
  calc GreenV5.DoubleExp.profile b d t / thetaR t
      ≤ (2 * Real.exp (-(d / 2) * Real.exp (2 * t) - 10 * t ^ 2 + t)) /
          (Real.pi * (2 * Real.pi - 3) * Real.exp (9 * t / 2 - Real.pi * Real.exp (2 * t))) :=
        div_le_div₀ (by positivity) hup (mul_pos hden_pos (Real.exp_pos _)) hlo
    _ = (2 / (Real.pi * (2 * Real.pi - 3))) *
          Real.exp ((Real.pi - d / 2) * Real.exp (2 * t) - 10 * t ^ 2 - 7 * t / 2) := by
        rw [mul_div_mul_comm, ← Real.exp_sub]; congr 2; ring
    _ ≤ (2 / (Real.pi * (2 * Real.pi - 3))) * Real.exp (-t) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have h1 : (Real.pi - d / 2) * Real.exp (2 * t) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.exp_nonneg _)
        nlinarith

/-- **No parameter choice `(b, d)` (`d ≥ 0`) in either countermodel family is asymptotically
comparable to `θ_R`!** -/
theorem no_countermodel_comparable_to_thetaR {b d : ℝ} (hd : 0 ≤ d) :
    ¬ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ t : ℝ, 0 ≤ t →
      C₁ ≤ GreenV5.DoubleExp.profile b d t / thetaR t ∧
      GreenV5.DoubleExp.profile b d t / thetaR t ≤ C₂ := by
  rintro ⟨C₁, C₂, hC₁, _, hbd⟩
  by_cases hlt : d < 2 * Real.pi
  · have hdiv := ratio_dichotomy_lt_two_pi hd hlt (b := b)
    obtain ⟨t, ht0, hgt⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hdiv.eventually_gt_atTop C₂)).exists
    linarith [(hbd t ht0).2]
  · have hzero := ratio_dichotomy_ge_two_pi (not_lt.mp hlt) (b := b)
    obtain ⟨t, ht0, hlt'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
      (hzero.eventually (gt_mem_nhds hC₁))).exists
    linarith [(hbd t ht0).1]

/-- Vaughan algebraic decomposition in the Dirichlet convolution ring:
`μ = 2a - a*a*ζ + (μ - a)*(μ - a)*ζ` (exact identity using only `μ*ζ = 1`). -/
theorem vaughan_dirichlet_identity (a : ArithmeticFunction ℤ) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℤ) =
      2 * a - a * a * ArithmeticFunction.zeta +
        ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) - a) *
          ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) - a) * ArithmeticFunction.zeta := by
  have h : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * ArithmeticFunction.zeta = 1 :=
    ArithmeticFunction.moebius_mul_coe_zeta
  have hexp : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) - a) *
      ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) - a) =
      ArithmeticFunction.moebius * ArithmeticFunction.moebius -
        2 * (ArithmeticFunction.moebius * a) + a * a := by ring
  rw [hexp]
  linear_combination (2 * a - (ArithmeticFunction.moebius : ArithmeticFunction ℤ)) * h

end
end GreenV5.Arithmetic
