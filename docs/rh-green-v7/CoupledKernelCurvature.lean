import Mathlib
import MoebiusCoupledTrapezoid
import DirectedArithmeticRemainder

/-!
# CoupledKernelCurvature — Exact Arithmetic Curvature Identity (Revision 7)

Connects the Revision 6 periodic remainder kernel `k(x) = {x}(1 - {x}) / 2` to the
standard second Bernoulli polynomial `B₂(y) = y² - y + 1/6`, proves the exact
positive-part expansion, derives the exact piecewise-linear one-sided derivatives
and integer curvature jumps of `K_H(u) = ∑_{d ≤ H} μ(d) d k(u/d)`, and establishes
the exact seam formula behind `H`:

`K_H'(u) = 1 + (3/2) M(H) - M(⌊u⌋) - u A_H`  for `H < u < 2H + 2`, `u ∉ ℤ`.

Zero `sorry`, standard axioms only. Note: the classical Prime Number Theorem is
already proved; RH, uniform Mertens bounds, `T_*`, and `A11-DIRECT` remain open.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset MeasureTheory Real

namespace GreenV7.Curvature

open GreenV6.CoupledTrap GreenV6.DirectedRem

/-- Standard second Bernoulli polynomial `B₂(x) = x² - x + 1/6`. -/
noncomputable def bernoulli2 (x : ℝ) : ℝ := x ^ 2 - x + 1 / 6

/-- The periodic kernel `k(x) = {x}(1 - {x}) / 2`. -/
noncomputable def kCore (x : ℝ) : ℝ := Int.fract x * (1 - Int.fract x) / 2

/-- Centered periodic kernel `g(x) = k(x) - 1/12 = -(1/2) B₂({x})`. -/
noncomputable def gCore (x : ℝ) : ℝ := kCore x - 1 / 12

/-- Right-continuous sawtooth derivative `k'(x+) = 1/2 - {x}`. -/
noncomputable def kDeriv (x : ℝ) : ℝ := 1 / 2 - Int.fract x

/-- Left-continuous sawtooth derivative `k'(x-)`, equal to `-1/2` at integers. -/
noncomputable def kDerivLeft (x : ℝ) : ℝ :=
  if Int.fract x = 0 then -(1 / 2) else 1 / 2 - Int.fract x

/-- Mertens sum `M(H) = ∑_{1 ≤ d ≤ H} μ(d)`. -/
def mertens (H : ℕ) : ℤ := ∑ d ∈ Finset.Icc 1 H, ArithmeticFunction.moebius d

/-- Harmonic Möbius sum `A_H = ∑_{1 ≤ d ≤ H} μ(d) / d`. -/
noncomputable def ahHarmonic (H : ℕ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)

/-- Coupled Möbius kernel `K_H(u) = ∑_{1 ≤ d ≤ H} μ(d) d k(u/d)`. -/
noncomputable def KH (H : ℕ) (u : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) * kCore (u / (d : ℝ))

/-- Right-continuous piecewise-linear derivative `K_H'(u+) = M(H)/2 - A_H u + ∑_{1 ≤ n ≤ ⌊u⌋} c_H(n)`. -/
noncomputable def KHDeriv (H : ℕ) (u : ℝ) : ℝ :=
  (mertens H : ℝ) / 2 - ahHarmonic H * u +
    ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ)

/-- Left-continuous piecewise-linear derivative `K_H'(u-) = M(H)/2 - A_H u + ∑_{1 ≤ n < u} c_H(n)`. -/
noncomputable def KHDerivLeft (H : ℕ) (u : ℝ) : ℝ :=
  (mertens H : ℝ) / 2 - ahHarmonic H * u +
    ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, if (n : ℝ) < u then (cH H n : ℝ) else 0

theorem kCore_eq_bernoulli2 (x : ℝ) :
    kCore x = 1 / 12 - bernoulli2 (Int.fract x) / 2 := by
  unfold kCore bernoulli2; ring

theorem gCore_eq_neg_half_bernoulli2 (x : ℝ) :
    gCore x = -bernoulli2 (Int.fract x) / 2 := by
  unfold gCore; rw [kCore_eq_bernoulli2]; ring

theorem kCore_eq_bernoulli2Frac (x : ℝ) :
    kCore x = bernoulli2Frac x := by
  unfold kCore bernoulli2Frac; ring

theorem KH_eq_coupledKernel (H : ℕ) (u : ℝ) :
    KH H u = coupledKernel H u := by
  unfold KH coupledKernel
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [kCore_eq_bernoulli2Frac]

theorem kCore_periodic (x : ℝ) : kCore (x + 1) = kCore x := by
  unfold kCore; simp [Int.fract_add_one]

theorem kCore_add_int (x : ℝ) (n : ℤ) : kCore (x + n) = kCore x := by
  unfold kCore; simp [Int.fract_add_intCast]

theorem kCore_even (x : ℝ) : kCore (-x) = kCore x := by
  unfold kCore
  by_cases h : Int.fract x = 0
  · rw [Int.fract_neg_eq_zero.mpr h, h]
  · rw [Int.fract_neg h]; ring

theorem kCore_bounds (x : ℝ) : 0 ≤ kCore x ∧ kCore x ≤ 1 / 8 := by
  unfold kCore
  have h0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have h1 : Int.fract x < 1 := Int.fract_lt_one x
  constructor
  · nlinarith
  · nlinarith [sq_nonneg (Int.fract x - 1 / 2)]

theorem kDeriv_eq_kDerivLeft_of_not_int {x : ℝ} (h : Int.fract x ≠ 0) :
    kDeriv x = kDerivLeft x := by
  unfold kDeriv kDerivLeft; simp [h]

theorem kDeriv_jump_at_int (n : ℤ) :
    kDeriv (n : ℝ) - kDerivLeft (n : ℝ) = 1 := by
  unfold kDeriv kDerivLeft
  simp [Int.fract_intCast]
  norm_num

theorem kCore_continuous : Continuous kCore := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases h : Int.fract x = 0
  · have hx : ∃ n : ℤ, x = (n : ℝ) := ⟨⌊x⌋, by unfold Int.fract at h; linarith⟩
    obtain ⟨n, rfl⟩ := hx
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨min (1 / 2) ε, by positivity, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hyn : |y - n| < 1 / 2 := lt_of_lt_of_le hy (min_le_left _ _)
    have hye : |y - n| < ε := lt_of_lt_of_le hy (min_le_right _ _)
    have hkn : kCore (n : ℝ) = 0 := by unfold kCore; simp [Int.fract_intCast]
    rw [hkn, sub_zero]
    rw [abs_of_nonneg (kCore_bounds y).1]
    rcases le_or_gt (n : ℝ) y with hle | hlt
    · have hfl : ⌊y⌋ = n := Int.floor_eq_iff.mpr ⟨hle, by linarith [abs_lt.mp hyn]⟩
      have hf : Int.fract y = y - n := by unfold Int.fract; rw [hfl]
      unfold kCore; rw [hf]
      have h0 : 0 ≤ y - n := by linarith
      have h1 : y - n < 1 / 2 := (abs_lt.mp hyn).2
      have hab : |y - n| = y - n := abs_of_nonneg h0
      nlinarith
    · have hfl : ⌊y⌋ = n - 1 := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith [abs_lt.mp hyn])
      have hf : Int.fract y = y - (n - 1) := by unfold Int.fract; rw [hfl]; push_cast; rfl
      unfold kCore; rw [hf]
      have h1 : 0 < (n : ℝ) - y := by linarith
      have h2 : (n : ℝ) - y < 1 / 2 := by linarith [abs_lt.mp hyn]
      have hab : |y - n| = (n : ℝ) - y := by rw [abs_of_neg (by linarith)]; ring
      nlinarith
  · have hfa : ContinuousAt Int.fract x := by
      have hf : Int.fract = fun t => t - ⌊t⌋ := funext (fun t => rfl)
      have hfl : ⌊x⌋ < x := lt_of_le_of_ne (Int.floor_le x) (by
        intro heq; apply h; unfold Int.fract; linarith)
      have hfu : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      have hev : Int.fract =ᶠ[nhds x] fun t => t - (⌊x⌋ : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hfl, hfu⟩] with t ht
        unfold Int.fract
        rw [Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩]
      exact (continuousAt_id.sub continuousAt_const).congr hev.symm
    exact ((hfa.mul (continuousAt_const.sub hfa)).div_const 2)

theorem kCore_hasDerivAt_of_not_int {x : ℝ} (h : Int.fract x ≠ 0) :
    HasDerivAt kCore (kDeriv x) x := by
  have hfl : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (by
    intro heq; apply h; unfold Int.fract; linarith)
  have hfu : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  have hev : kCore =ᶠ[nhds x] fun t => (t - (⌊x⌋ : ℝ)) * (1 - (t - (⌊x⌋ : ℝ))) / 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hfl, hfu⟩] with t ht
    unfold kCore Int.fract
    rw [Int.floor_eq_iff.mpr ⟨ht.1.le, ht.2⟩]
  have hd : HasDerivAt (fun t : ℝ => (t - (⌊x⌋ : ℝ)) * (1 - (t - (⌊x⌋ : ℝ))) / 2)
      (((1 - 0) * (1 - (x - (⌊x⌋ : ℝ))) + (x - (⌊x⌋ : ℝ)) * (0 - (1 - 0))) / 2) x :=
    (((hasDerivAt_id x).sub (hasDerivAt_const x _)).mul
      ((hasDerivAt_const x _).sub ((hasDerivAt_id x).sub (hasDerivAt_const x _)))).div_const 2
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  unfold kDeriv Int.fract; ring

/-- Exact positive-part identity: `d * k(u/d) = u/2 - u²/(2d) + ∑_{1 ≤ j ≤ ⌊u/d⌋} (u - jd)`. -/
theorem mul_kCore_eq_pos_parts {d : ℕ} (hd : 1 ≤ d) {u : ℝ} (hu : 0 ≤ u) :
    (d : ℝ) * kCore (u / (d : ℝ)) =
      u / 2 - u ^ 2 / (2 * (d : ℝ)) +
        ∑ j ∈ Finset.Icc 1 ⌊u / (d : ℝ)⌋₊, (u - (j : ℝ) * (d : ℝ)) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd
  have hq0 : 0 ≤ u / (d : ℝ) := div_nonneg hu hd0.le
  set m : ℕ := ⌊u / (d : ℝ)⌋₊
  have hm_eq : ⌊u / (d : ℝ)⌋ = (m : ℤ) := Int.floor_eq_iff.mpr (by
    exact ⟨by exact_mod_cast Nat.floor_le hq0, by exact_mod_cast Nat.lt_floor_add_one (u / (d : ℝ))⟩)
  set r : ℝ := Int.fract (u / (d : ℝ))
  have hr : r = u / (d : ℝ) - (m : ℝ) := by unfold r Int.fract; rw [hm_eq]; push_cast; rfl
  have hsum : ∑ j ∈ Finset.Icc 1 m, (u - (j : ℝ) * (d : ℝ)) =
      (m : ℝ) * u - (d : ℝ) * (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp), ih]
      push_cast; ring
  rw [hsum]
  unfold kCore
  change (d : ℝ) * (r * (1 - r) / 2) = _
  rw [hr]
  field_simp [hd0.ne']
  ring

/-- **Exact coupled Möbius kernel curvature identity (finite form):**
`K_H(u) = M(H) u/2 - A_H u²/2 + ∑_{1 ≤ n ≤ ⌊u⌋} c_H(n) (u - n)`. -/
theorem KH_eq_pos_parts (H : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    KH H u =
      (mertens H : ℝ) * u / 2 - ahHarmonic H * u ^ 2 / 2 +
        ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ) * (u - (n : ℝ)) := by
  have hstep1 : KH H u =
      (mertens H : ℝ) * u / 2 - ahHarmonic H * u ^ 2 / 2 +
        ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) *
          ∑ j ∈ Finset.Icc 1 ⌊u / (d : ℝ)⌋₊, (u - (j : ℝ) * (d : ℝ)) := by
    unfold KH mertens ahHarmonic
    push_cast
    rw [Finset.sum_mul, Finset.sum_div, Finset.sum_mul, Finset.sum_div]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [mul_assoc, mul_kCore_eq_pos_parts hd1 hu]
    ring
  rw [hstep1]; congr 1
  -- Swap sums via n = j * d
  have hswap' : ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) *
        ∑ j ∈ Finset.Icc 1 ⌊u / (d : ℝ)⌋₊, (u - (j : ℝ) * (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 H, ∑ n ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun n => d ∣ n),
        (ArithmeticFunction.moebius d : ℝ) * (u - (n : ℝ)) := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_pos : 0 < d := Nat.lt_of_lt_of_le Nat.zero_lt_one hd1
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => j * d) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one hj.1) hd_pos, ?_⟩, dvd_mul_left d j⟩
      exact Nat.le_floor (by
        have hj' : (j : ℝ) ≤ u / (d : ℝ) := (Nat.le_floor_iff (div_nonneg hu hd0.le)).mp hj.2
        have := (le_div_iff₀ hd0).mp hj'
        exact_mod_cast this)
    · intro j₁ _ j₂ _ heq
      exact Nat.eq_of_mul_eq_mul_right hd_pos heq
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨j, hj⟩ := hn.2
      refine ⟨j, ?_, by rw [hj, mul_comm]⟩
      simp only [Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · by_contra h0; push Not at h0
        have : j = 0 := by omega
        subst this; simp at hj; omega
      · exact Nat.le_floor (by
          have hn' : (n : ℝ) ≤ u := (Nat.le_floor_iff hu).mp hn.1.2
          rw [hj] at hn'; push_cast at hn'
          exact (le_div_iff₀ hd0).mpr (by linarith))
    · intro j _
      push_cast; ring
  rw [hswap']
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold cH
  push_cast; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hdvd : d ∣ n <;> simp [hdvd]

/-- Exact derivative of `K_H` on every open interval between integers: `K_H'(u) = KHDeriv H u`. -/
theorem KH_hasDerivAt_of_non_int (H : ℕ) {u : ℝ} (hu : 0 < u) (hni : Int.fract u ≠ 0) :
    HasDerivAt (KH H) (KHDeriv H u) u := by
  have hfl : (⌊u⌋₊ : ℝ) < u := by
    refine lt_of_le_of_ne (Nat.floor_le hu.le) ?_
    intro heq; apply hni
    have hf : ⌊u⌋ = (⌊u⌋₊ : ℤ) := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le hu.le, by exact_mod_cast Nat.lt_floor_add_one u⟩
    unfold Int.fract; rw [hf]; push_cast; linarith
  have hfu : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hev : KH H =ᶠ[nhds u] fun t =>
      (mertens H : ℝ) * t / 2 - ahHarmonic H * t ^ 2 / 2 +
        ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ) * (t - (n : ℝ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hfl, hfu⟩] with t ht
    rw [KH_eq_pos_parts H (lt_of_le_of_lt (Nat.cast_nonneg _) ht.1).le]
    have hft : ⌊t⌋₊ = ⌊u⌋₊ := Nat.floor_eq_iff (lt_of_le_of_lt (Nat.cast_nonneg _) ht.1).le |>.mpr
      ⟨ht.1.le, ht.2⟩
    rw [hft]
  have hd1 : HasDerivAt (fun t : ℝ => (mertens H : ℝ) * t / 2) ((mertens H : ℝ) / 2) u := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id u).const_mul (mertens H : ℝ)).div_const 2
  have hd2 : HasDerivAt (fun t : ℝ => ahHarmonic H * t ^ 2 / 2) (ahHarmonic H * u) u := by
    have := (((hasDerivAt_pow 2 u).const_mul (ahHarmonic H)).div_const 2)
    exact this.congr_deriv (by ring)
  have hd3 : HasDerivAt (fun t : ℝ => ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ) * (t - (n : ℝ)))
      (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ)) u := by
    refine HasDerivAt.fun_sum fun n _ => ?_
    simpa only [Pi.sub_apply, id_eq, sub_zero, mul_one] using
      ((hasDerivAt_id u).sub (hasDerivAt_const u (n : ℝ))).const_mul (cH H n : ℝ)
  exact ((hd1.sub hd2).add hd3).congr_of_eventuallyEq hev

/-- Exact second derivative away from integers: `K_H''(u) = -A_H`. -/
theorem KHDeriv_hasDerivAt_of_non_int (H : ℕ) {u : ℝ} (hu : 0 < u) (hni : Int.fract u ≠ 0) :
    HasDerivAt (KHDeriv H) (-ahHarmonic H) u := by
  have hfl : (⌊u⌋₊ : ℝ) < u := by
    refine lt_of_le_of_ne (Nat.floor_le hu.le) ?_
    intro heq; apply hni
    have hf : ⌊u⌋ = (⌊u⌋₊ : ℤ) := Int.floor_eq_iff.mpr
      ⟨by exact_mod_cast Nat.floor_le hu.le, by exact_mod_cast Nat.lt_floor_add_one u⟩
    unfold Int.fract; rw [hf]; push_cast; linarith
  have hfu : u < (⌊u⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one u
  have hev : KHDeriv H =ᶠ[nhds u] fun t =>
      (mertens H : ℝ) / 2 - ahHarmonic H * t + ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hfl, hfu⟩] with t ht
    unfold KHDeriv
    have hft : ⌊t⌋₊ = ⌊u⌋₊ := Nat.floor_eq_iff (lt_of_le_of_lt (Nat.cast_nonneg _) ht.1).le |>.mpr
      ⟨ht.1.le, ht.2⟩
    rw [hft]
  have hd : HasDerivAt (fun t : ℝ => (mertens H : ℝ) / 2 - ahHarmonic H * t +
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ))
      (0 - ahHarmonic H * 1 + 0) u :=
    ((hasDerivAt_const u _).sub ((hasDerivAt_id u).const_mul (ahHarmonic H))).add (hasDerivAt_const u _)
  exact (hd.congr_of_eventuallyEq hev).congr_deriv (by ring)

/-- Exact jump of `K_H'` at every integer `n ≥ 1`: `K_H'(n+) - K_H'(n-) = c_H(n)`. -/
theorem KHDeriv_jump_at_nat (H n : ℕ) (hn : 1 ≤ n) :
    KHDeriv H (n : ℝ) - KHDerivLeft H (n : ℝ) = (cH H n : ℝ) := by
  unfold KHDeriv KHDerivLeft
  rw [Nat.floor_natCast]
  have hsub : (∑ k ∈ Finset.Icc 1 n, (cH H k : ℝ)) -
      (∑ k ∈ Finset.Icc 1 n, if (k : ℝ) < (n : ℝ) then (cH H k : ℝ) else 0) =
      ∑ k ∈ Finset.Icc 1 n, if k = n then (cH H k : ℝ) else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hle : k ≤ n := (Finset.mem_Icc.mp hk).2
    by_cases hkn : k = n
    · subst hkn; simp
    · have hlt : (k : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_le_of_ne hle hkn
      simp [hkn, hlt]
  have hsing : ∑ k ∈ Finset.Icc 1 n, (if k = n then (cH H k : ℝ) else 0) = (cH H n : ℝ) := by
    rw [Finset.sum_ite_eq']
    simp [Finset.mem_Icc, hn]
  linarith

/-- Continuity of `K_H` on `ℝ`. -/
theorem KH_continuous (H : ℕ) : Continuous (KH H) := by
  unfold KH
  refine continuous_finsetSum _ fun d _ => ?_
  exact continuous_const.mul (kCore_continuous.comp (continuous_id.div_const (d : ℝ)))

/-- Agreement of left and right derivatives away from integers. -/
theorem KHDeriv_eq_left_of_non_int (H : ℕ) {u : ℝ} (hu : 0 < u) (hni : Int.fract u ≠ 0) :
    KHDeriv H u = KHDerivLeft H u := by
  unfold KHDeriv KHDerivLeft
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hle : (n : ℝ) ≤ u := (Nat.le_floor_iff hu.le).mp (Finset.mem_Icc.mp hn).2
  have hlt : (n : ℝ) < u := lt_of_le_of_ne hle (by
    intro heq; apply hni; rw [← heq, Int.fract_natCast])
  simp [hlt]

/-- Exact derivative formula behind the seam:
for `H ≥ 1` and `H < u < 2H + 2`, `K_H'(u) = 1 + (3/2) M(H) - M(⌊u⌋) - u A_H`. -/
theorem KHDeriv_seam_eq {H : ℕ} (hH : 1 ≤ H) {u : ℝ} (hu1 : (H : ℝ) < u) (hu2 : u < 2 * (H : ℝ) + 2) :
    KHDeriv H u = 1 + (3 / 2 : ℝ) * (mertens H : ℝ) - (mertens ⌊u⌋₊ : ℝ) - u * ahHarmonic H := by
  have hu0 : 0 ≤ u := le_trans (Nat.cast_nonneg H) hu1.le
  have hH_le : H ≤ ⌊u⌋₊ := Nat.le_floor hu1.le
  have hlt_seam : ⌊u⌋₊ < 2 * H + 2 := by
    have : (⌊u⌋₊ : ℝ) < (2 * H + 2 : ℕ) := by
      have := Nat.floor_le hu0; push_cast; linarith
    exact_mod_cast this
  have hsum_cH : ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ) =
      1 - ∑ n ∈ Finset.Icc (H + 1) ⌊u⌋₊, (ArithmeticFunction.moebius n : ℝ) := by
    have hsplit : Finset.Icc 1 ⌊u⌋₊ =
        insert 1 (Finset.Icc 2 H ∪ Finset.Icc (H + 1) ⌊u⌋₊) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega
    rw [hsplit]
    rw [Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Icc]; omega)]
    rw [Finset.sum_union (by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2; omega)]
    rw [cH_one hH]
    have hz : ∑ n ∈ Finset.Icc 2 H, (cH H n : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      rw [cH_eq_zero (by omega) hn.2]; norm_num
    have hseam : ∑ n ∈ Finset.Icc (H + 1) ⌊u⌋₊, (cH H n : ℝ) =
        -∑ n ∈ Finset.Icc (H + 1) ⌊u⌋₊, (ArithmeticFunction.moebius n : ℝ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_Icc] at hn
      have hc : cH H n = -ArithmeticFunction.moebius n := by
        unfold cH
        rw [← Finset.sum_filter]
        have h1 : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩
        have hfilt : (Finset.Icc 1 H).filter (fun d => d ∣ n) = n.divisors.erase n := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨_, hdH⟩, hdvd⟩
            exact ⟨by omega, hdvd, by omega⟩
          · rintro ⟨hne, hdvd, hn0⟩
            have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0)
            refine ⟨⟨hd_pos, ?_⟩, hdvd⟩
            obtain ⟨k, hk⟩ := hdvd
            have hk2 : 2 ≤ k := by
              rcases k with _ | _ | k
              · simp at hk; omega
              · simp at hk; exact absurd hk.symm hne
              · omega
            have : 2 * d ≤ n := by rw [hk]; nlinarith
            omega
        rw [hfilt]
        have htot : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = 0 := by
          have := ArithmeticFunction.moebius_mul_coe_zeta
          have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
            (show (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 from
              ArithmeticFunction.moebius_mul_coe_zeta)
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
            ite_eq_right (show n ≠ 1 by omega)] at h
          rw [Nat.sum_divisorsAntidiagonal (f := fun x y => ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h
          convert h using 2 with d hd
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega)
          have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1) hd_pos
          simp [Nat.ne_of_gt hq_pos]
        have hadd := Finset.add_sum_erase n.divisors (fun d => ArithmeticFunction.moebius d) h1
        linarith
      rw [hc]; push_cast; ring
    rw [hz, hseam]; push_cast; ring
  have hmsub : ∑ n ∈ Finset.Icc (H + 1) ⌊u⌋₊, (ArithmeticFunction.moebius n : ℝ) =
      (mertens ⌊u⌋₊ : ℝ) - (mertens H : ℝ) := by
    unfold mertens; push_cast
    have hunion : Finset.Icc 1 ⌊u⌋₊ = Finset.Icc 1 H ∪ Finset.Icc (H + 1) ⌊u⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro n hn1 hn2
      simp only [Finset.mem_Icc] at hn1 hn2; omega)]
    ring
  unfold KHDeriv
  rw [hsum_cH, hmsub]
  ring

end GreenV7.Curvature
