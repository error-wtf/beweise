import Mathlib
import ArithmeticThetaSeparation
import MoebiusCoupledTrapezoid

/-!
# Revision 6 — Signed Directed Arithmetic Remainder & `(d, 2d)` Pairing Cancellation

Instead of discarding Möbius signs immediately inside `norm_coupledRem_le`,
this module preserves the full signed arithmetic structure of `coupledRem X H s`:

1. Periodic Bernoulli-2 fractional kernel `bernoulli2Frac y = {y}(1 - {y}) / 2`,
   matching `trapKern n x` on every `[n, n+1)`.
2. Exact continuous integral identity for `trapRem N s` on `Ioi N` (`0 < Re(s)`).
3. Scale-invariant rescaling `u = d * x`:
   `d^(-s) * trapRem N s = s * (s + 1) * d * ∫_{d N}^∞ bernoulli2Frac(u/d) * u^(-s-2) du`.
4. Exact signed common-tail decomposition over `Ioi X`:
   `coupledRem X H s = s(s+1) ∫_X^∞ coupledKernel H u * u^(-s-2) du + shortBoundary X H s`
   where `coupledKernel H u = ∑_{d=1}^H μ(d) * d * bernoulli2Frac(u / d)` retains
   ALL Möbius signs and fractional phase correlations before any norm is taken!
5. Exact `(d, 2d)` pairing cancellation:
   - `moebius_two_mul_of_odd`: for odd `d`, `μ(2d) = -μ(d)`.
   - `pair_boundary_cancel_even`: whenever `X/d = 2 * (X/(2d))` and `d` is odd,
     the discrete `-(1/2)` trapezoid boundary terms for `d` and `2d` cancel EXACTLY to `0`!
   - `pair_rem_signed_kernel`: exact signed `(d, 2d)` integral pairing before taking norms.

Honest boundary: this creates a rigorous signed integral framework connecting to
`VaughanIdentity`, `DirectedCorrelationAndTorus`, `NearFrequencyAndEulerGap`,
`SignedNearFrequencyProducer`, and `A11DirectClosure`, while keeping the global
bound `T_*(X) ≥ -C_ε X^(-1/2+ε)` (and RH) explicitly **OPEN**.
-/

noncomputable section
namespace GreenV6.DirectedRem

open Complex MeasureTheory Filter Set
open scoped BigOperators
open GreenV5.Arithmetic GreenV6.CoupledTrap

/-- Periodic Bernoulli-2 kernel `B₂({y})/2 = {y}(1 - {y})/2`. -/
def bernoulli2Frac (y : ℝ) : ℝ :=
  Int.fract y * (1 - Int.fract y) / 2

theorem bernoulli2Frac_bounds (y : ℝ) :
    0 ≤ bernoulli2Frac y ∧ bernoulli2Frac y ≤ 1 / 8 := by
  unfold bernoulli2Frac
  have h0 : 0 ≤ Int.fract y := Int.fract_nonneg y
  have h1 : Int.fract y < 1 := Int.fract_lt_one y
  constructor
  · exact div_nonneg (mul_nonneg h0 (by linarith)) (by norm_num)
  · nlinarith [sq_nonneg (Int.fract y - 1 / 2)]

/-- On `[n, n+1)`, `bernoulli2Frac x = trapKern n x`. -/
theorem bernoulli2Frac_eq_trapKern {n : ℕ} {x : ℝ} (h1 : (n : ℝ) ≤ x) (h2 : x < (n : ℝ) + 1) :
    bernoulli2Frac x = trapKern n x := by
  have hfl : ⌊x⌋ = (n : ℤ) := Int.floor_eq_iff.mpr ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  unfold bernoulli2Frac trapKern Int.fract
  rw [hfl]; push_cast; ring

theorem bernoulli2Frac_measurable : Measurable bernoulli2Frac := by
  unfold bernoulli2Frac
  have hfl : Measurable (fun x : ℝ => (⌊x⌋ : ℝ)) :=
    (measurable_of_countable (Int.cast : ℤ → ℝ)).comp Int.measurable_floor
  have hf : Measurable Int.fract := measurable_id.sub hfl
  exact (hf.mul (measurable_const.sub hf)).div_const 2

/-- Integrability of `bernoulli2Frac (u / d) * u^(-s - 2)` on `Ioi a` (`a > 0, d > 0, Re(s) > 0`). -/
theorem bernoulli2Frac_cpow_integrableOn {a d : ℝ} (ha : 0 < a) (hd : 0 < d)
    {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ => (bernoulli2Frac (u / d) : ℂ) * (u : ℂ) ^ (-s - 2)) (Ioi a) := by
  have _ := hd
  have hmaj : IntegrableOn (fun u : ℝ => (1 / 8 : ℝ) * u ^ (-s.re - 2)) (Ioi a) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 2 < -1) ha).const_mul (1 / 8)
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (bernoulli2Frac (u / d) : ℂ) * (u : ℂ) ^ (-s - 2))
      (volume.restrict (Ioi a)) := by
    have h1 : Measurable (fun u : ℝ => (bernoulli2Frac (u / d) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp (bernoulli2Frac_measurable.comp (measurable_id.div_const d))
    have h2 : ContinuousOn (fun u : ℝ => (u : ℂ) ^ (-s - 2)) (Ioi a) := fun u hu =>
      (hasDerivAt_ofReal_cpow (-s - 2) (lt_trans ha hu)).continuousAt.continuousWithinAt
    exact h1.aestronglyMeasurable.mul (h2.aestronglyMeasurable measurableSet_Ioi)
  refine hmaj.mono' hmeas ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => ?_)
  have hup : 0 < u := lt_trans ha hu
  have hb := bernoulli2Frac_bounds (u / d)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1,
    Complex.norm_cpow_eq_rpow_re_of_pos hup, show (-s - 2).re = -s.re - 2 by simp]
  exact mul_le_mul_of_nonneg_right hb.2 (Real.rpow_nonneg hup.le _)

/-- **Exact continuous integral representation of `trapRem N s`** for `N ≥ 1`, `0 < Re(s)`. -/
theorem trapRem_eq_integral_Ioi {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    trapRem N s = s * (s + 1) *
      ∫ x in Ioi (N : ℝ), (bernoulli2Frac x : ℂ) * (x : ℂ) ^ (-s - 2) := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hint := bernoulli2Frac_cpow_integrableOn hNp zero_lt_one hs
  have hint1 : IntegrableOn (fun x : ℝ => (bernoulli2Frac x : ℂ) * (x : ℂ) ^ (-s - 2)) (Ioi (N : ℝ)) := by
    simpa only [div_one] using hint
  let S : ℕ → Set ℝ := fun k => Ico ((N + k : ℕ) : ℝ) ((N + k + 1 : ℕ) : ℝ)
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    have : i < j ∨ j < i := Nat.lt_or_gt_of_ne hij
    rcases this with h | h
    · have : ((N + i + 1 : ℕ) : ℝ) ≤ ((N + j : ℕ) : ℝ) := by exact_mod_cast (show N + i + 1 ≤ N + j by omega)
      linarith [hi.2, hj.1]
    · have : ((N + j + 1 : ℕ) : ℝ) ≤ ((N + i : ℕ) : ℝ) := by exact_mod_cast (show N + j + 1 ≤ N + i by omega)
      linarith [hj.2, hi.1]
  have hunion_ici : (⋃ k : ℕ, S k) = Ici (N : ℝ) := by
    ext x
    simp only [Set.mem_iUnion, S, Set.mem_Ico, Set.mem_Ici]
    constructor
    · rintro ⟨k, hk1, _⟩
      exact (show (N : ℝ) ≤ ((N + k : ℕ) : ℝ) by exact_mod_cast Nat.le_add_right N k).trans hk1
    · intro hx
      refine ⟨⌊x⌋₊ - N, ?_, ?_⟩
      · have hle : N ≤ ⌊x⌋₊ := Nat.le_floor hx
        rw [show N + (⌊x⌋₊ - N) = ⌊x⌋₊ by omega]
        exact Nat.floor_le (by linarith)
      · have hle : N ≤ ⌊x⌋₊ := Nat.le_floor hx
        rw [show N + (⌊x⌋₊ - N) + 1 = ⌊x⌋₊ + 1 by omega]
        exact_mod_cast Nat.lt_floor_add_one x
  have hmeas_S : ∀ k : ℕ, MeasurableSet (S k) := fun _ => measurableSet_Ico
  have hint_ici : IntegrableOn (fun x : ℝ => (bernoulli2Frac x : ℂ) * (x : ℂ) ^ (-s - 2)) (Ici (N : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint1
  have hsum := integral_iUnion hmeas_S hdisj (hunion_ici ▸ hint_ici)
  rw [hunion_ici, integral_Ici_eq_integral_Ioi] at hsum
  unfold trapRem
  rw [hsum, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have h1 : trapRemTerm N s k =
      (((N + k : ℕ) : ℂ) ^ (-s) + ((N + k + 1 : ℕ) : ℂ) ^ (-s)) / 2 -
        ∫ x in ((N + k : ℕ) : ℝ)..(((N + k : ℕ) : ℝ) + 1), (x : ℂ) ^ (-s) := by
    unfold trapRemTerm; push_cast; ring
  rw [h1, trapezoid_step_identity (by omega : 1 ≤ N + k) s]
  rw [intervalIntegral.integral_of_le (by linarith : ((N + k : ℕ) : ℝ) ≤ ((N + k : ℕ) : ℝ) + 1),
    integral_Ioc_eq_integral_Ioo, ← integral_Ico_eq_integral_Ioo]
  have hcongr : ∫ x in S k, (trapKern (N + k) x : ℂ) * (x : ℂ) ^ (-s - 2) =
      ∫ x in S k, (bernoulli2Frac x : ℂ) * (x : ℂ) ^ (-s - 2) := by
    refine setIntegral_congr_fun measurableSet_Ico fun x hx => ?_
    congr 2
    exact (bernoulli2Frac_eq_trapKern hx.1 (by simpa [Nat.cast_add, Nat.cast_one] using hx.2)).symm
  rw [show Ico ((N + k : ℕ) : ℝ) (((N + k : ℕ) : ℝ) + 1) = S k by
    simp only [S, Nat.cast_add, Nat.cast_one]]
  exact congrArg (s * (s + 1) * ·) hcongr

/-- **Scale-invariant rescaling `u = d * x`**:
`d^(-s) * trapRem N s = s * (s + 1) * d * ∫_{d N}^∞ bernoulli2Frac(u/d) * u^(-s-2) du`. -/
theorem cpow_neg_mul_trapRem_rescaled {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    (d : ℂ) ^ (-s) * trapRem N s =
      s * (s + 1) * (d : ℂ) *
        ∫ u in Ioi ((d * N : ℕ) : ℝ), (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2) := by
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
  rw [trapRem_eq_integral_Ioi hN hs]
  have hchg : ∫ u in Ioi ((d * N : ℕ) : ℝ),
        (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2) =
      (d : ℂ) * ∫ x in Ioi (N : ℝ),
        (bernoulli2Frac x : ℂ) * (((d : ℝ) * x : ℝ) : ℂ) ^ (-s - 2) := by
    have hsub := MeasureTheory.integral_comp_mul_left_Ioi
      (fun u : ℝ => (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)) (N : ℝ) hd_pos
    rw [show (d : ℝ) * (N : ℝ) = ((d * N : ℕ) : ℝ) by push_cast; rfl] at hsub
    have hsmul : ∫ x in Ioi (N : ℝ),
        (bernoulli2Frac (((d : ℝ) * x) / (d : ℝ)) : ℂ) * (((d : ℝ) * x : ℝ) : ℂ) ^ (-s - 2) =
      (d : ℝ)⁻¹ • ∫ u in Ioi ((d * N : ℕ) : ℝ),
        (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2) := hsub
    simp only [mul_div_cancel_left₀ _ hd_ne, Complex.real_smul] at hsmul
    have hdc_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [hsmul, ← mul_assoc, Complex.ofReal_inv, Complex.ofReal_natCast,
      mul_inv_cancel₀ hdc_ne, one_mul]
  rw [hchg]
  have hpow_fac : ∀ x : ℝ, 0 < x →
      (((d : ℝ) * x : ℝ) : ℂ) ^ (-s - 2) = (d : ℂ) ^ (-s - 2) * (x : ℂ) ^ (-s - 2) := by
    intro x hx
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hd_pos.le hx.le, Complex.ofReal_natCast]
  have hrew : ∫ x in Ioi (N : ℝ),
        (bernoulli2Frac x : ℂ) * (((d : ℝ) * x : ℝ) : ℂ) ^ (-s - 2) =
      (d : ℂ) ^ (-s - 2) *
        ∫ x in Ioi (N : ℝ), (bernoulli2Frac x : ℂ) * (x : ℂ) ^ (-s - 2) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hxp : 0 < x := lt_trans (by exact_mod_cast (show 0 < N by omega)) hx
    rw [hpow_fac x hxp]; ring
  rw [hrew]
  have hdc_ne : (d : ℂ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd_exp : (d : ℂ) * (d : ℂ) * (d : ℂ) ^ (-s - 2) = (d : ℂ) ^ (-s) := by
    have h1 : (d : ℂ) * (d : ℂ) = (d : ℂ) ^ (2 : ℂ) := by
      rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast, sq]
    rw [h1, ← Complex.cpow_add _ _ hdc_ne]; congr 1; ring
  calc (d : ℂ) ^ (-s) * (s * (s + 1) * ∫ x in Ioi (N : ℝ), (bernoulli2Frac x : ℂ) * (x : ℂ) ^ (-s - 2))
      = s * (s + 1) * ((d : ℂ) ^ (-s) * ∫ x in Ioi (N : ℝ), (bernoulli2Frac x : ℂ) * (x : ℂ) ^ (-s - 2)) := by ring
    _ = s * (s + 1) * (((d : ℂ) * (d : ℂ) * (d : ℂ) ^ (-s - 2)) *
          ∫ x in Ioi (N : ℝ), (bernoulli2Frac x : ℂ) * (x : ℂ) ^ (-s - 2)) := by rw [hd_exp]
    _ = s * (s + 1) * (d : ℂ) *
          ((d : ℂ) * ((d : ℂ) ^ (-s - 2) *
            ∫ x in Ioi (N : ℝ), (bernoulli2Frac x : ℂ) * (x : ℂ) ^ (-s - 2))) := by ring

/-- **Signed coupled arithmetic kernel** keeping all Möbius signs and phases intact:
`K_H(u) = ∑_{1 ≤ d ≤ H} μ(d) * d * B₂({u / d}) / 2`. -/
def coupledKernel (H : ℕ) (u : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) * bernoulli2Frac (u / (d : ℝ))

/-- Short boundary integral sum over `[d * ⌊X/d⌋, X]` for each `1 ≤ d ≤ H`. -/
def shortBoundary (X H : ℕ) (s : ℂ) : ℂ :=
  s * (s + 1) * ∑ d ∈ Finset.Icc 1 H,
    (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) *
      ∫ u in Ioc ((d * (X / d) : ℕ) : ℝ) (X : ℝ),
        (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)

/-- **Exact signed common-tail decomposition of `coupledRem X H s`**:
every term `d ≤ H` is integrated against the SAME `u^(-s-2)` on `(X, ∞)`, preserving
all Möbius signs and fractional phase cancellation before taking any absolute value! -/
theorem coupledRem_eq_signed_kernel_add_boundary {X H : ℕ} (hHX : H ≤ X) (hX : 1 ≤ X)
    {s : ℂ} (hs : 0 < s.re) :
    coupledRem X H s =
      s * (s + 1) * (∫ u in Ioi (X : ℝ), (coupledKernel H u : ℂ) * (u : ℂ) ^ (-s - 2)) +
        shortBoundary X H s := by
  unfold coupledRem shortBoundary
  have hterm : ∀ d ∈ Finset.Icc 1 H,
      (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * trapRem (X / d) s =
        s * (s + 1) *
          ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) *
            ∫ u in Ioi (X : ℝ), (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)) +
        s * (s + 1) *
          ((ArithmeticFunction.moebius d : ℂ) * (d : ℂ) *
            ∫ u in Ioc ((d * (X / d) : ℕ) : ℝ) (X : ℝ),
              (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hdH : d ≤ H := (Finset.mem_Icc.mp hd).2
    have hNd : 1 ≤ X / d := Nat.div_pos (hdH.trans hHX) hd1
    have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
    have hlo_pos : 0 < ((d * (X / d) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hd1 hNd
    have hle_X : ((d * (X / d) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.mul_div_le X d
    have hres := cpow_neg_mul_trapRem_rescaled hd1 hNd hs
    have hsplit_set : Ioi ((d * (X / d) : ℕ) : ℝ) =
        Ioc ((d * (X / d) : ℕ) : ℝ) (X : ℝ) ∪ Ioi (X : ℝ) :=
      (Set.Ioc_union_Ioi_eq_Ioi hle_X).symm
    have hdisj : Disjoint (Ioc ((d * (X / d) : ℕ) : ℝ) (X : ℝ)) (Ioi (X : ℝ)) := by
      rw [Set.disjoint_left]
      intro u h1 h2
      simp only [Set.mem_Ioi] at h2
      linarith [h1.2]
    have hint := bernoulli2Frac_cpow_integrableOn hlo_pos hd_pos hs
    have hadd_int : ∫ u in Ioi ((d * (X / d) : ℕ) : ℝ),
          (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2) =
        (∫ u in Ioc ((d * (X / d) : ℕ) : ℝ) (X : ℝ),
          (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)) +
        ∫ u in Ioi (X : ℝ),
          (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2) := by
      rw [hsplit_set]
      exact setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set (hsplit_set ▸ Set.subset_union_left))
        (hint.mono_set (hsplit_set ▸ Set.subset_union_right))
    rw [mul_assoc, hres, hadd_int]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  congr 1
  have hint_each : ∀ d ∈ Finset.Icc 1 H,
      IntegrableOn (fun u : ℝ => (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) *
        ((bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2))) (Ioi (X : ℝ)) := by
    intro d hd
    have hXp : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
    exact (bernoulli2Frac_cpow_integrableOn hXp hd_pos hs).const_mul _
  calc ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) *
          ∫ u in Ioi (X : ℝ), (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)
      = ∑ d ∈ Finset.Icc 1 H, ∫ u in Ioi (X : ℝ), (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) *
          ((bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)) :=
        Finset.sum_congr rfl fun d _ => (integral_const_mul _ _).symm
    _ = ∫ u in Ioi (X : ℝ), ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) *
          ((bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)) :=
        (integral_finsetSum _ hint_each).symm
    _ = ∫ u in Ioi (X : ℝ), (coupledKernel H u : ℂ) * (u : ℂ) ^ (-s - 2) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        unfold coupledKernel
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        push_cast; ring

/-- **Exact Möbius sign flip for `(d, 2d)`**: for every odd `d`, `μ(2 * d) = -μ(d)`. -/
theorem moebius_two_mul_of_odd {d : ℕ} (hodd : Odd d) :
    ArithmeticFunction.moebius (2 * d) = -ArithmeticFunction.moebius d := by
  have hcop : Nat.Coprime 2 d := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
    obtain ⟨k, rfl⟩ := hodd
    omega
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  ring

/-- **Exact `(d, 2d)` discrete trapezoid boundary cancellation**:
for every odd `d ≥ 1` with `X / d = 2 * (X / (2 * d))`, the `-(1/2)` boundary terms
of `d` and `2d` in `coupledBoundary X H s` cancel identically to `0`! -/
theorem pair_boundary_cancel_even {X d : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    (heven_q : X / d = 2 * (X / (2 * d))) (hq_pos : 1 ≤ X / (2 * d)) (s : ℂ) :
    (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
        (-(((X / d : ℕ) : ℂ) ^ (-s)) / 2) +
      (ArithmeticFunction.moebius (2 * d) : ℂ) * ((2 * d : ℕ) : ℂ) ^ (-s) *
        (-(((X / (2 * d) : ℕ) : ℂ) ^ (-s)) / 2) = 0 := by
  rw [moebius_two_mul_of_odd hodd, Int.cast_neg]
  have h1 := nat_cpow_neg_mul hd (by omega : 1 ≤ X / d) s
  have h2 := nat_cpow_neg_mul (by omega : 1 ≤ 2 * d) hq_pos s
  have hprod : d * (X / d) = 2 * d * (X / (2 * d)) := by rw [heven_q]; ring
  calc (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * (-(((X / d : ℕ) : ℂ) ^ (-s)) / 2) +
          -(ArithmeticFunction.moebius d : ℂ) * ((2 * d : ℕ) : ℂ) ^ (-s) *
            (-(((X / (2 * d) : ℕ) : ℂ) ^ (-s)) / 2)
      = -((ArithmeticFunction.moebius d : ℂ) / 2) *
          ((d : ℂ) ^ (-s) * ((X / d : ℕ) : ℂ) ^ (-s) -
            ((2 * d : ℕ) : ℂ) ^ (-s) * ((X / (2 * d) : ℕ) : ℂ) ^ (-s)) := by ring
    _ = -((ArithmeticFunction.moebius d : ℂ) / 2) *
          (((d * (X / d) : ℕ) : ℂ) ^ (-s) - ((2 * d * (X / (2 * d)) : ℕ) : ℂ) ^ (-s)) := by
          rw [h1, h2]
    _ = 0 := by rw [hprod, sub_self, mul_zero]

/-- **Exact signed `(d, 2d)` remainder pairing** before taking any absolute value!
When `d` is odd and `1 ≤ X / (2 * d)`, the Möbius terms `d` and `2d` combine with opposite signs
inside the common-tail kernel `B₂({u/d}) - 2 B₂({u/(2d)})`. -/
theorem pair_rem_signed_kernel {X d : ℕ} (hd : 1 ≤ d) (hodd : Odd d)
    (hq_pos : 1 ≤ X / (2 * d)) {s : ℂ} (hs : 0 < s.re) :
    (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * trapRem (X / d) s +
      (ArithmeticFunction.moebius (2 * d) : ℂ) * ((2 * d : ℕ) : ℂ) ^ (-s) *
        trapRem (X / (2 * d)) s =
    s * (s + 1) * (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) *
      ((∫ u in Ioi ((d * (X / d) : ℕ) : ℝ),
          (bernoulli2Frac (u / (d : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)) -
        2 * ∫ u in Ioi ((2 * d * (X / (2 * d)) : ℕ) : ℝ),
          (bernoulli2Frac (u / ((2 * d : ℕ) : ℝ)) : ℂ) * (u : ℂ) ^ (-s - 2)) := by
  have hNd : 1 ≤ X / d := by
    have : 2 * (X / (2 * d)) ≤ X / d := by
      have := Nat.mul_div_le X (2 * d)
      have h1 : d * (2 * (X / (2 * d))) ≤ X := by linarith
      exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith)
    omega
  rw [moebius_two_mul_of_odd hodd, Int.cast_neg,
    mul_assoc (ArithmeticFunction.moebius d : ℂ), cpow_neg_mul_trapRem_rescaled hd hNd hs,
    mul_assoc (-(ArithmeticFunction.moebius d : ℂ)),
    cpow_neg_mul_trapRem_rescaled (by omega : 1 ≤ 2 * d) hq_pos hs]
  push_cast; ring

end GreenV6.DirectedRem
