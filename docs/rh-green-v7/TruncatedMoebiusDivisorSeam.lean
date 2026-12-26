import Mathlib
import MoebiusCoupledTrapezoid
import CoupledKernelCurvature

/-!
# TruncatedMoebiusDivisorSeam — Exact Divisor Seam & A11 Curvature Bridge (Revision 7)

Proves the exact truncated Möbius divisor seam:
- `cH H 1 = 1`
- `cH H n = 0` for `2 ≤ n ≤ H`
- `cH H n = -μ(n)` for `H < n < 2H + 2`

And establishes the exact bridge to the A11 elementary two-window producer
(`A = 6/5`, `B = 3/2`, `C = 15/8`, `q = 5/4`, matching `RH.A11.Elem` verbatim):
- Exact background curvature cancellation `-A_H ∫ W_*(u/X)/u du = 0`
- Exact jump-sum representation `elemT X = -∑_{n} W_*(n/X) c_H(n) / n`
- Exact derivative boundary-integral identity with `K_H'(a-)/a - 2 K_H'(b-)/b + K_H'(c-)/c`
- Exact potential boundary-integral identity with `J_H(u) = K_H'(u-)/u + K_H(u)/u²`
- Exact integer reduction `|elemT X - elemT ⌊X⌋₊| ≤ 8 / ⌊X⌋₊` for `X ≥ 1`.

Zero `sorry`, standard axioms only. Note: the classical Prime Number Theorem is
already proved; the quantitative producer `elemT X ≥ -C_ε X^{-1/2+ε}` remains open.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset MeasureTheory Set Real

namespace GreenV7.A11Seam

open GreenV6.CoupledTrap GreenV7.Curvature

noncomputable def eA : ℝ := 6 / 5
noncomputable def eB : ℝ := 3 / 2
noncomputable def eC : ℝ := 15 / 8
noncomputable def eQ : ℝ := 5 / 4

/-- Elementary two-window kernel `W_*(y) = 1_{[A, B)}(y) - 1_{[B, C)}(y)` (matches `RH.A11.Elem.elemW`). -/
noncomputable def elemW (y : ℝ) : ℝ :=
  (Ico eA eB).indicator (fun _ => (1 : ℝ)) y -
  (Ico eB eC).indicator (fun _ => (1 : ℝ)) y

/-- Elementary A11 producer sum `T_*(X)` (matches `RH.A11.Elem.elemT`). -/
noncomputable def elemT (X : ℝ) : ℝ :=
  (∑ n ∈ Finset.Ico ⌈eA * X⌉₊ ⌈eB * X⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) -
  (∑ n ∈ Finset.Ico ⌈eB * X⌉₊ ⌈eC * X⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ))

/-- Potential boundary functional `J_H(u) = K_H'(u-) / u + K_H(u) / u²`. -/
noncomputable def JH (H : ℕ) (u : ℝ) : ℝ :=
  KHDerivLeft H u / u + KH H u / u ^ 2

theorem elem_order_and_geom :
    (1 : ℝ) < eA ∧ eA < eB ∧ eB < eC ∧ eC < 2 ∧
    eB / eA = eQ ∧ eC / eB = eQ ∧ eB ^ 2 = eA * eC := by
  unfold eA eB eC eQ; norm_num

/-- **Exact Möbius seam theorem:** for `H < n < 2H + 2`, `c_H(n) = -μ(n)`. -/
theorem cH_seam_eq_neg_moebius {H n : ℕ} (hH : 1 ≤ H) (h1 : H < n) (h2 : n < 2 * H + 2) :
    cH H n = -ArithmeticFunction.moebius n := by
  unfold cH
  rw [← Finset.sum_filter]
  have hn0 : n ≠ 0 := by omega
  have hn_mem : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl n, hn0⟩
  have hfilt : (Finset.Icc 1 H).filter (fun d => d ∣ n) = n.divisors.erase n := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_, hdH⟩, hdvd⟩
      exact ⟨by omega, hdvd, hn0⟩
    · rintro ⟨hne, hdvd, _⟩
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
    have h := congrArg (fun f : ArithmeticFunction ℤ => f n)
      (show (ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
        (ArithmeticFunction.zeta : ArithmeticFunction ℤ) = 1 from
        ArithmeticFunction.moebius_mul_coe_zeta)
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
      ite_eq_right (show n ≠ 1 by omega)] at h
    rw [Nat.sum_divisorsAntidiagonal (f := fun x y =>
      ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y)] at h
    convert h using 2 with d hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn0)
    have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) (Nat.mem_divisors.mp hd).1) hd_pos
    simp [Nat.ne_of_gt hq_pos]
  have hadd := Finset.add_sum_erase n.divisors (fun d => ArithmeticFunction.moebius d) hn_mem
  linarith

/-- Complete three-regime summary of `c_H(n)`. -/
theorem cH_three_regimes {H n : ℕ} (hH : 1 ≤ H) :
    (n = 1 → cH H n = 1) ∧
    (2 ≤ n ∧ n ≤ H → cH H n = 0) ∧
    (H < n ∧ n < 2 * H + 2 → cH H n = -ArithmeticFunction.moebius n) :=
  ⟨fun h => h ▸ cH_one hH,
   fun h => cH_eq_zero (by omega) h.2,
   fun h => cH_seam_eq_neg_moebius hH h.1 h.2⟩

/-- Every natural number in `[eA * X, eC * X)` lies strictly inside the Möbius seam `(⌊X⌋, 2⌊X⌋ + 2)`. -/
theorem a11_index_in_seam {X : ℝ} (hX : 1 ≤ X) {n : ℕ} (h1 : eA * X ≤ (n : ℝ)) (h2 : (n : ℝ) < eC * X) :
    ⌊X⌋₊ < n ∧ n < 2 * ⌊X⌋₊ + 2 := by
  have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hlt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
  unfold eA at h1; unfold eC at h2
  constructor
  · have : (⌊X⌋₊ : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  · have : (n : ℝ) < (2 * ⌊X⌋₊ + 2 : ℕ) := by push_cast; linarith
    exact_mod_cast this

/-- Exact Haar null-moment `∫_0^∞ W_*(y) / y dy = 0`. -/
theorem elemW_haar_moment_zero : ∫ y in Ioi (0 : ℝ), elemW y / y = 0 := by
  have heval : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      ∫ y in Ioi (0 : ℝ), (Ico a b).indicator (fun _ => (1 : ℝ)) y / y = Real.log (b / a) := by
    intro a b ha hab
    have hsub : Ico a b ⊆ Ioi (0 : ℝ) := fun y hy => lt_of_lt_of_le ha hy.1
    have hind : (fun y : ℝ => (Ico a b).indicator (fun _ => (1 : ℝ)) y / y) =
        (Ico a b).indicator (fun y => y⁻¹) := by
      ext y; by_cases h : y ∈ Ico a b <;> simp [h]
    rw [hind, setIntegral_indicator measurableSet_Ico, Set.inter_eq_self_of_subset_right hsub,
      MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
      integral_inv_of_pos ha (lt_of_lt_of_le ha hab)]
  have hi : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntegrableOn (fun y : ℝ => (Ico a b).indicator (fun _ => (1 : ℝ)) y / y) (Ioi 0) := by
    intro a b ha hab
    have hind : (fun y : ℝ => (Ico a b).indicator (fun _ => (1 : ℝ)) y / y) =
        (Ico a b).indicator (fun y => y⁻¹) := by
      ext y; by_cases h : y ∈ Ico a b <;> simp [h]
    rw [hind]
    have hcont : ContinuousOn (fun y : ℝ => y⁻¹) (Icc a b) :=
      continuousOn_inv₀.mono fun y hy => (lt_of_lt_of_le ha hy.1).ne'
    exact ((hcont.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
      |>.integrable_indicator measurableSet_Ico).integrableOn
  have hrew : (fun y : ℝ => elemW y / y) = fun y =>
      (Ico eA eB).indicator (fun _ => (1 : ℝ)) y / y -
      (Ico eB eC).indicator (fun _ => (1 : ℝ)) y / y := by ext y; unfold elemW; ring
  have ⟨_, hAB, hBC, _, hBA, hCB, _⟩ := elem_order_and_geom
  have hA0 : 0 < eA := by unfold eA; norm_num
  have hB0 : 0 < eB := by unfold eB; norm_num
  rw [hrew, integral_sub (hi hA0 hAB.le) (hi hB0 hBC.le), heval hA0 hAB.le, heval hB0 hBC.le, hBA, hCB, sub_self]

/-- **Exact background curvature cancellation:** `-A_H ∫_0^∞ W_*(u/X) / u du = 0`. -/
theorem a11_background_curvature_cancel (H : ℕ) {X : ℝ} (hX : 0 < X) :
    -ahHarmonic H * (∫ u in Ioi (0 : ℝ), elemW (u / X) / u) = 0 := by
  have hcv : ∫ u in Ioi (0 : ℝ), elemW (u / X) / u = ∫ y in Ioi (0 : ℝ), elemW y / y := by
    have h := MeasureTheory.integral_comp_mul_right_Ioi (fun y => elemW y / y) 0 (inv_pos.mpr hX)
    simp only [zero_mul, smul_eq_mul] at h
    have heq : (fun u : ℝ => elemW (u * X⁻¹) / (u * X⁻¹)) = fun u => X * (elemW (u / X) / u) := by
      ext u; rw [div_eq_mul_inv]; field_simp [hX.ne']
    rw [heq, integral_const_mul] at h
    rw [show (X⁻¹)⁻¹ = X by simp] at h
    have := congrArg (fun z => X⁻¹ * z) h
    simp only [← mul_assoc, inv_mul_cancel₀ hX.ne', one_mul] at this
    exact this
  rw [hcv, elemW_haar_moment_zero, mul_zero]

/-- **Exact curvature-jump representation of `T_*(X)`:**
`T_*(X) = -(∑_{n ∈ [⌈AX⌉, ⌈BX⌉)} c_H(n)/n - ∑_{n ∈ [⌈BX⌉, ⌈CX⌉)} c_H(n)/n)` with `H = ⌊X⌋₊`. -/
theorem elemT_eq_neg_jump_sum {X : ℝ} (hX : 1 ≤ X) :
    elemT X =
      -((∑ n ∈ Finset.Ico ⌈eA * X⌉₊ ⌈eB * X⌉₊, (cH ⌊X⌋₊ n : ℝ) / (n : ℝ)) -
        (∑ n ∈ Finset.Ico ⌈eB * X⌉₊ ⌈eC * X⌉₊, (cH ⌊X⌋₊ n : ℝ) / (n : ℝ))) := by
  unfold elemT
  have hterm : ∀ n : ℕ, ⌈eA * X⌉₊ ≤ n → n < ⌈eC * X⌉₊ →
      (cH ⌊X⌋₊ n : ℝ) = -(ArithmeticFunction.moebius n : ℝ) := by
    intro n h1 h2
    have h1' : eA * X ≤ (n : ℝ) := (Nat.ceil_le).mp h1
    have h2' : (n : ℝ) < eC * X := by
      by_contra hge; push Not at hge
      have := Nat.ceil_le.mpr hge; omega
    have hs := a11_index_in_seam hX h1' h2'
    have hH1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX : ((1 : ℕ) : ℝ) ≤ X)
    rw [cH_seam_eq_neg_moebius hH1 hs.1 hs.2]; push_cast; ring
  have hAB_ceil : ⌈eA * X⌉₊ ≤ ⌈eB * X⌉₊ := Nat.ceil_mono (by unfold eA eB; linarith)
  have hBC_ceil : ⌈eB * X⌉₊ ≤ ⌈eC * X⌉₊ := Nat.ceil_mono (by unfold eB eC; linarith)
  have hs1 : ∑ n ∈ Finset.Ico ⌈eA * X⌉₊ ⌈eB * X⌉₊, (cH ⌊X⌋₊ n : ℝ) / (n : ℝ) =
      -∑ n ∈ Finset.Ico ⌈eA * X⌉₊ ⌈eB * X⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Ico] at hn
    rw [hterm n hn.1 (lt_of_lt_of_le hn.2 hBC_ceil)]; ring
  have hs2 : ∑ n ∈ Finset.Ico ⌈eB * X⌉₊ ⌈eC * X⌉₊, (cH ⌊X⌋₊ n : ℝ) / (n : ℝ) =
      -∑ n ∈ Finset.Ico ⌈eB * X⌉₊ ⌈eC * X⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_Ico] at hn
    rw [hterm n (le_trans hAB_ceil hn.1) hn.2]; ring
  rw [hs1, hs2]; ring

/-- Key partial integration lemma on a single half-open interval `[a, b)` for `K_H'`:
`∑_{n ∈ [⌈a⌉, ⌈b⌉)} c_H(n) / n = K_H'(b-)/b - K_H'(a-)/a + ∫_a^b K_H'(u)/u² du + A_H log(b/a)`. -/
theorem jump_sum_eq_boundary_integral (H : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, (cH H n : ℝ) / (n : ℝ) =
      KHDerivLeft H b / b - KHDerivLeft H a / a +
        (∫ u in a..b, KHDeriv H u / u ^ 2) + ahHarmonic H * Real.log (b / a) := by
  -- Helper: evaluate on a jump-free interval [u, v) where no integer lies in (u, v)
  have hsingle : ∀ {u v : ℝ}, 0 < u → u < v →
      (∀ n : ℕ, u < (n : ℝ) → (n : ℝ) < v → False) →
      (KHDerivLeft H v / v - KHDeriv H u / u +
        (∫ t in u..v, KHDeriv H t / t ^ 2) + ahHarmonic H * Real.log (v / u) = 0) := by
    intro u v hu hlt hno
    have huv : u ≤ v := hlt.le
    · -- On (u, v), KHDeriv H t = C₀ - A_H * t where C₀ = M(H)/2 + ∑_{n ≤ ⌊u⌋} c_H(n)
      set C₀ : ℝ := (mertens H : ℝ) / 2 + ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ)
      have hfloor_eq : ∀ t : ℝ, u ≤ t → t < v → ⌊t⌋₊ = ⌊u⌋₊ := by
        intro t hut htv
        have h1 : ⌊u⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono hut
        by_contra hne
        have h2 : ⌊u⌋₊ + 1 ≤ ⌊t⌋₊ := by omega
        have hpos1 : u < ((⌊u⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one u
        have hpos2 : ((⌊u⌋₊ + 1 : ℕ) : ℝ) ≤ t := le_trans (by exact_mod_cast h2) (Nat.floor_le (by linarith))
        exact hno (⌊u⌋₊ + 1) hpos1 (lt_of_le_of_lt hpos2 htv)
      have hK_eq : ∀ t : ℝ, u ≤ t → t < v → KHDeriv H t = C₀ - ahHarmonic H * t := by
        intro t hut htv
        unfold KHDeriv; rw [hfloor_eq t hut htv]; dsimp only [C₀]; ring
      have hKL_v : KHDerivLeft H v = C₀ - ahHarmonic H * v := by
        unfold KHDerivLeft; dsimp only [C₀]
        have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊v⌋₊, if (n : ℝ) < v then (cH H n : ℝ) else 0) =
            ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (cH H n : ℝ) := by
          have hsub : Finset.Icc 1 ⌊u⌋₊ ⊆ Finset.Icc 1 ⌊v⌋₊ := Finset.Icc_subset_Icc_right (Nat.floor_mono huv)
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun n hn => ?_
            have hle : (n : ℝ) ≤ u := (Nat.le_floor_iff hu.le).mp (Finset.mem_Icc.mp hn).2
            simp [lt_of_le_of_lt hle hlt]
          · intro n hn hnot
            simp only [Finset.mem_Icc] at hn hnot
            have hgt : ⌊u⌋₊ < n := by omega
            have hn_gt : u < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one u) (by exact_mod_cast hgt)
            have : ¬((n : ℝ) < v) := fun hnv => hno n hn_gt hnv
            simp [this]
        rw [hsum_eq]; ring
      have hK_u : KHDeriv H u = C₀ - ahHarmonic H * u := hK_eq u le_rfl hlt
      have hint : ∫ t in u..v, KHDeriv H t / t ^ 2 =
          ∫ t in u..v, (C₀ / t ^ 2 - ahHarmonic H / t) := by
        refine intervalIntegral.integral_congr_ae ?_
        have hne : ∀ᵐ t ∂volume, t ≠ v := by simp [ae_iff]
        filter_upwards [hne] with t htv htmem
        rw [Set.uIoc_of_le huv] at htmem
        rw [hK_eq t htmem.1.le (lt_of_le_of_ne htmem.2 htv)]; field_simp [show t ≠ 0 by linarith [htmem.1]]
      have hFTC : ∫ t in u..v, (C₀ / t ^ 2 - ahHarmonic H / t) =
          (-C₀ / v - ahHarmonic H * Real.log v) - (-C₀ / u - ahHarmonic H * Real.log u) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -C₀ / t - ahHarmonic H * Real.log t) ?_ ?_
        · intro t ht
          rw [Set.uIcc_of_le huv] at ht
          have ht0 : 0 < t := lt_of_lt_of_le hu ht.1
          have h1 : HasDerivAt (fun s : ℝ => -C₀ / s) (C₀ / t ^ 2) t := by
            simpa only [div_eq_mul_inv] using ((hasDerivAt_inv ht0.ne').const_mul (-C₀)).congr_deriv (by ring)
          have h2 : HasDerivAt (fun s : ℝ => ahHarmonic H * Real.log s) (ahHarmonic H / t) t := by
            simpa only [div_eq_mul_inv] using (Real.hasDerivAt_log ht0.ne').const_mul (ahHarmonic H)
          exact h1.sub h2
        · apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le huv]
          intro t ht
          have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hu ht.1
          exact ((continuousAt_const.div (continuousAt_id.pow 2) (pow_pos ht0 2).ne').sub
            (continuousAt_const.div continuousAt_id ht0.ne')).continuousWithinAt
      rw [hKL_v, hK_u, hint, hFTC, Real.log_div (lt_of_lt_of_le hu huv).ne' hu.ne']
      field_simp [hu.ne', (lt_of_lt_of_le hu huv).ne']
      ring
  -- Now prove the general statement by induction on the number of jumps k = ⌈b⌉₊ - ⌈a⌉₊!
  have hgen : ∀ k : ℕ, ∀ {a b : ℝ}, 0 < a → a ≤ b → ⌈b⌉₊ - ⌈a⌉₊ = k →
      ∑ n ∈ Finset.Ico ⌈a⌉₊ ⌈b⌉₊, (cH H n : ℝ) / (n : ℝ) =
        KHDerivLeft H b / b - KHDerivLeft H a / a +
          (∫ u in a..b, KHDeriv H u / u ^ 2) + ahHarmonic H * Real.log (b / a) := by
    intro k
    induction k with
    | zero =>
      intro a b ha hab hk
      have hceil_eq : ⌈a⌉₊ = ⌈b⌉₊ := by
        have := Nat.ceil_mono hab; omega
      rw [show Finset.Ico ⌈a⌉₊ ⌈b⌉₊ = ∅ by simp [hceil_eq], Finset.sum_empty]
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp [ha.ne']
      · have hno : ∀ n : ℕ, a < (n : ℝ) → (n : ℝ) < b → False := by
          intro n han hnb
          have h1 : ⌈a⌉₊ ≤ n := Nat.ceil_le.mpr han.le
          have h2 : n < ⌈b⌉₊ := by
            have := Nat.lt_ceil.mpr hnb; exact this
          omega
        have ha_nonint : Int.fract a ≠ 0 := by
          intro hz
          have ha_eq : a = (⌈a⌉₊ : ℝ) := by
            have hf : ⌊a⌋ = (⌊a⌋₊ : ℤ) := Int.floor_eq_iff.mpr
              ⟨by exact_mod_cast Nat.floor_le ha.le, by exact_mod_cast Nat.lt_floor_add_one a⟩
            have : a = (⌊a⌋₊ : ℝ) := by unfold Int.fract at hz; rw [hf] at hz; push_cast at hz; linarith
            rw [this, Nat.ceil_natCast]
          have h1 : ⌈a⌉₊ < ⌈b⌉₊ := Nat.lt_ceil.mpr (by rw [← ha_eq]; exact hlt)
          omega
        have hKa := KHDeriv_eq_left_of_non_int H ha ha_nonint
        have h0 := hsingle ha hlt hno
        rw [hKa] at h0
        linarith
    | succ k ih =>
      intro a b ha hab hk
      have hceil_lt : ⌈a⌉₊ < ⌈b⌉₊ := by omega
      set m : ℕ := ⌈a⌉₊
      have hm_ge : a ≤ (m : ℝ) := Nat.le_ceil a
      have hm_lt : (m : ℝ) < b := by
        by_contra hge; push Not at hge
        have := Nat.ceil_le.mpr hge; omega
      have hm_pos : 0 < (m : ℝ) := lt_of_lt_of_le ha hm_ge
      have hm1 : 1 ≤ m := by
        by_contra h0; push Not at h0
        have : m = 0 := by omega
        rw [this] at hm_pos; norm_num at hm_pos
      have hm_ceil : ⌈(m : ℝ)⌉₊ = m := Nat.ceil_natCast m
      have hno_left : ∀ n : ℕ, a < (n : ℝ) → (n : ℝ) < (m : ℝ) → False := by
        intro n han hnm
        have : m ≤ n := Nat.ceil_le.mpr han.le
        have : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
        linarith
      have hleft_eq : KHDerivLeft H (m : ℝ) / (m : ℝ) - KHDerivLeft H a / a +
          (∫ u in a..(m : ℝ), KHDeriv H u / u ^ 2) + ahHarmonic H * Real.log ((m : ℝ) / a) = 0 := by
        rcases eq_or_lt_of_le hm_ge with heq | ham
        · rw [heq]; simp [hm_pos.ne']
        · have ha_nonint : Int.fract a ≠ 0 := by
            intro hz
            have hf : ⌊a⌋ = (⌊a⌋₊ : ℤ) := Int.floor_eq_iff.mpr
              ⟨by exact_mod_cast Nat.floor_le ha.le, by exact_mod_cast Nat.lt_floor_add_one a⟩
            have ha_eq : a = (⌊a⌋₊ : ℝ) := by unfold Int.fract at hz; rw [hf] at hz; push_cast at hz; linarith
            have : m = ⌊a⌋₊ := by dsimp [m]; rw [ha_eq, Nat.ceil_natCast, Nat.floor_natCast]
            rw [this] at ham; linarith
          have h0 := hsingle ha ham hno_left
          rw [KHDeriv_eq_left_of_non_int H ha ha_nonint] at h0
          exact h0
      have hjump : KHDeriv H (m : ℝ) / (m : ℝ) - KHDerivLeft H (m : ℝ) / (m : ℝ) = (cH H m : ℝ) / (m : ℝ) := by
        rw [← sub_div, KHDeriv_jump_at_nat H m hm1]
      set δ : ℝ := min (1 / 2) (b - (m : ℝ))
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      set m' : ℝ := (m : ℝ) + δ
      have hm'_le_b : m' ≤ b := by dsimp [m', δ]; linarith [min_le_right (1 / 2 : ℝ) (b - m)]
      have hm'_ceil : ⌈m'⌉₊ = m + 1 := by
        apply Nat.ceil_eq_iff (by omega) |>.mpr
        constructor
        · push_cast; dsimp [m']; linarith
        · push_cast; dsimp [m', δ]; linarith [min_le_left (1 / 2 : ℝ) (b - m)]
      have hno_mid : ∀ n : ℕ, (m : ℝ) < (n : ℝ) → (n : ℝ) < m' → False := by
        intro n h1 h2
        have h1' : m + 1 ≤ n := by exact_mod_cast (by
          have : m < n := by exact_mod_cast h1
          omega : m + 1 ≤ n)
        have h1'' : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1'
        have : m' < (m : ℝ) + 1 := by dsimp [m', δ]; linarith [min_le_left (1 / 2 : ℝ) (b - m)]
        linarith
      have hmid_eq := hsingle hm_pos (by dsimp [m']; linarith) hno_mid
      have hright := ih (by linarith : 0 < m') hm'_le_b (by rw [hm'_ceil]; omega)
      have hint_K : ∀ {u v : ℝ}, 0 < u → u ≤ v → IntervalIntegrable (fun t => KHDeriv H t / t ^ 2) volume u v := by
        intro u v hu huv
        have hbdd : ∃ M : ℝ, ∀ t ∈ Set.Icc u v, |KHDeriv H t / t ^ 2| ≤ M := by
          have hc_sum : ∀ t ∈ Set.Icc u v,
              |KHDeriv H t| ≤ |(mertens H : ℝ) / 2| + |ahHarmonic H| * v +
                ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, |(cH H n : ℝ)| := by
            intro t ht; unfold KHDeriv
            calc |(mertens H : ℝ) / 2 - ahHarmonic H * t + ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (cH H n : ℝ)|
                ≤ |(mertens H : ℝ) / 2| + |ahHarmonic H * t| + |∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (cH H n : ℝ)| := by
                  have h1 := abs_add_le ((mertens H : ℝ) / 2 - ahHarmonic H * t) (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (cH H n : ℝ))
                  have h2 := abs_sub ((mertens H : ℝ) / 2) (ahHarmonic H * t)
                  linarith
              _ ≤ |(mertens H : ℝ) / 2| + |ahHarmonic H| * v + ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, |(cH H n : ℝ)| := by
                  have hA : |ahHarmonic H * t| ≤ |ahHarmonic H| * v := by
                    rw [abs_mul, abs_of_nonneg (lt_of_lt_of_le hu ht.1).le]
                    exact mul_le_mul_of_nonneg_left ht.2 (abs_nonneg _)
                  have hS : |∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (cH H n : ℝ)| ≤ ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, |(cH H n : ℝ)| :=
                    (Finset.abs_sum_le_sum_abs _ _).trans
                      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono ht.2))
                        fun _ _ _ => abs_nonneg _)
                  linarith
          refine ⟨(|(mertens H : ℝ) / 2| + |ahHarmonic H| * v + ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, |(cH H n : ℝ)|) / u ^ 2, ?_⟩
          intro t ht
          rw [abs_div, abs_of_pos (pow_pos (lt_of_lt_of_le hu ht.1) 2)]
          have hnum_nn : 0 ≤ |(mertens H : ℝ) / 2| + |ahHarmonic H| * v + ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, |(cH H n : ℝ)| :=
            add_nonneg (add_nonneg (abs_nonneg _) (mul_nonneg (abs_nonneg _) (by linarith)))
              (Finset.sum_nonneg fun _ _ => abs_nonneg _)
          exact div_le_div₀ hnum_nn (hc_sum t ht) (pow_pos hu 2)
            (pow_le_pow_left₀ hu.le ht.1 2)
        obtain ⟨M, hM⟩ := hbdd
        let fStep : ℝ → ℝ := fun t =>
          ((mertens H : ℝ) / 2 - ahHarmonic H * t +
            ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, if n ≤ ⌊t⌋₊ then (cH H n : ℝ) else 0) / t ^ 2
        have hmeas_step : Measurable fStep := by
          refine Measurable.div ?_ (measurable_id.pow_const 2)
          refine (measurable_const.sub (measurable_const.mul measurable_id)).add ?_
          exact Finset.measurable_sum _ fun n _ =>
            Measurable.ite (measurableSet_le measurable_const Nat.measurable_floor) measurable_const measurable_const
        have hcongr_ioc : ∀ t ∈ Set.Ioc u v, fStep t = KHDeriv H t / t ^ 2 := by
          intro t ht; dsimp only [fStep]; unfold KHDeriv; congr 2
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext n; simp only [Finset.mem_filter, Finset.mem_Icc]
          have hfv : ⌊t⌋₊ ≤ ⌊v⌋₊ := Nat.floor_mono ht.2
          omega
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
        exact (integrableOn_const (C := M) (by simp : volume (Set.Ioc u v) ≠ ⊤)).mono'
          (hmeas_step.aestronglyMeasurable.congr
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht; exact hcongr_ioc t ht))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
              rw [Real.norm_eq_abs]; exact hM t ⟨ht.1.le, ht.2⟩)
      have hint_split : ∫ u in a..b, KHDeriv H u / u ^ 2 =
          (∫ u in a..(m : ℝ), KHDeriv H u / u ^ 2) +
          (∫ u in (m : ℝ)..m', KHDeriv H u / u ^ 2) +
          (∫ u in m'..b, KHDeriv H u / u ^ 2) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hint_K ha hm_ge) (hint_K hm_pos (by dsimp [m']; linarith)),
          intervalIntegral.integral_add_adjacent_intervals
            ((hint_K ha hm_ge).trans (hint_K hm_pos (by dsimp [m']; linarith)))
            (hint_K (by linarith) hm'_le_b)]
      have hlog_split : Real.log (b / a) =
          Real.log ((m : ℝ) / a) + Real.log (m' / (m : ℝ)) + Real.log (b / m') := by
        rw [← Real.log_mul (div_pos hm_pos ha).ne' (div_pos (by linarith) hm_pos).ne',
          ← Real.log_mul (mul_pos (div_pos hm_pos ha) (div_pos (by linarith) hm_pos)).ne'
            (div_pos (lt_of_lt_of_le ha hab) (by linarith)).ne']
        congr 1; field_simp [ha.ne', hm_pos.ne', (show m' ≠ 0 by linarith)]
      have hsum_split : ∑ n ∈ Finset.Ico m ⌈b⌉₊, (cH H n : ℝ) / (n : ℝ) =
          (cH H m : ℝ) / (m : ℝ) + ∑ n ∈ Finset.Ico (m + 1) ⌈b⌉₊, (cH H n : ℝ) / (n : ℝ) := by
        have hIco : Finset.Ico m ⌈b⌉₊ = insert m (Finset.Ico (m + 1) ⌈b⌉₊) := by
          ext n; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
      rw [hsum_split, hm'_ceil] at *
      rw [hright, hint_split, hlog_split]
      linarith
  exact hgen (⌈b⌉₊ - ⌈a⌉₊) ha hab rfl

/-- **Exact derivative boundary-integral identity for `T_*(X)`:**
`T_*(X) = K_H'(a-)/a - 2 K_H'(b-)/b + K_H'(c-)/c - ∫_a^b K_H'(u)/u² du + ∫_b^c K_H'(u)/u² du`. -/
theorem elemT_eq_deriv_boundary_integral {X : ℝ} (hX : 1 ≤ X) :
    let H := ⌊X⌋₊
    let a := eA * X
    let b := eB * X
    let c := eC * X
    elemT X =
      KHDerivLeft H a / a - 2 * (KHDerivLeft H b / b) + KHDerivLeft H c / c -
        (∫ u in a..b, KHDeriv H u / u ^ 2) + (∫ u in b..c, KHDeriv H u / u ^ 2) := by
  dsimp only
  have ⟨_, hAB, hBC, _, hBA, hCB, _⟩ := elem_order_and_geom
  have hA0 : 0 < eA * X := by unfold eA; linarith
  have hB0 : 0 < eB * X := by unfold eB; linarith
  have h1 := jump_sum_eq_boundary_integral ⌊X⌋₊ hA0 (mul_le_mul_of_nonneg_right hAB.le (by linarith))
  have h2 := jump_sum_eq_boundary_integral ⌊X⌋₊ hB0 (mul_le_mul_of_nonneg_right hBC.le (by linarith))
  have hlog : Real.log (eB * X / (eA * X)) = Real.log (eC * X / (eB * X)) := by
    congr 1; rw [mul_div_mul_right _ _ (by linarith : X ≠ 0), mul_div_mul_right _ _ (by linarith : X ≠ 0), hBA, hCB]
  rw [elemT_eq_neg_jump_sum hX, h1, h2, hlog]
  ring

/-- Piecewise integration by parts for `∫_a^b K_H'(u) / u² du = K_H(b)/b² - K_H(a)/a² + 2 ∫_a^b K_H(u) / u³ du`. -/
theorem integral_KHDeriv_div_sq (H : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫ u in a..b, KHDeriv H u / u ^ 2 =
      KH H b / b ^ 2 - KH H a / a ^ 2 + 2 * ∫ u in a..b, KH H u / u ^ 3 := by
  have hint_d : ∀ {x y : ℝ}, 0 < x → x ≤ y →
      IntervalIntegrable (fun u : ℝ => KHDeriv H u / u ^ 2) volume x y := by
    intro x y hx hxy
    have hstep_eq : ∀ u ∈ Set.uIoc x y,
        KHDeriv H u = (mertens H : ℝ) / 2 - ahHarmonic H * u +
          ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Set.indicator (Set.Ici (n : ℝ)) (fun _ => (cH H n : ℝ)) u := by
      intro u hu; rw [Set.uIoc_of_le hxy] at hu
      unfold KHDeriv; congr 1
      rw [Finset.sum_indicator_eq_sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext n; simp only [Finset.mem_Icc, Finset.mem_filter, Set.mem_Ici]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans (Nat.floor_mono hu.2)⟩,
          (by exact_mod_cast h2 : (n : ℝ) ≤ (⌊u⌋₊ : ℝ)).trans (Nat.floor_le (by linarith [hu.1]))⟩
      · intro ⟨⟨h1, _⟩, hle⟩
        exact ⟨h1, Nat.le_floor hle⟩
    have hbase : IntervalIntegrable (fun u : ℝ => ((mertens H : ℝ) / 2 - ahHarmonic H * u) / u ^ 2) volume x y :=
      (((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).div (continuous_pow 2).continuousOn
        (fun u hu => by rw [Set.uIcc_of_le hxy] at hu; exact pow_ne_zero 2 (by linarith [hu.1])))).intervalIntegrable
    have hsum_i : IntervalIntegrable (fun u : ℝ =>
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Set.indicator (Set.Ici (n : ℝ)) (fun _ => (cH H n : ℝ)) u) / u ^ 2) volume x y := by
      have : (fun u : ℝ =>
          (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Set.indicator (Set.Ici (n : ℝ)) (fun _ => (cH H n : ℝ)) u) / u ^ 2) =
        fun u => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Set.indicator (Set.Ici (n : ℝ)) (fun _ => (cH H n : ℝ)) u / u ^ 2 := by
        ext u; rw [Finset.sum_div]
      rw [this]
      have hfn : (fun u : ℝ => ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
          Set.indicator (Set.Ici (n : ℝ)) (fun _ => (cH H n : ℝ)) u / u ^ 2) =
        ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, fun u : ℝ =>
          Set.indicator (Set.Ici (n : ℝ)) (fun _ => (cH H n : ℝ)) u / u ^ 2 := by
        ext u; simp [Finset.sum_apply]
      rw [hfn]
      refine IntervalIntegrable.sum (Finset.Icc 1 ⌊y⌋₊) fun n _ => ?_
      refine IntervalIntegrable.mono_fun'
        (g := fun u : ℝ => |(cH H n : ℝ)| / u ^ 2)
        ((continuousOn_const.div (continuous_pow 2).continuousOn
          (fun u hu => by rw [Set.uIcc_of_le hxy] at hu; exact pow_ne_zero 2 (by linarith [hu.1]))).intervalIntegrable)
        (((measurable_const.indicator measurableSet_Ici).div (measurable_id.pow_const 2)).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun u => by
          dsimp only; rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg u)]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg u)
          by_cases h : (n : ℝ) ≤ u
          · simp [Set.indicator_of_mem (Set.mem_Ici.mpr h)]
          · simp [Set.indicator_of_notMem (show u ∉ Set.Ici (n : ℝ) from h)])
    exact (hbase.add hsum_i).congr_ae (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun u hu => by
      dsimp only; rw [hstep_eq u hu]; ring)
  have hint_K : ∀ {x y : ℝ}, 0 < x → x ≤ y →
      IntervalIntegrable (fun u : ℝ => KH H u / u ^ 3) volume x y := by
    intro x y hx hxy
    exact ((KH_continuous H).continuousOn.div (continuous_pow 3).continuousOn
      (fun u hu => by rw [Set.uIcc_of_le hxy] at hu; exact pow_ne_zero 3 (by linarith [hu.1]))).intervalIntegrable
  have hpiece : ∀ {x y : ℝ}, 0 < x → x ≤ y →
      (∀ u ∈ Set.Ioo x y, ¬ ∃ n : ℤ, u = (n : ℝ)) →
      ∫ u in x..y, KHDeriv H u / u ^ 2 =
        KH H y / y ^ 2 - KH H x / x ^ 2 + 2 * ∫ u in x..y, KH H u / u ^ 3 := by
    intro x y hx hxy hno
    have hK_i := hint_K hx hxy
    have hd_i := hint_d hx hxy
    have hftc : ∫ u in x..y, (KHDeriv H u / u ^ 2 - 2 * (KH H u / u ^ 3)) =
        KH H y / y ^ 2 - KH H x / x ^ 2 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun u : ℝ => KH H u / u ^ 2) hxy ?_ ?_ (hd_i.sub (hK_i.const_mul 2))
      · exact (KH_continuous H).continuousOn.div (continuous_pow 2).continuousOn
          fun u hu => pow_ne_zero 2 (by linarith [hu.1])
      · intro u hu
        have hu0 : u ≠ 0 := by linarith [hu.1]
        have hfr : Int.fract u ≠ 0 := by
          intro hf; exact hno u hu ⟨⌊u⌋, by unfold Int.fract at hf; linarith⟩
        have hdiv := (KH_hasDerivAt_of_non_int H (by linarith [hu.1]) hfr).div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0)
        exact hdiv.congr_deriv (by field_simp [hu0]; ring)
    rw [intervalIntegral.integral_sub hd_i (hK_i.const_mul 2), intervalIntegral.integral_const_mul] at hftc
    linarith
  have hgen : ∀ (k : ℕ) {x y : ℝ}, 0 < x → x ≤ y → ⌈y⌉₊ - ⌊x⌋₊ = k →
      ∫ u in x..y, KHDeriv H u / u ^ 2 =
        KH H y / y ^ 2 - KH H x / x ^ 2 + 2 * ∫ u in x..y, KH H u / u ^ 3 := by
    intro k; induction k with
    | zero =>
      intro x y hx hxy hk
      refine hpiece hx hxy fun u hu ⟨n, hn⟩ => ?_
      have hx_nn : 0 ≤ x := hx.le
      have h1 : (⌊x⌋₊ : ℤ) < n := by
        have : (⌊x⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt (Nat.floor_le hx_nn) (hn ▸ hu.1)
        exact_mod_cast this
      have h2 : n < (⌈y⌉₊ : ℤ) := by
        have : (n : ℝ) < (⌈y⌉₊ : ℝ) := lt_of_lt_of_le (hn ▸ hu.2) (Nat.le_ceil y)
        exact_mod_cast this
      omega
    | succ k ih =>
      intro x y hx hxy hk
      set m : ℝ := ((⌊x⌋₊ + 1 : ℕ) : ℝ)
      have hxm : x < m := by push_cast [m]; exact Nat.lt_floor_add_one x
      by_cases hmy : m ≤ y
      · have hno_l : ∀ u ∈ Set.Ioo x m, ¬ ∃ n : ℤ, u = (n : ℝ) := by
          intro u hu ⟨n, hn⟩
          have h1 : (⌊x⌋₊ : ℤ) < n := by
            have : (⌊x⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt (Nat.floor_le hx.le) (hn ▸ hu.1)
            exact_mod_cast this
          have h2 : n < (⌊x⌋₊ : ℤ) + 1 := by
            have : (n : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := hn ▸ hu.2
            exact_mod_cast this
          omega
        have hfl_m : ⌊m⌋₊ = ⌊x⌋₊ + 1 := Nat.floor_natCast _
        have hleft := hpiece hx hxm.le hno_l
        have hright := ih (by linarith) hmy (by omega)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_d hx hxm.le) (hint_d (by linarith) hmy),
          ← intervalIntegral.integral_add_adjacent_intervals (hint_K hx hxm.le) (hint_K (by linarith) hmy),
          hleft, hright]
        ring
      · push Not at hmy
        refine hpiece hx hxy fun u hu ⟨n, hn⟩ => ?_
        have h1 : (⌊x⌋₊ : ℤ) < n := by
          have : (⌊x⌋₊ : ℝ) < (n : ℝ) := lt_of_le_of_lt (Nat.floor_le hx.le) (hn ▸ hu.1)
          exact_mod_cast this
        have h2 : n < (⌊x⌋₊ : ℤ) + 1 := by
          have : (n : ℝ) < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (hn ▸ hu.2) hmy
          exact_mod_cast this
        omega
  exact hgen (⌈b⌉₊ - ⌊a⌋₊) ha hab rfl

/-- **Exact potential boundary-integral identity for `T_*(X)` (Section 4):**
`T_*(X) = J_H(a) - 2 J_H(b) + J_H(c) - 2 ∫_a^b K_H(u)/u³ du + 2 ∫_b^c K_H(u)/u³ du`. -/
theorem elemT_eq_potential_boundary_integral {X : ℝ} (hX : 1 ≤ X) :
    let H := ⌊X⌋₊
    let a := eA * X
    let b := eB * X
    let c := eC * X
    elemT X =
      JH H a - 2 * JH H b + JH H c -
        2 * (∫ u in a..b, KH H u / u ^ 3) + 2 * (∫ u in b..c, KH H u / u ^ 3) := by
  dsimp only [JH]
  have ⟨_, hAB, hBC, _, _, _, _⟩ := elem_order_and_geom
  have hA0 : 0 < eA * X := by unfold eA; linarith
  have hB0 : 0 < eB * X := by unfold eB; linarith
  have h1 := integral_KHDeriv_div_sq ⌊X⌋₊ hA0 (mul_le_mul_of_nonneg_right hAB.le (by linarith))
  have h2 := integral_KHDeriv_div_sq ⌊X⌋₊ hB0 (mul_le_mul_of_nonneg_right hBC.le (by linarith))
  rw [elemT_eq_deriv_boundary_integral hX, h1, h2]
  ring

/-- **Exact integer reduction:** `|T_*(X) - T_*(⌊X⌋₊)| ≤ 8 / ⌊X⌋₊` for all `X ≥ 1`. -/
theorem elemT_sub_floor_abs_le {X : ℝ} (hX : 1 ≤ X) :
    |elemT X - elemT (⌊X⌋₊ : ℝ)| ≤ 8 / (⌊X⌋₊ : ℝ) := by
  set N : ℕ := ⌊X⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX : ((1 : ℕ) : ℝ) ≤ X)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hN1
  have hNX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXN1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hdiff_Ico : ∀ {α : ℝ}, 1 ≤ α → α ≤ 2 →
      ∀ {β : ℝ}, α ≤ β → β ≤ 2 →
      |(∑ n ∈ Finset.Ico ⌈α * X⌉₊ ⌈β * X⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) -
       (∑ n ∈ Finset.Ico ⌈α * (N : ℝ)⌉₊ ⌈β * (N : ℝ)⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ))|
      ≤ 4 / (N : ℝ) := by
    intro α hα1 hα2 β hαβ hβ2
    set s1 := Finset.Ico ⌈α * X⌉₊ ⌈β * X⌉₊
    set s2 := Finset.Ico ⌈α * (N : ℝ)⌉₊ ⌈β * (N : ℝ)⌉₊
    have hceil_step : ∀ {γ : ℝ}, 1 ≤ γ → γ ≤ 2 → ⌈γ * (N : ℝ)⌉₊ ≤ ⌈γ * X⌉₊ ∧ ⌈γ * X⌉₊ ≤ ⌈γ * (N : ℝ)⌉₊ + 2 := by
      intro γ hγ1 hγ2
      refine ⟨Nat.ceil_mono (by nlinarith), ?_⟩
      exact Nat.ceil_le.mpr (by
        have h1 : γ * (N : ℝ) ≤ (⌈γ * (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        push_cast; nlinarith)
    have ⟨ha1, ha2⟩ := hceil_step hα1 hα2
    have ⟨hb1, hb2⟩ := hceil_step (le_trans hα1 hαβ) hβ2
    have hterm_le : ∀ n : ℕ, n ∈ s1 ∪ s2 → |(ArithmeticFunction.moebius n : ℝ) / (n : ℝ)| ≤ 1 / (N : ℝ) := by
      intro n hn
      have hn_ge : N ≤ n := by
        have h1 : (N : ℝ) ≤ α * (N : ℝ) := by nlinarith
        have h2 : N ≤ ⌈α * (N : ℝ)⌉₊ := by exact_mod_cast (h1.trans (Nat.le_ceil _))
        rcases Finset.mem_union.mp hn with h | h
        · exact h2.trans (ha1.trans (Finset.mem_Ico.mp h).1)
        · exact h2.trans (Finset.mem_Ico.mp h).1
      have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := n)
        exact_mod_cast this
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN_pos (by exact_mod_cast hn_ge)
      rw [abs_div, abs_of_pos hn_pos]
      exact div_le_div₀ (by norm_num) hμ hN_pos (by exact_mod_cast hn_ge)
    -- Bound symmetric difference cardinality ≤ 4
    have hcard : ((s1 \ s2).card + (s2 \ s1).card) ≤ 4 := by
      have hsub1 : s1 \ s2 ⊆ Finset.Ico ⌈β * (N : ℝ)⌉₊ ⌈β * X⌉₊ := by
        intro n hn; simp only [s1, s2, Finset.mem_sdiff, Finset.mem_Ico] at hn ⊢; omega
      have hsub2 : s2 \ s1 ⊆ Finset.Ico ⌈α * (N : ℝ)⌉₊ ⌈α * X⌉₊ := by
        intro n hn; simp only [s1, s2, Finset.mem_sdiff, Finset.mem_Ico] at hn ⊢; omega
      have hc1 := (Finset.card_le_card hsub1).trans (by rw [Nat.card_Ico])
      have hc2 := (Finset.card_le_card hsub2).trans (by rw [Nat.card_Ico])
      omega
    have hdiff_eq : (∑ n ∈ s1, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) -
        (∑ n ∈ s2, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) =
        (∑ n ∈ s1 \ s2, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) -
        (∑ n ∈ s2 \ s1, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := s1) (s₂ := s2)),
        ← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := s1) (s₂ := s2))]
      simp only [Finset.sdiff_inter_self_left, Finset.sdiff_inter_self_right]; ring
    rw [hdiff_eq]
    calc |(∑ n ∈ s1 \ s2, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) -
            (∑ n ∈ s2 \ s1, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ))|
        ≤ (∑ n ∈ s1 \ s2, |(ArithmeticFunction.moebius n : ℝ) / (n : ℝ)|) +
          (∑ n ∈ s2 \ s1, |(ArithmeticFunction.moebius n : ℝ) / (n : ℝ)|) :=
          (abs_sub _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _))
      _ ≤ (∑ _n ∈ s1 \ s2, (1 : ℝ) / (N : ℝ)) + (∑ _n ∈ s2 \ s1, (1 : ℝ) / (N : ℝ)) :=
          add_le_add
            (Finset.sum_le_sum fun n hn => hterm_le n (Finset.mem_union_left _ (Finset.mem_sdiff.mp hn).1))
            (Finset.sum_le_sum fun n hn => hterm_le n (Finset.mem_union_right _ (Finset.mem_sdiff.mp hn).1))
      _ = (((s1 \ s2).card + (s2 \ s1).card : ℕ) : ℝ) / (N : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ 4 / (N : ℝ) := by
          exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hN_pos.le
  unfold elemT
  have h1 := hdiff_Ico (α := eA) (β := eB) (by unfold eA; norm_num) (by unfold eA; norm_num)
    (by unfold eA eB; norm_num) (by unfold eB; norm_num)
  have h2 := hdiff_Ico (α := eB) (β := eC) (by unfold eB; norm_num) (by unfold eB; norm_num)
    (by unfold eB eC; norm_num) (by unfold eC; norm_num)
  have hre : ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) := by intros; ring
  rw [hre]
  calc |(∑ n ∈ Finset.Ico ⌈eA * X⌉₊ ⌈eB * X⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) -
          (∑ n ∈ Finset.Ico ⌈eA * (N : ℝ)⌉₊ ⌈eB * (N : ℝ)⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) -
        ((∑ n ∈ Finset.Ico ⌈eB * X⌉₊ ⌈eC * X⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)) -
          (∑ n ∈ Finset.Ico ⌈eB * (N : ℝ)⌉₊ ⌈eC * (N : ℝ)⌉₊, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ)))|
      ≤ 4 / (N : ℝ) + 4 / (N : ℝ) := (abs_sub _ _).trans (add_le_add h1 h2)
    _ = 8 / (N : ℝ) := by ring

end GreenV7.A11Seam
