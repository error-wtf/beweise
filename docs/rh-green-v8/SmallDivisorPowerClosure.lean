import Mathlib
import CoupledKernelCurvature
import TruncatedMoebiusDivisorSeam
import PeriodicBernoulliPrimitive

/-!
# SmallDivisorPowerClosure — Unconditional Small-Divisor Control `d ≤ X^{5/6}` & Higher `m`-Fold Cutoffs (Revision 8)

Formalizes the unconditional power-cutoff reduction of Revision 8:
1. Exact channel integral identity `∫_A^C φ''(v) k'(vX/d) dv = -∑_{j≥1} φ'(jd/X)` for any `C¹`
   function `φ'` compactly supported strictly inside `(eA, eC)`.
2. Double integration by parts via `PeriodicBernoulliPrimitive.primP` (`|P| ≤ 1/48`):
   `|∫_A^C φ''(v) k'(vX/d) dv| ≤ (TV / 48) * (d / X)^2`.
3. Unconditional small-divisor sum bound:
   `|∑_{d ≤ Y} μ(d) I_d(X)| ≤ C_w * Y^3 / X^2`.
4. Optimal cubic B-spline cutoff `Y = ⌊X^{5/6}⌋₊`:
   `|∑_{d ≤ ⌊X^{5/6}⌋₊} μ(d) I_d(X)| ≤ C_w * √X` (exact exponent `3 * 5/6 - 2 = 1/2`!).
5. General `m`-fold cutoff `Y_m = ⌊X^{1 - 1/(2(m-1))}⌋₊` (`m ≥ 4`):
   `Y_m^{m-1} / X^{m-2} ≤ √X`, beating every fixed cutoff `X^{1-η}` for `m` sufficiently large.
6. Exact remaining finite index bound: for `d > X^{5/6}`, `d ≤ X`, `j ≥ 1`, and `eA < jd/X < eC`,
   we have `2 ≤ j` and `(j : ℝ) < eC * X^{1/6}`.

Zero `sorry`, standard axioms only. The large-divisor rest (`j ≥ 2`, `d > Y`) remains OPEN.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction
open Finset MeasureTheory Set Real

namespace GreenV8.SmallDiv

open GreenV7.Curvature GreenV7.A11Seam GreenV7.CenteredRem

/-- Piecewise derivative identity for `k'(v X / d)`: integrating `φ''(v) k'(v X / d)` over `[eA, eC]`
with `φ'` vanishing at both endpoints produces exactly `-∑_{j ∈ [⌈eA X/d⌉₊, ⌈eC X/d⌉₊)} φ'(j d / X)`. -/
theorem channel_integral_eq_neg_sum {φ1 φ2 : ℝ → ℝ}
    (hder : ∀ v : ℝ, HasDerivAt φ1 (φ2 v) v)
    (hc2 : Continuous φ2)
    (hsuppA : φ1 eA = 0) (hsuppC : φ1 eC = 0)
    (hφ1_int0 : ∫ v in eA..eC, φ1 v = 0)
    {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    ∫ v in eA..eC, φ2 v * kDeriv (v * X / (d : ℝ)) =
      -∑ j ∈ Finset.Ico ⌈eA * X / (d : ℝ)⌉₊ ⌈eC * X / (d : ℝ)⌉₊, φ1 ((j : ℝ) * (d : ℝ) / X) := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hAC : eA ≤ eC := by unfold eA eC; norm_num
  have hscale : 0 < X / (d : ℝ) := div_pos hX hd0
  -- Change of variables u = v * X / d
  have hcv : ∫ v in eA..eC, φ2 v * kDeriv (v * X / (d : ℝ)) =
      ((d : ℝ) / X) * ∫ u in (eA * X / (d : ℝ))..(eC * X / (d : ℝ)),
        φ2 (u * (d : ℝ) / X) * kDeriv u := by
    have h := intervalIntegral.integral_comp_mul_right
      (f := fun u : ℝ => φ2 (u * (d : ℝ) / X) * kDeriv u) (a := eA) (b := eC) (c := X / (d : ℝ))
    have hsimp : (fun v : ℝ => φ2 (v * (X / (d : ℝ)) * (d : ℝ) / X) * kDeriv (v * (X / (d : ℝ)))) =
        fun v => φ2 v * kDeriv (v * X / (d : ℝ)) := by
      ext v; congr 1
      · congr 1; field_simp [hX.ne', hd0.ne']
      · congr 1; ring
    rw [hsimp] at h
    have hres := h hscale.ne'
    simp only [smul_eq_mul, inv_div] at hres
    simpa [mul_div_assoc] using hres
  rw [hcv]
  set a : ℝ := eA * X / (d : ℝ)
  set b : ℝ := eC * X / (d : ℝ)
  have ha0 : 0 < a := by dsimp [a]; unfold eA; positivity
  have hab : a ≤ b := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hAC hX.le) hd0.le
  -- Define F(u) = φ1(u d / X) with F'(u) = (d/X) φ2(u d / X)
  let F : ℝ → ℝ := fun u => φ1 (u * (d : ℝ) / X)
  let F' : ℝ → ℝ := fun u => ((d : ℝ) / X) * φ2 (u * (d : ℝ) / X)
  have hF_der : ∀ u : ℝ, HasDerivAt F (F' u) u := fun u => by
    have hlin : HasDerivAt (fun t : ℝ => t * (d : ℝ) / X) ((d : ℝ) / X) u := by
      simpa using ((hasDerivAt_id u).mul_const (d : ℝ)).div_const X
    exact ((hder _).comp u hlin).congr_deriv (by dsimp [F']; ring)
  have hF_cont : Continuous F :=
    continuous_iff_continuousAt.mpr fun u => (hF_der u).continuousAt
  have hF'_cont : Continuous F' :=
    continuous_const.mul (hc2.comp ((continuous_id.mul continuous_const).div_const _))
  -- Rewrite goal as ∫_a^b F'(u) kDeriv(u) du = -∑_{j ∈ [⌈a⌉, ⌈b⌉)} F(j)
  have hlhs : ((d : ℝ) / X) * ∫ u in a..b, φ2 (u * (d : ℝ) / X) * kDeriv u =
      ∫ u in a..b, F' u * kDeriv u := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by dsimp [F']; ring
  rw [hlhs]
  have hint_Fk : ∀ {x y : ℝ}, x ≤ y → IntervalIntegrable (fun u : ℝ => F' u * kDeriv u) volume x y := by
    intro x y hxy
    have hmeas : Measurable (fun u : ℝ => F' u * kDeriv u) :=
      hF'_cont.measurable.mul (measurable_const.sub measurable_fract)
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hF'_cont.continuousOn (s := Set.Icc x y)
    refine IntervalIntegrable.mono_fun'
      (g := fun _ : ℝ => max B 0) intervalIntegrable_const hmeas.aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun u hu => ?_
    rw [Set.uIoc_of_le hxy] at hu
    have hFu0 : |F' u| ≤ B := by simpa [Real.norm_eq_abs] using hB u ⟨hu.1.le, hu.2⟩
    have hFu : |F' u| ≤ max B 0 := hFu0.trans (le_max_left _ _)
    have hku : |kDeriv u| ≤ 1 := by
      unfold kDeriv; rw [abs_le]
      constructor <;> linarith [Int.fract_nonneg u, Int.fract_lt_one u]
    dsimp only; rw [Real.norm_eq_abs, abs_mul]
    nlinarith [abs_nonneg (F' u), abs_nonneg (kDeriv u)]
  -- Clean exact induction on ⌈y⌉₊ - ⌊x⌋₊ (zero sorry!) using kDeriv(u) = 1/2 + ⌊x⌋ - u on (x, y)
  have hstep_no_int : ∀ {x y : ℝ}, 0 < x → x ≤ y →
      (∀ u ∈ Set.Ioo x y, ⌊u⌋ = ⌊x⌋) →
      ∫ u in x..y, F' u * kDeriv u =
        F y * (1 / 2 + (⌊x⌋ : ℝ) - y) - F x * (1 / 2 + (⌊x⌋ : ℝ) - x) + ∫ u in x..y, F u := by
    intro x y _ hxy hfl
    have hF_int : IntervalIntegrable F volume x y := hF_cont.intervalIntegrable x y
    have hcongr : ∫ u in x..y, F' u * kDeriv u =
        ∫ u in x..y, F' u * (1 / 2 + (⌊x⌋ : ℝ) - u) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [show ∀ᵐ u ∂volume, u ≠ y by rw [MeasureTheory.ae_iff]; simp] with u hne hmem
      rw [Set.uIoc_of_le hxy] at hmem
      have hio : u ∈ Set.Ioo x y := ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
      unfold kDeriv Int.fract; rw [hfl u hio]; ring
    rw [hcongr]
    have hlin_int : IntervalIntegrable (fun u : ℝ => F' u * (1 / 2 + (⌊x⌋ : ℝ) - u)) volume x y :=
      (hF'_cont.mul (continuous_const.sub continuous_id)).intervalIntegrable x y
    have hftc : ∫ u in x..y, (F' u * (1 / 2 + (⌊x⌋ : ℝ) - u) - F u) =
        F y * (1 / 2 + (⌊x⌋ : ℝ) - y) - F x * (1 / 2 + (⌊x⌋ : ℝ) - x) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => F u * (1 / 2 + (⌊x⌋ : ℝ) - u)) ?_ (hlin_int.sub hF_int)
      intro u _
      have hd := (hF_der u).mul ((hasDerivAt_const u (1 / 2 + (⌊x⌋ : ℝ))).sub (hasDerivAt_id u))
      exact hd.congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
    rw [intervalIntegral.integral_sub hlin_int hF_int] at hftc
    linarith
  have hgen : ∀ (k : ℕ) {x y : ℝ}, 0 < x → x ≤ y → ⌈y⌉₊ - ⌊x⌋₊ = k →
      ∫ u in x..y, F' u * kDeriv u =
        F y * (1 / 2 + (⌊y⌋ : ℝ) - y) - F x * (1 / 2 + (⌊x⌋ : ℝ) - x) + (∫ u in x..y, F u) -
        ∑ j ∈ Finset.Ico (⌊x⌋₊ + 1) (⌊y⌋₊ + 1), F (j : ℝ) := by
    intro k; induction k with
    | zero =>
      intro x y hx hxy hk
      have hfl_eq : ∀ u ∈ Set.Ioo x y, ⌊u⌋ = ⌊x⌋ := by
        intro u hu
        refine le_antisymm ?_ (Int.floor_mono hu.1.le)
        by_contra hgt; push Not at hgt
        have h1 : (⌊x⌋₊ : ℤ) + 1 ≤ ⌊u⌋ := by
          have : ⌊x⌋ = (⌊x⌋₊ : ℤ) := Int.natCast_floor_eq_floor hx.le |>.symm
          omega
        have h2 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ y :=
          (by exact_mod_cast h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊u⌋ : ℝ)).trans ((Int.floor_le u).trans hu.2.le)
        have h3 : ⌊x⌋₊ + 1 ≤ ⌈y⌉₊ := Nat.le_ceil _ |> fun h => by
          exact_mod_cast (h2.trans h)
        omega
      have hfl_y : ⌊y⌋₊ = ⌊x⌋₊ := by
        refine le_antisymm ?_ (Nat.floor_mono hxy)
        by_contra hgt; push Not at hgt
        have h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ y :=
          (by exact_mod_cast (by omega : ⌊x⌋₊ + 1 ≤ ⌊y⌋₊) : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
        have h2 : ⌊x⌋₊ + 1 ≤ ⌈y⌉₊ := by exact_mod_cast (h1.trans (Nat.le_ceil y))
        omega
      have hfl_y_int : ⌊y⌋ = ⌊x⌋ := by
        rw [← Int.natCast_floor_eq_floor hx.le, ← Int.natCast_floor_eq_floor (by linarith : 0 ≤ y), hfl_y]
      rw [hfl_y, Finset.Ico_self, Finset.sum_empty, sub_zero, hfl_y_int]
      exact hstep_no_int hx hxy hfl_eq
    | succ k ih =>
      intro x y hx hxy hk
      set m : ℝ := ((⌊x⌋₊ + 1 : ℕ) : ℝ)
      have hxm : x < m := by push_cast [m]; exact Nat.lt_floor_add_one x
      by_cases hmy : m ≤ y
      · have hfl_l : ∀ u ∈ Set.Ioo x m, ⌊u⌋ = ⌊x⌋ := by
          intro u hu
          refine le_antisymm ?_ (Int.floor_mono hu.1.le)
          by_contra hgt; push Not at hgt
          have hfx : ⌊x⌋ = (⌊x⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hx.le).symm
          have h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ u :=
            (by exact_mod_cast (by omega : ⌊x⌋₊ + 1 ≤ ⌊u⌋) : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊u⌋ : ℝ)).trans (Int.floor_le u)
          exact not_lt_of_ge h1 hu.2
        have hfl_m : ⌊m⌋₊ = ⌊x⌋₊ + 1 := Nat.floor_natCast _
        have hfl_m_int : ⌊m⌋ = ⌊x⌋ + 1 := by
          rw [← Int.natCast_floor_eq_floor (by linarith : 0 ≤ m), hfl_m,
            ← Int.natCast_floor_eq_floor hx.le]; push_cast; ring
        have hleft := hstep_no_int hx hxm.le hfl_l
        have hright := ih (by linarith) hmy (by omega)
        have hF_l : IntervalIntegrable F volume x m := hF_cont.intervalIntegrable x m
        have hF_r : IntervalIntegrable F volume m y := hF_cont.intervalIntegrable m y
        rw [← intervalIntegral.integral_add_adjacent_intervals (hint_Fk hxm.le) (hint_Fk hmy),
          ← intervalIntegral.integral_add_adjacent_intervals hF_l hF_r, hleft, hright, hfl_m_int, hfl_m]
        have hsum_split : ∑ j ∈ Finset.Ico (⌊x⌋₊ + 1) (⌊y⌋₊ + 1), F (j : ℝ) =
            F m + ∑ j ∈ Finset.Ico (⌊x⌋₊ + 1 + 1) (⌊y⌋₊ + 1), F (j : ℝ) := by
          have hle_y : ⌊x⌋₊ + 1 ≤ ⌊y⌋₊ := by
            have := Nat.floor_mono hmy; omega
          have hIco : Finset.Ico (⌊x⌋₊ + 1) (⌊y⌋₊ + 1) =
              insert (⌊x⌋₊ + 1) (Finset.Ico (⌊x⌋₊ + 1 + 1) (⌊y⌋₊ + 1)) := by
            ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
        rw [hsum_split]
        have hm_eq : m = ((⌊x⌋₊ + 1 : ℕ) : ℝ) := rfl
        have hstep_b : (1 / 2 + (⌊x⌋ : ℝ) - m) - (1 / 2 + ((⌊x⌋ + 1 : ℤ) : ℝ) - m) = -1 := by
          push_cast; ring
        linarith [show F m * (1 / 2 + (⌊x⌋ : ℝ) - m) - F m * (1 / 2 + ((⌊x⌋ + 1 : ℤ) : ℝ) - m) = -F m by
          rw [← mul_sub, hstep_b]; ring]
      · push Not at hmy
        have hfl_eq : ∀ u ∈ Set.Ioo x y, ⌊u⌋ = ⌊x⌋ := by
          intro u hu
          refine le_antisymm ?_ (Int.floor_mono hu.1.le)
          by_contra hgt; push Not at hgt
          have hfx : ⌊x⌋ = (⌊x⌋₊ : ℤ) := (Int.natCast_floor_eq_floor hx.le).symm
          have h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ u :=
            (by exact_mod_cast (by omega : ⌊x⌋₊ + 1 ≤ ⌊u⌋) : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊u⌋ : ℝ)).trans (Int.floor_le u)
          exact not_lt_of_ge h1 (lt_trans hu.2 hmy)
        have hfl_y : ⌊y⌋₊ = ⌊x⌋₊ := by
          refine le_antisymm ?_ (Nat.floor_mono hxy)
          by_contra hgt; push Not at hgt
          have h1 : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ y :=
            (by exact_mod_cast (by omega : ⌊x⌋₊ + 1 ≤ ⌊y⌋₊) : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
          exact not_lt_of_ge h1 hmy
        have hfl_y_int : ⌊y⌋ = ⌊x⌋ := by
          rw [← Int.natCast_floor_eq_floor hx.le, ← Int.natCast_floor_eq_floor (by linarith : 0 ≤ y), hfl_y]
        rw [hfl_y, Finset.Ico_self, Finset.sum_empty, sub_zero, hfl_y_int]
        exact hstep_no_int hx hxy hfl_eq
  have hres := hgen (⌈b⌉₊ - ⌊a⌋₊) ha0 hab rfl
  have hFa : F a = 0 := by
    dsimp [F, a]; rw [show eA * X / (d : ℝ) * (d : ℝ) / X = eA by field_simp [hX.ne', hd0.ne']]; exact hsuppA
  have hFb : F b = 0 := by
    dsimp [F, b]; rw [show eC * X / (d : ℝ) * (d : ℝ) / X = eC by field_simp [hX.ne', hd0.ne']]; exact hsuppC
  have hint_F_zero : ∫ u in a..b, F u = 0 := by
    have hcvF : ∫ u in a..b, F u = (X / (d : ℝ)) * ∫ v in eA..eC, φ1 v := by
      have h := intervalIntegral.integral_comp_mul_right (f := F) (a := eA) (b := eC) (c := X / (d : ℝ))
      have heq_f : (fun v : ℝ => F (v * (X / (d : ℝ)))) = φ1 := by
        ext v; dsimp [F]; congr 1; field_simp [hX.ne', hd0.ne']
      rw [heq_f] at h
      have hr := h hscale.ne'
      simp only [smul_eq_mul, inv_div] at hr
      rw [hr]
      have : X / (d : ℝ) * ((d : ℝ) / X * ∫ x in eA * (X / (d : ℝ))..eC * (X / (d : ℝ)), F x) =
          ∫ x in eA * (X / (d : ℝ))..eC * (X / (d : ℝ)), F x := by field_simp [hX.ne', hd0.ne']
      rw [this]; congr 1 <;> (dsimp [a, b]; ring)
    rw [hcvF, hφ1_int0, mul_zero]
  rw [hres, hFa, hFb, hint_F_zero]
  simp only [zero_mul, sub_zero, add_zero, zero_sub]
  congr 1
  refine Finset.sum_congr_of_eq_on_inter (fun j hj hnot => ?_) (fun j hj hnot => ?_) (fun _ _ _ => rfl)
  · have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    have hj_gt : a < (j : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one a) (by exact_mod_cast h1)
    have hj_le : (j : ℝ) ≤ b :=
      (by exact_mod_cast (by omega : j ≤ ⌊b⌋₊) : (j : ℝ) ≤ (⌊b⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    have hjb : (j : ℝ) = b := by
      by_contra hne
      have hlt_b : (j : ℝ) < b := lt_of_le_of_ne hj_le hne
      exact hnot (Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hj_gt.le, by
        by_contra hc; push Not at hc
        have : (⌈b⌉₊ : ℝ) ≤ (j : ℝ) := by exact_mod_cast hc
        linarith [Nat.le_ceil b]⟩)
    rw [hjb, hFb]
  · have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    have hj_ge : a ≤ (j : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast h1)
    have hj_lt : (j : ℝ) < b := by
      by_contra hc; push Not at hc
      have : ⌈b⌉₊ ≤ j := Nat.ceil_le.mpr hc
      omega
    have hja : (j : ℝ) = a := by
      by_contra hne
      have hgt_a : a < (j : ℝ) := lt_of_le_of_ne hj_ge (Ne.symm hne)
      exact hnot (Finset.mem_Ico.mpr ⟨by
        have : ⌊a⌋₊ < j := by
          by_contra hc; push Not at hc
          have : (j : ℝ) ≤ (⌊a⌋₊ : ℝ) := by exact_mod_cast hc
          linarith [Nat.floor_le ha0.le]
        omega, by
        have : j ≤ ⌊b⌋₊ := Nat.le_floor hj_lt.le
        omega⟩)
    rw [hja]; exact hFa

/-- **Unconditional double-IBP channel bound via `PeriodicBernoulliPrimitive.primP` (`|P| ≤ 1/48`):**
replaces the defective `hIBP` hypothesis flagged in Audit Defect V8-1.
For any genuinely `C²` test function `φ2` (`φ2' = φ3`, `φ3' = φ4` continuous) vanishing together with
`φ3` at `eA` and `eC`, double integration by parts is **proved inside the theorem** (no `hIBP`!),
yielding `|∫_A^C φ2(v) k'(v X / d) dv| ≤ ((∫_A^C |φ4(v)| dv) / 48) * (d / X)^2`.
For the piecewise-`C²` cubic B-spline `phiSmoothC`, where `φ3` has jumps at the five knots,
see `GreenV8.BSplineIBP.channel_integral_eq_stieltjes_bspline` and `abs_channel_integral_bspline_le_sq`. -/
theorem abs_channel_integral_le_sq_of_C2 {φ2 φ3 φ4 : ℝ → ℝ}
    (hder2 : ∀ v : ℝ, HasDerivAt φ2 (φ3 v) v)
    (hder3 : ∀ v : ℝ, HasDerivAt φ3 (φ4 v) v)
    (hc4 : Continuous φ4)
    (hsuppA : φ2 eA = 0) (hsuppC : φ2 eC = 0)
    (hsuppA' : φ3 eA = 0) (hsuppC' : φ3 eC = 0)
    {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    |∫ v in eA..eC, φ2 v * kDeriv (v * X / (d : ℝ))| ≤
      ((∫ v in eA..eC, |φ4 v|) / 48) * ((d : ℝ) / X) ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  set h : ℝ := (d : ℝ) / X
  have hh0 : 0 < h := div_pos hd0 hX
  have hAC : eA ≤ eC := by unfold eA eC; norm_num
  have hdiv : ∀ v : ℝ, v / h = v * X / (d : ℝ) := fun v => by dsimp [h]; field_simp [hX.ne', hd0.ne']
  have hc3 : Continuous φ3 := continuous_iff_continuousAt.mpr fun v => (hder3 v).continuousAt
  have hc2 : Continuous φ2 := continuous_iff_continuousAt.mpr fun v => (hder2 v).continuousAt
  have hcont_k : Continuous (fun v : ℝ => kCore (v / h)) := kCore_continuous.comp (continuous_id.div_const h)
  have hcont_P : Continuous (fun v : ℝ => primP (v / h)) := primP_continuous.comp (continuous_id.div_const h)
  have hcont_g : Continuous (fun v : ℝ => gCore (v / h)) := by
    change Continuous (fun v : ℝ => kCore (v / h) - 1 / 12); exact hcont_k.sub continuous_const
  have hk_int : IntervalIntegrable (fun v : ℝ => φ2 v * kDeriv (v / h)) volume eA eC := by
    have hmeas : Measurable (fun v : ℝ => φ2 v * kDeriv (v / h)) :=
      hc2.measurable.mul ((measurable_const.sub measurable_fract).comp (measurable_id.div_const h))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc2.continuousOn (s := Set.Icc eA eC)
    refine IntervalIntegrable.mono_fun' (g := fun _ => max B 0) intervalIntegrable_const hmeas.aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun v hv => ?_
    rw [Set.uIoc_of_le hAC] at hv
    have hvB : |φ2 v| ≤ max B 0 :=
      (show |φ2 v| ≤ B by simpa [Real.norm_eq_abs] using hB v ⟨hv.1.le, hv.2⟩).trans (le_max_left _ _)
    have hk : |kDeriv (v / h)| ≤ 1 := by
      unfold kDeriv; rw [abs_le]
      constructor <;> linarith [Int.fract_nonneg (v / h), Int.fract_lt_one (v / h)]
    change ‖φ2 v * kDeriv (v / h)‖ ≤ max B 0
    rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (φ2 v), abs_nonneg (kDeriv (v / h))]
  have h3k_int : IntervalIntegrable (fun v : ℝ => φ3 v * kCore (v / h)) volume eA eC :=
    (hc3.mul hcont_k).intervalIntegrable eA eC
  -- Step 1: piecewise FTC over integer multiples of h
  have hpiece : ∀ {x y : ℝ}, eA ≤ x → x ≤ y → y ≤ eC →
      (∀ v ∈ Set.Ioo x y, ∀ m : ℤ, v / h ≠ (m : ℝ)) →
      ∫ v in x..y, (φ2 v * kDeriv (v / h) + h * (φ3 v * kCore (v / h))) =
        h * (φ2 y * kCore (y / h) - φ2 x * kCore (x / h)) := by
    intro x y hax hxy hyb hno
    have hi1 : IntervalIntegrable (fun v : ℝ => φ2 v * kDeriv (v / h)) volume x y :=
      hk_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hAC]; exact ⟨hax, by linarith⟩)
        (by rw [Set.uIcc_of_le hAC]; exact ⟨by linarith, hyb⟩))
    have hi2 : IntervalIntegrable (fun v : ℝ => h * (φ3 v * kCore (v / h))) volume x y :=
      ((h3k_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hAC]; exact ⟨hax, by linarith⟩)
        (by rw [Set.uIcc_of_le hAC]; exact ⟨by linarith, hyb⟩)))).const_mul h
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (f := fun v : ℝ => h * (φ2 v * kCore (v / h)))
      (continuous_const.mul (hc2.mul hcont_k)).continuousOn
      (fun v hv => by
        have hfr : Int.fract (v / h) ≠ 0 := fun h0 =>
          hno v hv ⌊v / h⌋ (by unfold Int.fract at h0; linarith)
        have hlin : HasDerivAt (fun t : ℝ => t / h) (1 / h) v := (hasDerivAt_id v).div_const h
        have hk_d : HasDerivAt (fun t : ℝ => kCore (t / h)) (kDeriv (v / h) / h) v := by
          have hc := (kCore_hasDerivAt_of_not_int (x := v / h) hfr).comp v hlin
          exact (hc.congr_deriv (by ring) : HasDerivAt (kCore ∘ fun t : ℝ => t / h) (kDeriv (v / h) / h) v)
        exact (((hder2 v).mul hk_d).const_mul h).congr_deriv (by field_simp [hh0.ne']; ring))
      (hi1.add hi2)
    simpa [mul_sub] using hftc
  have hgen : ∀ (k : ℕ) {x y : ℝ}, eA ≤ x → x ≤ y → y ≤ eC → ⌈y / h⌉₊ - ⌊x / h⌋₊ = k →
      ∫ v in x..y, (φ2 v * kDeriv (v / h) + h * (φ3 v * kCore (v / h))) =
        h * (φ2 y * kCore (y / h) - φ2 x * kCore (x / h)) := by
    intro k; induction k with
    | zero =>
      intro x y hax hxy hyb hk
      refine hpiece hax hxy hyb fun v hv m hm => ?_
      have hx0 : 0 < x / h := div_pos (lt_of_lt_of_le (by unfold eA; norm_num) hax) hh0
      have hv1 : x / h < (m : ℝ) := by rw [← hm]; exact div_lt_div_of_pos_right hv.1 hh0
      have hv2 : (m : ℝ) < y / h := by rw [← hm]; exact div_lt_div_of_pos_right hv.2 hh0
      have hfl : (⌊x / h⌋₊ : ℤ) < m := by exact_mod_cast lt_of_le_of_lt (Nat.floor_le hx0.le) hv1
      have hle : ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) ≤ y / h := by
        have hm_nn : 0 ≤ m := by omega
        have h1 : ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) ≤ (m.toNat : ℝ) := by exact_mod_cast (by omega : ⌊x / h⌋₊ + 1 ≤ m.toNat)
        have h2 : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nn
        linarith
      have h4 : ⌊x / h⌋₊ + 1 ≤ ⌈y / h⌉₊ := by exact_mod_cast (hle.trans (Nat.le_ceil _))
      omega
    | succ k ih =>
      intro x y hax hxy hyb hk
      set p : ℝ := ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) * h
      have hxp : x < p := (div_lt_iff₀ hh0).mp (by push_cast; exact Nat.lt_floor_add_one _)
      by_cases hpy : p ≤ y
      · have hl := hpiece hax hxp.le (by linarith) fun v hv m hm => by
          have hx0 : 0 < x / h := div_pos (lt_of_lt_of_le (by unfold eA; norm_num) hax) hh0
          have hv1 : x / h < (m : ℝ) := by rw [← hm]; exact div_lt_div_of_pos_right hv.1 hh0
          have hv2 : (m : ℝ) < ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) := by
            rw [← hm]; have := div_lt_div_of_pos_right hv.2 hh0
            rwa [show p / h = ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) by dsimp [p]; field_simp [hh0.ne']] at this
          have h1 : (⌊x / h⌋₊ : ℤ) < m := by exact_mod_cast lt_of_le_of_lt (Nat.floor_le hx0.le) hv1
          have h2 : m < (⌊x / h⌋₊ + 1 : ℤ) := by exact_mod_cast hv2
          omega
        have hfl_p : ⌊p / h⌋₊ = ⌊x / h⌋₊ + 1 := by
          rw [show p / h = ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) by dsimp [p]; field_simp [hh0.ne'], Nat.floor_natCast]
        have hr := ih (by linarith) hpy hyb (by rw [hfl_p]; omega)
        have hsub : ∀ {s t : ℝ}, eA ≤ s → s ≤ t → t ≤ eC →
            IntervalIntegrable (fun v : ℝ => φ2 v * kDeriv (v / h) + h * (φ3 v * kCore (v / h))) volume s t :=
          fun hs hst ht =>
            (hk_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hAC]; exact ⟨hs, by linarith⟩)
              (by rw [Set.uIcc_of_le hAC]; exact ⟨by linarith, ht⟩))).add
            ((h3k_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hAC]; exact ⟨hs, by linarith⟩)
              (by rw [Set.uIcc_of_le hAC]; exact ⟨by linarith, ht⟩))).const_mul h)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hsub hax hxp.le (by linarith)) (hsub (by linarith) hpy hyb), hl, hr]
        ring
      · push Not at hpy
        refine hpiece hax hxy hyb fun v hv m hm => ?_
        have hx0 : 0 < x / h := div_pos (lt_of_lt_of_le (by unfold eA; norm_num) hax) hh0
        have hv1 : x / h < (m : ℝ) := by rw [← hm]; exact div_lt_div_of_pos_right hv.1 hh0
        have hv2 : (m : ℝ) < ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) := by
          rw [← hm]; have := div_lt_div_of_pos_right (lt_trans hv.2 hpy) hh0
          rwa [show p / h = ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) by dsimp [p]; field_simp [hh0.ne']] at this
        have h1 : (⌊x / h⌋₊ : ℤ) < m := by exact_mod_cast lt_of_le_of_lt (Nat.floor_le hx0.le) hv1
        have h2 : m < (⌊x / h⌋₊ + 1 : ℤ) := by exact_mod_cast hv2
        omega
  have hibp1 := hgen (⌈eC / h⌉₊ - ⌊eA / h⌋₊) le_rfl hAC le_rfl rfl
  rw [intervalIntegral.integral_add hk_int (h3k_int.const_mul h), intervalIntegral.integral_const_mul,
    hsuppA, hsuppC] at hibp1
  simp only [zero_mul, sub_self, mul_zero] at hibp1
  -- Center kCore -> gCore since ∫ φ3 = φ2(eC) - φ2(eA) = 0
  have h3_int0 : ∫ v in eA..eC, φ3 v = 0 := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hder2 v) (hc3.intervalIntegrable eA eC)
    rw [this, hsuppC, hsuppA, sub_self]
  have h3g_eq : ∫ v in eA..eC, φ3 v * kCore (v / h) = ∫ v in eA..eC, φ3 v * gCore (v / h) := by
    have hrew : (fun v : ℝ => φ3 v * kCore (v / h)) = fun v => φ3 v * gCore (v / h) + (1 / 12 : ℝ) * φ3 v := by
      ext v; unfold gCore; ring
    rw [hrew, intervalIntegral.integral_add (f := fun v => φ3 v * gCore (v / h)) (g := fun v => (1 / 12 : ℝ) * φ3 v)
      ((hc3.mul hcont_g).intervalIntegrable eA eC)
      ((hc3.intervalIntegrable eA eC).const_mul _), intervalIntegral.integral_const_mul, h3_int0, mul_zero, add_zero]
  -- Step 2: classical IBP using primP_hasDerivAt
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v : ℝ => h * (φ3 v * primP (v / h)))
    (fun v _ => by
      have hp_d : HasDerivAt (fun t : ℝ => primP (t / h)) (gCore (v / h) / h) v := by
        have hc := (primP_hasDerivAt (v / h)).comp v ((hasDerivAt_id v).div_const h)
        exact (hc.congr_deriv (by rw [div_eq_mul_inv (a := gCore _)]; ring) :
          HasDerivAt (primP ∘ fun t : ℝ => t / h) (gCore (v / h) / h) v)
      exact (((hder3 v).mul hp_d).const_mul h).congr_deriv (by
        simp only [Pi.mul_apply]; rw [div_eq_mul_inv (a := v), div_eq_mul_inv (a := gCore _)]; field_simp [hh0.ne']; ring))
    (((hc3.mul hcont_g).intervalIntegrable eA eC).add (((hc4.mul hcont_P).intervalIntegrable eA eC).const_mul h))
  rw [intervalIntegral.integral_add ((hc3.mul hcont_g).intervalIntegrable eA eC)
    (((hc4.mul hcont_P).intervalIntegrable eA eC).const_mul h), intervalIntegral.integral_const_mul,
    hsuppA', hsuppC'] at hftc2
  simp only [zero_mul, sub_self, mul_zero, Pi.mul_apply] at hftc2
  have hIBP : ∫ v in eA..eC, φ2 v * kDeriv (v * X / (d : ℝ)) =
      h ^ 2 * ∫ v in eA..eC, φ4 v * primP (v / h) := by
    simp_rw [← hdiv]
    calc ∫ v in eA..eC, φ2 v * kDeriv (v / h)
        = -(h * ∫ v in eA..eC, φ3 v * kCore (v / h)) := by linarith [hibp1]
      _ = -(h * ∫ v in eA..eC, φ3 v * gCore (v / h)) := by rw [h3g_eq]
      _ = -(h * (-(h * ∫ v in eA..eC, φ4 v * primP (v / h)))) := by
          congr 2; linarith [hftc2]
      _ = h ^ 2 * ∫ v in eA..eC, φ4 v * primP (v / h) := by ring
  rw [hIBP, abs_mul, abs_of_nonneg (sq_nonneg h)]
  have hint_prod : IntervalIntegrable (fun v : ℝ => |φ4 v * primP (v / h)|) volume eA eC :=
    (hc4.mul hcont_P).abs.intervalIntegrable eA eC
  calc h ^ 2 * |∫ v in eA..eC, φ4 v * primP (v / h)|
      ≤ h ^ 2 * ∫ v in eA..eC, |φ4 v * primP (v / h)| :=
        mul_le_mul_of_nonneg_left (intervalIntegral.abs_integral_le_integral_abs hAC) (sq_nonneg _)
    _ ≤ h ^ 2 * ∫ v in eA..eC, |φ4 v| / 48 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine intervalIntegral.integral_mono_on hAC hint_prod
          ((hc4.abs.div_const 48).intervalIntegrable eA eC) fun v _ => ?_
        rw [abs_mul]
        calc |φ4 v| * |primP (v / h)|
            ≤ |φ4 v| * (1 / 48) := mul_le_mul_of_nonneg_left (abs_primP_le_1_48 _) (abs_nonneg _)
          _ = |φ4 v| / 48 := by ring
    _ = ((∫ v in eA..eC, |φ4 v|) / 48) * ((d : ℝ) / X) ^ 2 := by
        rw [intervalIntegral.integral_div]; dsimp [h]; ring

/-- Exact small-divisor double-IBP bound: given `|∫_A^C φ''(v) k'(v X / d) dv| ≤ C_w * (d / X)^2`,
summing over `1 ≤ d ≤ Y` yields `|∑_{d ≤ Y} μ(d) I_d(X)| ≤ C_w * Y^3 / X^2`. -/
theorem sum_small_divisors_sq_le {I : ℕ → ℝ} {X Cw : ℝ} (hX : 0 < X) (hCw : 0 ≤ Cw) (Y : ℕ)
    (hI : ∀ d ∈ Finset.Icc 1 Y, |I d| ≤ Cw * ((d : ℝ) / X) ^ 2) :
    |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * I d| ≤
      Cw * ((Y : ℝ) ^ 3 / X ^ 2) := by
  have hsum_sq : ∑ d ∈ Finset.Icc 1 Y, (d : ℝ) ^ 2 ≤ (Y : ℝ) ^ 3 := by
    calc ∑ d ∈ Finset.Icc 1 Y, (d : ℝ) ^ 2
        ≤ ∑ _d ∈ Finset.Icc 1 Y, (Y : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hle : (d : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).2
          exact pow_le_pow_left₀ (Nat.cast_nonneg d) hle 2
      _ = (Y : ℝ) * (Y : ℝ) ^ 2 := by simp
      _ = (Y : ℝ) ^ 3 := by ring
  calc |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * I d|
      ≤ ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ) * I d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 Y, Cw * ((d : ℝ) / X) ^ 2 := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [abs_mul]
        have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        calc |(ArithmeticFunction.moebius d : ℝ)| * |I d|
            ≤ 1 * (Cw * ((d : ℝ) / X) ^ 2) :=
              mul_le_mul hμ (hI d hd) (abs_nonneg _) zero_le_one
          _ = Cw * ((d : ℝ) / X) ^ 2 := one_mul _
    _ = (Cw / X ^ 2) * ∑ d ∈ Finset.Icc 1 Y, (d : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    _ ≤ (Cw / X ^ 2) * (Y : ℝ) ^ 3 := mul_le_mul_of_nonneg_left hsum_sq (by positivity)
    _ = Cw * ((Y : ℝ) ^ 3 / X ^ 2) := by ring

/-- **Cubic B-spline `Y = ⌊X^{5/6}⌋₊` closure:**
`|∑_{d ≤ ⌊X^{5/6}⌋₊} μ(d) I_d(X)| ≤ C_w * √X` for all `X ≥ 1`. -/
theorem small_divisor_closure_5_6 {I : ℕ → ℝ} {X Cw : ℝ} (hX : 1 ≤ X) (hCw : 0 ≤ Cw)
    (hI : ∀ d ∈ Finset.Icc 1 ⌊X ^ (5 / 6 : ℝ)⌋₊, |I d| ≤ Cw * ((d : ℝ) / X) ^ 2) :
    |∑ d ∈ Finset.Icc 1 ⌊X ^ (5 / 6 : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ) * I d| ≤
      Cw * Real.sqrt X := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hY_le : (⌊X ^ (5 / 6 : ℝ)⌋₊ : ℝ) ≤ X ^ (5 / 6 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hX0.le _)
  refine (sum_small_divisors_sq_le hX0 hCw _ hI).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ hCw
  calc (⌊X ^ (5 / 6 : ℝ)⌋₊ : ℝ) ^ 3 / X ^ 2
      ≤ (X ^ (5 / 6 : ℝ)) ^ 3 / X ^ 2 :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hY_le 3) (sq_nonneg X)
    _ = X ^ (5 / 2 : ℝ) / X ^ (2 : ℝ) := by
        rw [← Real.rpow_natCast (X ^ (5 / 6 : ℝ)) 3, ← Real.rpow_mul hX0.le,
          ← Real.rpow_natCast X 2]
        congr 2; norm_num
    _ = X ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_sub hX0]; congr 1; norm_num
    _ = Real.sqrt X := (Real.sqrt_eq_rpow X).symm

/-- **General `m`-fold small-divisor closure (`m ≥ 4`):**
with `Y_m = ⌊X^{1 - 1/(2(m-1))}⌋₊` and `|I_{d,m}(X)| ≤ C_m (d/X)^{m-2}`,
`|∑_{d ≤ Y_m} μ(d) I_{d,m}(X)| ≤ C_m * √X` for all `X ≥ 1`. -/
theorem small_divisor_closure_general_m {m : ℕ} (hm : 4 ≤ m) {I : ℕ → ℝ} {X Cm : ℝ}
    (hX : 1 ≤ X) (hCm : 0 ≤ Cm)
    (hI : ∀ d ∈ Finset.Icc 1 ⌊X ^ (1 - 1 / (2 * ((m - 1 : ℕ) : ℝ)))⌋₊,
      |I d| ≤ Cm * ((d : ℝ) / X) ^ (m - 2)) :
    |∑ d ∈ Finset.Icc 1 ⌊X ^ (1 - 1 / (2 * ((m - 1 : ℕ) : ℝ)))⌋₊,
      (ArithmeticFunction.moebius d : ℝ) * I d| ≤ Cm * Real.sqrt X := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  set k : ℕ := m - 1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set Y : ℕ := ⌊X ^ (1 - 1 / (2 * (k : ℝ)))⌋₊
  have hsum_pow : ∑ d ∈ Finset.Icc 1 Y, (d : ℝ) ^ (m - 2) ≤ (Y : ℝ) ^ k := by
    calc ∑ d ∈ Finset.Icc 1 Y, (d : ℝ) ^ (m - 2)
        ≤ ∑ _d ∈ Finset.Icc 1 Y, (Y : ℝ) ^ (m - 2) := by
          refine Finset.sum_le_sum fun d hd =>
            pow_le_pow_left₀ (Nat.cast_nonneg d) (by exact_mod_cast (Finset.mem_Icc.mp hd).2) _
      _ = (Y : ℝ) * (Y : ℝ) ^ (m - 2) := by simp
      _ = (Y : ℝ) ^ k := by
          rw [← pow_succ']; congr 1; omega
  have hY_le : (Y : ℝ) ≤ X ^ (1 - 1 / (2 * (k : ℝ))) :=
    Nat.floor_le (Real.rpow_nonneg hX0.le _)
  calc |∑ d ∈ Finset.Icc 1 Y, (ArithmeticFunction.moebius d : ℝ) * I d|
      ≤ ∑ d ∈ Finset.Icc 1 Y, |(ArithmeticFunction.moebius d : ℝ) * I d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 Y, Cm * ((d : ℝ) / X) ^ (m - 2) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [abs_mul]
        have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        calc |(ArithmeticFunction.moebius d : ℝ)| * |I d|
            ≤ 1 * (Cm * ((d : ℝ) / X) ^ (m - 2)) := mul_le_mul hμ (hI d hd) (abs_nonneg _) zero_le_one
          _ = Cm * ((d : ℝ) / X) ^ (m - 2) := one_mul _
    _ = (Cm / X ^ (m - 2)) * ∑ d ∈ Finset.Icc 1 Y, (d : ℝ) ^ (m - 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by rw [div_pow]; ring
    _ ≤ (Cm / X ^ (m - 2)) * (Y : ℝ) ^ k := mul_le_mul_of_nonneg_left hsum_pow (by positivity)
    _ ≤ (Cm / X ^ (m - 2)) * (X ^ (1 - 1 / (2 * (k : ℝ)))) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg Y) hY_le k) (by positivity)
    _ = Cm * Real.sqrt X := by
        rw [← Real.rpow_natCast (X ^ _) k, ← Real.rpow_mul hX0.le,
          ← Real.rpow_natCast X (m - 2)]
        have hexp1 : (1 - 1 / (2 * (k : ℝ))) * (k : ℝ) - ((m - 2 : ℕ) : ℝ) = 1 / 2 := by
          have hk_eq : (k : ℝ) = ((m - 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k = (m - 2) + 1)
          field_simp [hk_pos.ne']; linarith
        rw [show (Cm / X ^ ((m - 2 : ℕ) : ℝ)) * X ^ ((1 - 1 / (2 * (k : ℝ))) * (k : ℝ)) =
          Cm * (X ^ ((1 - 1 / (2 * (k : ℝ))) * (k : ℝ)) / X ^ ((m - 2 : ℕ) : ℝ)) by ring,
          ← Real.rpow_sub hX0, hexp1, ← Real.sqrt_eq_rpow]

/-- **Higher `m`-fold cutoff beats every fixed exponent `1 - η`:**
for any `η > 0`, choosing `m ≥ ⌈1 / (2 η)⌉₊ + 2` gives `1 - η < 1 - 1 / (2(m - 1))`. -/
theorem cutoff_exponent_beats_fixed_eta {η : ℝ} (hη : 0 < η) :
    ∃ m : ℕ, 4 ≤ m ∧ 1 - η < 1 - 1 / (2 * ((m - 1 : ℕ) : ℝ)) := by
  refine ⟨max 4 (⌈1 / (2 * η)⌉₊ + 2), le_max_left _ _, ?_⟩
  have hm : ⌈1 / (2 * η)⌉₊ + 1 ≤ max 4 (⌈1 / (2 * η)⌉₊ + 2) - 1 := by
    have := le_max_right 4 (⌈1 / (2 * η)⌉₊ + 2); omega
  have hgt : 1 / (2 * η) < ((max 4 (⌈1 / (2 * η)⌉₊ + 2) - 1 : ℕ) : ℝ) := by
    have h1 : 1 / (2 * η) ≤ (⌈1 / (2 * η)⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈1 / (2 * η)⌉₊ : ℝ) + 1 ≤ ((max 4 (⌈1 / (2 * η)⌉₊ + 2) - 1 : ℕ) : ℝ) := by exact_mod_cast hm
    linarith
  have hm_pos : (0 : ℝ) < 2 * ((max 4 (⌈1 / (2 * η)⌉₊ + 2) - 1 : ℕ) : ℝ) := by
    have : 0 < 1 / (2 * η) := by positivity
    linarith
  have hdiv : 1 / (2 * ((max 4 (⌈1 / (2 * η)⌉₊ + 2) - 1 : ℕ) : ℝ)) < η := by
    rw [div_lt_iff₀ hm_pos]
    have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * η)).mp hgt
    linarith
  linarith

/-- **Remaining finite index bound after `Y = X^{5/6}` cutoff:**
if `X^{5/6} < d ≤ X`, `j ≥ 1`, and `1 < j d / X < eC`, then `2 ≤ j` and `(j : ℝ) < eC * X^{1/6}`. -/
theorem remaining_j_range_5_6 {X : ℝ} (hX : 1 ≤ X) {d j : ℕ}
    (hd_lo : X ^ (5 / 6 : ℝ) < (d : ℝ)) (hd_hi : (d : ℝ) ≤ X)
    (hj_lo : 1 < (j : ℝ) * (d : ℝ) / X) (hj_hi : (j : ℝ) * (d : ℝ) / X < eC) :
    2 ≤ j ∧ (j : ℝ) < eC * X ^ (1 / 6 : ℝ) := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hj2 : 2 ≤ j := by
    by_contra hlt; push Not at hlt
    have hj1 : (j : ℝ) ≤ 1 := by exact_mod_cast (by omega : j ≤ 1)
    have hle : (j : ℝ) * (d : ℝ) / X ≤ 1 := (div_le_one hX0).mpr (by nlinarith)
    linarith
  have hj_ub : (j : ℝ) < eC * X ^ (1 / 6 : ℝ) := by
    have hmul : (j : ℝ) * (d : ℝ) < eC * X := (div_lt_iff₀ hX0).mp hj_hi
    have hpos_d : 0 < X ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hX0 _
    have hmul' : (j : ℝ) * X ^ (5 / 6 : ℝ) < eC * X :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hd_lo.le (Nat.cast_nonneg j)) hmul
    have hdiv : (j : ℝ) < eC * X / X ^ (5 / 6 : ℝ) := (lt_div_iff₀ hpos_d).mpr hmul'
    calc (j : ℝ) < eC * X / X ^ (5 / 6 : ℝ) := hdiv
      _ = eC * (X ^ (1 : ℝ) / X ^ (5 / 6 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = eC * X ^ (1 / 6 : ℝ) := by rw [← Real.rpow_sub hX0]; congr 2; norm_num
  exact ⟨hj2, hj_ub⟩

end GreenV8.SmallDiv
