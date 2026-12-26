import Mathlib
import CoupledKernelCurvature
import TruncatedMoebiusDivisorSeam
import PeriodicBernoulliPrimitive
import SmoothTwoMomentProducer
import SmoothMellinFactorization
import SmallDivisorPowerClosure

/-!
# SmoothBSplineExactIBP — Exact Arithmetic Bridge, Stieltjes Double-IBP, Poisson Bound & Mellin Identity

Resolves Audit Defect V8-1 (`SmallDivisorPowerClosure.lean:276`) and Priorities 1, 2, and 6
of the Revision 8 mandatory audit correction (zero `sorry`, standard axioms only):

1. Exact derivatives of `bspline3`, `psiDelta delta`, and `phiSmoothC` (globally `C²`,
   piecewise `C⁴` on the four open knot intervals between `v_j = eB * exp(-4δ + 2jδ)`).
2. **Priorität 1:** Unconditional exact arithmetic bridge
   `BwC X = ∑_{1 ≤ d ≤ ⌊X⌋} μ(d) I_d(X) = ∑' n, μ(n) φ'(n / X)` and
   `BwC X / X = prodTW (fun y => y * φ'(y)) X` for all `X ≥ 1`.
3. **Priorität 2:** Exact piecewise-classical (Stieltjes) double IBP including all five knot jumps:
   `I_d(X) = (d/X)² * (∑_{j : Fin 4} ∫_{v_j}^{v_{j+1}} w''_reg(v) P(vX/d) dv + ∑_{j : Fin 5} Δw'(v_j) P(v_j X/d))`,
   plus the analytic total-variation constant `analyticCw`, unconditional `|I_d(X)| ≤ analyticCw * (d/X)²`,
   and unconditional `|∑_{d ≤ ⌊X^{5/6}⌋} μ(d) I_d(X)| ≤ analyticCw * √X` (zero `hIBP`!).
4. **Alternative Poisson control:** Exact Poisson formula `I_d(X) = -(X/d) * ∑'_{m : ℤ} 𝓕 f (m X / d)`,
   cubic Fourier decay `‖𝓕 f ξ‖ ≤ (48 * analyticCw) / (2π |ξ|)³`, and
   `|I_d(X)| ≤ (ζ_ℝ(3) / (4π³)) * (48 * analyticCw) * (d/X)²`.
5. **Priorität 6:** Concrete Mellin transform `∫_{eA}^{eC} (y φ'(y)) y^{z-1} dy = mellinFactorM 4 z`,
   direct product identity for `BwC X / X` on `Re z > 0`, and `E_w(s) = W(s) / s` for `s ≠ 0`.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Real
open Finset MeasureTheory Set Real Complex Filter

namespace GreenV8.BSplineIBP

open GreenV7.Curvature GreenV7.A11Seam GreenV7.CenteredRem GreenV7.SmoothProducer
open GreenV8.SmoothMellin GreenV8.SmallDiv

/-! ### Section 1: Explicit derivatives of `bspline3` and `psiDelta delta` -/

noncomputable def bspline3_d1 (u : ℝ) : ℝ :=
  if u ≤ -2 then 0
  else if u ≤ -1 then (u + 2) ^ 2 / 2
  else if u ≤ 0 then -(4 * u + 3 * u ^ 2) / 2
  else if u ≤ 1 then (-4 * u + 3 * u ^ 2) / 2
  else if u ≤ 2 then -(2 - u) ^ 2 / 2
  else 0

noncomputable def bspline3_d2 (u : ℝ) : ℝ :=
  if u ≤ -2 then 0
  else if u ≤ -1 then u + 2
  else if u ≤ 0 then -2 - 3 * u
  else if u ≤ 1 then -2 + 3 * u
  else if u ≤ 2 then 2 - u
  else 0

/-- Right-continuous third derivative of `bspline3`, constant on each unit knot interval. -/
noncomputable def bspline3_d3 (u : ℝ) : ℝ :=
  if u < -2 then 0
  else if u < -1 then 1
  else if u < 0 then -3
  else if u < 1 then 3
  else if u < 2 then -1
  else 0

theorem bspline3_piecewise_eq (u : ℝ) :
    bspline3 u =
      if u ≤ -2 then 0
      else if u ≤ -1 then (u + 2) ^ 3 / 6
      else if u ≤ 0 then (4 - 6 * u ^ 2 - 3 * u ^ 3) / 6
      else if u ≤ 1 then (4 - 6 * u ^ 2 + 3 * u ^ 3) / 6
      else if u ≤ 2 then (2 - u) ^ 3 / 6
      else 0 := by
  unfold bspline3
  by_cases h1 : u ≤ -2
  · have ha : |u| = -u := abs_of_nonpos (by linarith)
    simp only [h1, ite_true, ha]
    split_ifs with c1 c2
    · linarith
    · have hu2 : u = -2 := by linarith
      rw [hu2]; norm_num
    · rfl
  · by_cases h2 : u ≤ -1
    · have ha : |u| = -u := abs_of_nonpos (by linarith)
      simp only [h1, h2, ite_false, ite_true, ha]
      split_ifs with c1 c2
      · have hu1 : u = -1 := by linarith
        rw [hu1]; norm_num
      · ring
      · linarith
    · by_cases h3 : u ≤ 0
      · have ha : |u| = -u := abs_of_nonpos h3
        simp only [h1, h2, h3, ite_false, ite_true, ha]
        split_ifs with c1 c2
        · ring
        · linarith
        · linarith
      · by_cases h4 : u ≤ 1
        · have ha : |u| = u := abs_of_pos (by linarith)
          simp only [h1, h2, h3, h4, ite_false, ite_true, ha]
        · by_cases h5 : u ≤ 2
          · have ha : |u| = u := abs_of_pos (by linarith)
            simp only [h1, h2, h3, h4, h5, ite_false, ite_true, ha]
          · have ha : |u| = u := abs_of_pos (by linarith)
            simp only [h1, h2, h3, h4, h5, ite_false, ha]

theorem bspline3_d1_eq_zero_of_ge {u : ℝ} (hu : 2 ≤ |u|) : bspline3_d1 u = 0 := by
  unfold bspline3_d1
  rcases le_abs.mp hu with h | h <;> split_ifs <;> nlinarith

theorem bspline3_d2_eq_zero_of_ge {u : ℝ} (hu : 2 ≤ |u|) : bspline3_d2 u = 0 := by
  unfold bspline3_d2
  rcases le_abs.mp hu with h | h <;> split_ifs <;> nlinarith

theorem bspline3_d3_eq_zero_of_out {u : ℝ} (hu : u < -2 ∨ 2 ≤ u) : bspline3_d3 u = 0 := by
  unfold bspline3_d3
  rcases hu with h | h
  · simp [h]
  · split_ifs <;> linarith

theorem bspline3_d1_continuous : Continuous bspline3_d1 := by
  unfold bspline3_d1
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu => by subst hu; norm_num)
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu => by subst hu; norm_num)
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu => by subst hu; norm_num)
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu => by subst hu; norm_num)
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const (fun u hu => by subst hu; norm_num)

theorem bspline3_d2_continuous : Continuous bspline3_d2 := by
  unfold bspline3_d2
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu => by subst hu; norm_num)
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu => by subst hu; norm_num)
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu => by subst hu; norm_num)
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu => by subst hu; norm_num)
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const (fun u hu => by subst hu; norm_num)

private lemma hasDerivAt_glue_loc {f p q : ℝ → ℝ} {a d : ℝ}
    (hp : ∀ x ∈ Set.Icc (a - 1) a, f x = p x)
    (hq : ∀ x ∈ Set.Icc a (a + 1), f x = q x)
    (hdp : HasDerivAt p d a) (hdq : HasDerivAt q d a) :
    HasDerivAt f d a := by
  have hl : HasDerivWithinAt f d (Set.Icc (a - 1) a) a :=
    hdp.hasDerivWithinAt.congr hp (hp a ⟨by linarith, le_rfl⟩)
  have hr : HasDerivWithinAt f d (Set.Icc a (a + 1)) a :=
    hdq.hasDerivWithinAt.congr hq (hq a ⟨le_rfl, by linarith⟩)
  have hu : HasDerivWithinAt f d (Set.Icc (a - 1) (a + 1)) a := by
    have := hl.union hr
    rwa [Set.Icc_union_Icc_eq_Icc (by linarith) (by linarith)] at this
  exact hu.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))

private lemma bspline3_eq_seg0 {x : ℝ} (hx : x ≤ -2) : bspline3 x = 0 := by
  rw [bspline3_piecewise_eq]; simp [hx]
private lemma bspline3_eq_seg1 {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ -1) : bspline3 x = (x + 2) ^ 3 / 6 := by
  rw [bspline3_piecewise_eq]
  by_cases he : x = -2
  · rw [he]; norm_num
  · simp [show ¬x ≤ -2 by linarith [lt_of_le_of_ne h1 (Ne.symm he)], h2]
private lemma bspline3_eq_seg2 {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 0) : bspline3 x = (4 - 6 * x ^ 2 - 3 * x ^ 3) / 6 := by
  rw [bspline3_piecewise_eq]
  by_cases he : x = -1
  · rw [he]; norm_num
  · have hlt : -1 < x := lt_of_le_of_ne h1 (Ne.symm he)
    simp [show ¬x ≤ -2 by linarith, show ¬x ≤ -1 by linarith, h2]
private lemma bspline3_eq_seg3 {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) : bspline3 x = (4 - 6 * x ^ 2 + 3 * x ^ 3) / 6 := by
  rw [bspline3_piecewise_eq]
  by_cases he : x = 0
  · rw [he]; norm_num
  · have hlt : 0 < x := lt_of_le_of_ne h1 (Ne.symm he)
    simp [show ¬x ≤ -2 by linarith, show ¬x ≤ -1 by linarith, show ¬x ≤ 0 by linarith, h2]
private lemma bspline3_eq_seg4 {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : bspline3 x = (2 - x) ^ 3 / 6 := by
  rw [bspline3_piecewise_eq]
  by_cases he : x = 1
  · rw [he]; norm_num
  · have hlt : 1 < x := lt_of_le_of_ne h1 (Ne.symm he)
    simp [show ¬x ≤ -2 by linarith, show ¬x ≤ -1 by linarith, show ¬x ≤ 0 by linarith, show ¬x ≤ 1 by linarith, h2]
private lemma bspline3_eq_seg5 {x : ℝ} (hx : 2 ≤ x) : bspline3 x = 0 := by
  rw [bspline3_piecewise_eq]
  by_cases he : x = 2
  · rw [he]; norm_num
  · have hlt : 2 < x := lt_of_le_of_ne hx (Ne.symm he)
    simp [show ¬x ≤ -2 by linarith, show ¬x ≤ -1 by linarith, show ¬x ≤ 0 by linarith, show ¬x ≤ 1 by linarith, show ¬x ≤ 2 by linarith]

private lemma bspline3_d1_eq_seg0 {x : ℝ} (hx : x ≤ -2) : bspline3_d1 x = 0 := by
  unfold bspline3_d1; simp [hx]
private lemma bspline3_d1_eq_seg1 {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ -1) : bspline3_d1 x = (x + 2) ^ 2 / 2 := by
  unfold bspline3_d1; split_ifs <;> nlinarith
private lemma bspline3_d1_eq_seg2 {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 0) : bspline3_d1 x = -(4 * x + 3 * x ^ 2) / 2 := by
  unfold bspline3_d1; split_ifs <;> nlinarith
private lemma bspline3_d1_eq_seg3 {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) : bspline3_d1 x = (-4 * x + 3 * x ^ 2) / 2 := by
  unfold bspline3_d1; split_ifs <;> nlinarith
private lemma bspline3_d1_eq_seg4 {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : bspline3_d1 x = -(2 - x) ^ 2 / 2 := by
  unfold bspline3_d1; split_ifs <;> nlinarith
private lemma bspline3_d1_eq_seg5 {x : ℝ} (hx : 2 ≤ x) : bspline3_d1 x = 0 := by
  unfold bspline3_d1; split_ifs <;> nlinarith

private lemma bspline3_d2_eq_seg0 {x : ℝ} (hx : x ≤ -2) : bspline3_d2 x = 0 := by
  unfold bspline3_d2; simp [hx]
private lemma bspline3_d2_eq_seg1 {x : ℝ} (h1 : -2 ≤ x) (h2 : x ≤ -1) : bspline3_d2 x = x + 2 := by
  unfold bspline3_d2; split_ifs <;> linarith
private lemma bspline3_d2_eq_seg2 {x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 0) : bspline3_d2 x = -2 - 3 * x := by
  unfold bspline3_d2; split_ifs <;> linarith
private lemma bspline3_d2_eq_seg3 {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1) : bspline3_d2 x = -2 + 3 * x := by
  unfold bspline3_d2; split_ifs <;> linarith
private lemma bspline3_d2_eq_seg4 {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : bspline3_d2 x = 2 - x := by
  unfold bspline3_d2; split_ifs <;> linarith
private lemma bspline3_d2_eq_seg5 {x : ℝ} (hx : 2 ≤ x) : bspline3_d2 x = 0 := by
  unfold bspline3_d2; split_ifs <;> linarith

theorem bspline3_hasDerivAt (u : ℝ) : HasDerivAt bspline3 (bspline3_d1 u) u := by
  have hd0 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := fun t => hasDerivAt_const t 0
  have hd1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (x + 2) ^ 3 / 6) ((t + 2) ^ 2 / 2) t := fun t =>
    ((((hasDerivAt_id t).add_const 2).pow 3).div_const 6).congr_deriv (by simp only [id_eq]; ring)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (4 - 6 * x ^ 2 - 3 * x ^ 3) / 6) (-(4 * t + 3 * t ^ 2) / 2) t := fun t =>
    ((((hasDerivAt_const t (4 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 6)).sub
      ((hasDerivAt_pow 3 t).const_mul 3)).div_const 6).congr_deriv (by ring)
  have hd3 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (4 - 6 * x ^ 2 + 3 * x ^ 3) / 6) ((-4 * t + 3 * t ^ 2) / 2) t := fun t =>
    ((((hasDerivAt_const t (4 : ℝ)).sub ((hasDerivAt_pow 2 t).const_mul 6)).add
      ((hasDerivAt_pow 3 t).const_mul 3)).div_const 6).congr_deriv (by ring)
  have hd4 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (2 - x) ^ 3 / 6) (-(2 - t) ^ 2 / 2) t := fun t =>
    ((((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).pow 3).div_const 6).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
  by_cases c1 : u < -2
  · rw [bspline3_d1_eq_seg0 c1.le]
    exact (hd0 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds c1) fun x hx => bspline3_eq_seg0 hx.le)
  · by_cases e1 : u = -2
    · subst e1; rw [bspline3_d1_eq_seg0 le_rfl]
      exact hasDerivAt_glue_loc (fun x hx => bspline3_eq_seg0 hx.2)
        (fun x hx => bspline3_eq_seg1 hx.1 (by linarith [hx.2]))
        (hd0 (-2)) (by simpa using hd1 (-2))
    · have g1 : -2 < u := lt_of_le_of_ne (le_of_not_gt c1) (Ne.symm e1)
      by_cases c2 : u < -1
      · rw [bspline3_d1_eq_seg1 g1.le c2.le]
        exact (hd1 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨g1, c2⟩)
          fun x hx => bspline3_eq_seg1 hx.1.le hx.2.le)
      · by_cases e2 : u = -1
        · subst e2; rw [bspline3_d1_eq_seg1 (by norm_num) le_rfl]
          exact hasDerivAt_glue_loc (fun x hx => bspline3_eq_seg1 (by linarith [hx.1]) hx.2)
            (fun x hx => bspline3_eq_seg2 hx.1 (by linarith [hx.2]))
            (hd1 (-1)) (by convert hd2 (-1) using 1; norm_num)
        · have g2 : -1 < u := lt_of_le_of_ne (le_of_not_gt c2) (Ne.symm e2)
          by_cases c3 : u < 0
          · rw [bspline3_d1_eq_seg2 g2.le c3.le]
            exact (hd2 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨g2, c3⟩)
              fun x hx => bspline3_eq_seg2 hx.1.le hx.2.le)
          · by_cases e3 : u = 0
            · subst e3; rw [bspline3_d1_eq_seg2 (by norm_num) le_rfl]
              exact hasDerivAt_glue_loc (fun x hx => bspline3_eq_seg2 (by linarith [hx.1]) hx.2)
                (fun x hx => bspline3_eq_seg3 hx.1 (by linarith [hx.2]))
                (hd2 0) (by convert hd3 0 using 1; norm_num)
            · have g3 : 0 < u := lt_of_le_of_ne (le_of_not_gt c3) (Ne.symm e3)
              by_cases c4 : u < 1
              · rw [bspline3_d1_eq_seg3 g3.le c4.le]
                exact (hd3 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨g3, c4⟩)
                  fun x hx => bspline3_eq_seg3 hx.1.le hx.2.le)
              · by_cases e4 : u = 1
                · subst e4; rw [bspline3_d1_eq_seg3 (by norm_num) le_rfl]
                  exact hasDerivAt_glue_loc (fun x hx => bspline3_eq_seg3 (by linarith [hx.1]) hx.2)
                    (fun x hx => bspline3_eq_seg4 hx.1 (by linarith [hx.2]))
                    (hd3 1) (by convert hd4 1 using 1; norm_num)
                · have g4 : 1 < u := lt_of_le_of_ne (le_of_not_gt c4) (Ne.symm e4)
                  by_cases c5 : u < 2
                  · rw [bspline3_d1_eq_seg4 g4.le c5.le]
                    exact (hd4 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨g4, c5⟩)
                      fun x hx => bspline3_eq_seg4 hx.1.le hx.2.le)
                  · by_cases e5 : u = 2
                    · subst e5; rw [bspline3_d1_eq_seg4 (by norm_num) le_rfl]
                      exact hasDerivAt_glue_loc (fun x hx => bspline3_eq_seg4 (by linarith [hx.1]) hx.2)
                        (fun x hx => bspline3_eq_seg5 hx.1)
                        (hd4 2) (by convert hd0 2 using 1; norm_num)
                    · have g5 : 2 < u := lt_of_le_of_ne (le_of_not_gt c5) (Ne.symm e5)
                      rw [bspline3_d1_eq_seg5 g5.le]
                      exact (hd0 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds g5)
                        fun x hx => bspline3_eq_seg5 hx.le)

theorem bspline3_d1_hasDerivAt (u : ℝ) : HasDerivAt bspline3_d1 (bspline3_d2 u) u := by
  have hd0 : ∀ t : ℝ, HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := fun t => hasDerivAt_const t 0
  have hd1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (x + 2) ^ 2 / 2) (t + 2) t := fun t =>
    ((((hasDerivAt_id t).add_const 2).pow 2).div_const 2).congr_deriv (by norm_num)
  have hd2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => -(4 * x + 3 * x ^ 2) / 2) (-2 - 3 * t) t := fun t =>
    (((((hasDerivAt_id t).const_mul 4).add ((hasDerivAt_pow 2 t).const_mul 3)).neg).div_const 2).congr_deriv (by ring)
  have hd3 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (-4 * x + 3 * x ^ 2) / 2) (-2 + 3 * t) t := fun t =>
    ((((hasDerivAt_id t).const_mul (-4)).add ((hasDerivAt_pow 2 t).const_mul 3)).div_const 2).congr_deriv (by ring)
  have hd4 : ∀ t : ℝ, HasDerivAt (fun x : ℝ => -(2 - x) ^ 2 / 2) (2 - t) t := fun t =>
    (((((hasDerivAt_const t (2 : ℝ)).sub (hasDerivAt_id t)).pow 2).neg).div_const 2).congr_deriv
      (by simp only [Pi.sub_apply, id_eq]; ring)
  by_cases c1 : u < -2
  · rw [bspline3_d2_eq_seg0 c1.le]
    exact (hd0 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Iio.mem_nhds c1) fun x hx => bspline3_d1_eq_seg0 hx.le)
  · by_cases e1 : u = -2
    · subst e1; rw [bspline3_d2_eq_seg0 le_rfl]
      exact hasDerivAt_glue_loc (fun x hx => bspline3_d1_eq_seg0 hx.2)
        (fun x hx => bspline3_d1_eq_seg1 hx.1 (by linarith [hx.2]))
        (hd0 (-2)) (by simpa using hd1 (-2))
    · have g1 : -2 < u := lt_of_le_of_ne (le_of_not_gt c1) (Ne.symm e1)
      by_cases c2 : u < -1
      · rw [bspline3_d2_eq_seg1 g1.le c2.le]
        exact (hd1 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨g1, c2⟩)
          fun x hx => bspline3_d1_eq_seg1 hx.1.le hx.2.le)
      · by_cases e2 : u = -1
        · subst e2; rw [bspline3_d2_eq_seg1 (by norm_num) le_rfl]
          exact hasDerivAt_glue_loc (fun x hx => bspline3_d1_eq_seg1 (by linarith [hx.1]) hx.2)
            (fun x hx => bspline3_d1_eq_seg2 hx.1 (by linarith [hx.2]))
            (hd1 (-1)) (by convert hd2 (-1) using 1; norm_num)
        · have g2 : -1 < u := lt_of_le_of_ne (le_of_not_gt c2) (Ne.symm e2)
          by_cases c3 : u < 0
          · rw [bspline3_d2_eq_seg2 g2.le c3.le]
            exact (hd2 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨g2, c3⟩)
              fun x hx => bspline3_d1_eq_seg2 hx.1.le hx.2.le)
          · by_cases e3 : u = 0
            · subst e3; rw [bspline3_d2_eq_seg2 (by norm_num) le_rfl]
              exact hasDerivAt_glue_loc (fun x hx => bspline3_d1_eq_seg2 (by linarith [hx.1]) hx.2)
                (fun x hx => bspline3_d1_eq_seg3 hx.1 (by linarith [hx.2]))
                (hd2 0) (by convert hd3 0 using 1; norm_num)
            · have g3 : 0 < u := lt_of_le_of_ne (le_of_not_gt c3) (Ne.symm e3)
              by_cases c4 : u < 1
              · rw [bspline3_d2_eq_seg3 g3.le c4.le]
                exact (hd3 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨g3, c4⟩)
                  fun x hx => bspline3_d1_eq_seg3 hx.1.le hx.2.le)
              · by_cases e4 : u = 1
                · subst e4; rw [bspline3_d2_eq_seg3 (by norm_num) le_rfl]
                  exact hasDerivAt_glue_loc (fun x hx => bspline3_d1_eq_seg3 (by linarith [hx.1]) hx.2)
                    (fun x hx => bspline3_d1_eq_seg4 hx.1 (by linarith [hx.2]))
                    (hd3 1) (by convert hd4 1 using 1; norm_num)
                · have g4 : 1 < u := lt_of_le_of_ne (le_of_not_gt c4) (Ne.symm e4)
                  by_cases c5 : u < 2
                  · rw [bspline3_d2_eq_seg4 g4.le c5.le]
                    exact (hd4 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨g4, c5⟩)
                      fun x hx => bspline3_d1_eq_seg4 hx.1.le hx.2.le)
                  · by_cases e5 : u = 2
                    · subst e5; rw [bspline3_d2_eq_seg4 (by norm_num) le_rfl]
                      exact hasDerivAt_glue_loc (fun x hx => bspline3_d1_eq_seg4 (by linarith [hx.1]) hx.2)
                        (fun x hx => bspline3_d1_eq_seg5 hx.1)
                        (hd4 2) (by convert hd0 2 using 1; norm_num)
                    · have g5 : 2 < u := lt_of_le_of_ne (le_of_not_gt c5) (Ne.symm e5)
                      rw [bspline3_d2_eq_seg5 g5.le]
                      exact (hd0 u).congr_of_eventuallyEq (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds g5)
                        fun x hx => bspline3_d1_eq_seg5 hx.le)

theorem bspline3_d2_hasDerivAt_of_non_int {u : ℝ} (h1 : u ≠ -2) (h2 : u ≠ -1)
    (h3 : u ≠ 0) (h4 : u ≠ 1) (h5 : u ≠ 2) :
    HasDerivAt bspline3_d2 (bspline3_d3 u) u := by
  by_cases c1 : u < -2
  · rw [show bspline3_d3 u = 0 by unfold bspline3_d3; simp [c1]]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds c1) fun x hx => bspline3_d2_eq_seg0 hx.le)
  · by_cases c2 : u < -1
    · rw [show bspline3_d3 u = 1 by unfold bspline3_d3; split_ifs <;> linarith]
      exact (((hasDerivAt_id u).add_const 2).congr_deriv (by simp)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne (le_of_not_gt c1) (Ne.symm h1), c2⟩)
          fun x hx => bspline3_d2_eq_seg1 hx.1.le hx.2.le)
    · by_cases c3 : u < 0
      · rw [show bspline3_d3 u = -3 by unfold bspline3_d3; split_ifs <;> linarith]
        exact (((hasDerivAt_const u (-2 : ℝ)).sub ((hasDerivAt_id u).const_mul 3)).congr_deriv (by simp)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne (le_of_not_gt c2) (Ne.symm h2), c3⟩)
            fun x hx => bspline3_d2_eq_seg2 hx.1.le hx.2.le)
      · by_cases c4 : u < 1
        · rw [show bspline3_d3 u = 3 by unfold bspline3_d3; split_ifs <;> linarith]
          exact (((hasDerivAt_const u (-2 : ℝ)).add ((hasDerivAt_id u).const_mul 3)).congr_deriv (by simp)).congr_of_eventuallyEq
            (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne (le_of_not_gt c3) (Ne.symm h3), c4⟩)
              fun x hx => bspline3_d2_eq_seg3 hx.1.le hx.2.le)
        · by_cases c5 : u < 2
          · rw [show bspline3_d3 u = -1 by unfold bspline3_d3; split_ifs <;> linarith]
            exact (((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by simp)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨lt_of_le_of_ne (le_of_not_gt c4) (Ne.symm h4), c5⟩)
                fun x hx => bspline3_d2_eq_seg4 hx.1.le hx.2.le)
          · rw [show bspline3_d3 u = 0 by unfold bspline3_d3; split_ifs <;> linarith]
            exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq
              (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (lt_of_le_of_ne (le_of_not_gt c5) (Ne.symm h5)))
                fun x hx => bspline3_d2_eq_seg5 hx.le)

/-- Scaled derivatives `ψ_δ^(k)(y) = bspline3^(k)(y / (2δ)) / (2δ)^(k+1)`. -/
noncomputable def psiD1 (y : ℝ) : ℝ := bspline3_d1 (y / (2 * delta)) / (2 * delta) ^ 2
noncomputable def psiD2 (y : ℝ) : ℝ := bspline3_d2 (y / (2 * delta)) / (2 * delta) ^ 3
noncomputable def psiD3 (y : ℝ) : ℝ := bspline3_d3 (y / (2 * delta)) / (2 * delta) ^ 4

/-- Exact `k`-th derivatives of `phiSmoothC` (and regular `w''` on open knot intervals). -/
noncomputable def phiD1 (v : ℝ) : ℝ := if 0 < v then psiD1 (Real.log (v / eB)) / v else 0
noncomputable def phiD2 (v : ℝ) : ℝ :=
  if 0 < v then (psiD2 (Real.log (v / eB)) - psiD1 (Real.log (v / eB))) / v ^ 2 else 0
noncomputable def phiD3Reg (v : ℝ) : ℝ :=
  if 0 < v then
    (psiD3 (Real.log (v / eB)) - 3 * psiD2 (Real.log (v / eB)) + 2 * psiD1 (Real.log (v / eB))) / v ^ 3
  else 0
noncomputable def wD2Reg (v : ℝ) : ℝ :=
  if 0 < v then
    (-6 * psiD3 (Real.log (v / eB)) + 11 * psiD2 (Real.log (v / eB)) - 6 * psiD1 (Real.log (v / eB))) / v ^ 4
  else 0

/-- The five B-spline knots `v_j = eB * exp(-4δ + 2jδ)` (`j = 0, 1, 2, 3, 4`). -/
noncomputable def bsplineKnot (j : Fin 5) : ℝ :=
  eB * Real.exp (-(4 * delta) + 2 * (j.val : ℝ) * delta)

/-- The five exact jump weights `Δw'(v_j) = (-1)^j * C(4, j) / ((2δ)^4 * v_j^3)`. -/
noncomputable def bsplineJump (j : Fin 5) : ℝ :=
  ((-1 : ℝ) ^ j.val * (Nat.choose 4 j.val : ℝ)) / ((2 * delta) ^ 4 * bsplineKnot j ^ 3)

/-- Analytic lower endpoint `a_* = eB * exp(-4δ) = 3 / √5`. -/
noncomputable def aStar : ℝ := eB * Real.exp (-(4 * delta))

/-- Explicit analytic total-variation constant (from the audit specification). -/
noncomputable def analyticCw : ℝ :=
  (delta⁻¹ ^ 4 + 6 * delta⁻¹ ^ 3 + 11 * delta⁻¹ ^ 2 + 6 * delta⁻¹) / (48 * aStar ^ 3)

/-- Smooth cubic B-spline arithmetic curvature producer `B_w(X) = ∫_{eA}^{eC} φ''(v) K_{⌊X⌋}'(vX) dv`. -/
noncomputable def BwC (X : ℝ) : ℝ :=
  ∫ v in eA..eC, phiD2 v * KHDeriv ⌊X⌋₊ (v * X)

/-- Smooth normalized producer window `W_sm(y) = y * φ'(y)`. -/
noncomputable def Wsm (y : ℝ) : ℝ := y * phiD1 y

theorem aStar_pos : 0 < aStar := by unfold aStar eB; positivity

theorem analyticCw_pos : 0 < analyticCw := by
  unfold analyticCw; have := delta_pos; have := aStar_pos; positivity

theorem bsplineKnot_strictMono : StrictMono bsplineKnot := by
  intro i j hij
  unfold bsplineKnot
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) (by unfold eB; norm_num)
  have hd := delta_pos
  have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
  nlinarith

theorem bsplineKnot_zero : bsplineKnot 0 = aStar := by unfold bsplineKnot aStar; simp
theorem bsplineKnot_four : bsplineKnot 4 = eB * Real.exp (4 * delta) := by
  unfold bsplineKnot; congr 2; change -(4 * delta) + 2 * ((4 : ℕ) : ℝ) * delta = 4 * delta; push_cast; ring

theorem bsplineKnot_in_A11 (j : Fin 5) : eA < bsplineKnot j ∧ bsplineKnot j < eC := by
  have ⟨h1, _, h3⟩ := support_strictly_inside_A11
  constructor
  · calc eA < bsplineKnot 0 := by rw [bsplineKnot_zero]; exact h1
      _ ≤ bsplineKnot j := bsplineKnot_strictMono.monotone (Fin.zero_le j)
  · calc bsplineKnot j ≤ bsplineKnot 4 := bsplineKnot_strictMono.monotone (by omega)
      _ < eC := by rw [bsplineKnot_four]; exact h3

theorem log_knot_div_two_delta (j : Fin 5) :
    Real.log (bsplineKnot j / eB) / (2 * delta) = (j.val : ℝ) - 2 := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  have hd : delta ≠ 0 := delta_pos.ne'
  unfold bsplineKnot
  rw [mul_div_cancel_left₀ _ hB0.ne', Real.log_exp]
  field_simp [hd]; ring

theorem phiD1_eq_zero_of_outside {v : ℝ}
    (hv : v ≤ aStar ∨ eB * Real.exp (4 * delta) ≤ v) : phiD1 v = 0 := by
  by_cases hpos : 0 < v
  · unfold phiD1 psiD1; rw [ite_eq_left hpos]
    have hB0 : 0 < eB := by unfold eB; norm_num
    have hd0 : 0 < 2 * delta := by linarith [delta_pos]
    have hge : 2 ≤ |Real.log (v / eB) / (2 * delta)| := by
      rcases hv with hlo | hhi
      · have : v / eB ≤ Real.exp (-(4 * delta)) := by rwa [div_le_iff₀ hB0, mul_comm]
        have hl : Real.log (v / eB) ≤ -(4 * delta) := by
          simpa [Real.log_exp] using Real.log_le_log (div_pos hpos hB0) this
        have hq : Real.log (v / eB) / (2 * delta) ≤ -2 := by rw [div_le_iff₀ hd0]; linarith
        exact le_abs.mpr (Or.inr (by linarith))
      · have : Real.exp (4 * delta) ≤ v / eB := by rwa [le_div_iff₀ hB0, mul_comm]
        have hl : 4 * delta ≤ Real.log (v / eB) := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
        have hq : 2 ≤ Real.log (v / eB) / (2 * delta) := by rw [le_div_iff₀ hd0]; linarith
        exact le_abs.mpr (Or.inl hq)
    rw [bspline3_d1_eq_zero_of_ge hge, zero_div, zero_div]
  · unfold phiD1; exact ite_eq_right hpos

theorem phiD2_eq_zero_of_outside {v : ℝ}
    (hv : v ≤ aStar ∨ eB * Real.exp (4 * delta) ≤ v) : phiD2 v = 0 := by
  by_cases hpos : 0 < v
  · unfold phiD2 psiD1 psiD2; rw [ite_eq_left hpos]
    have hB0 : 0 < eB := by unfold eB; norm_num
    have hd0 : 0 < 2 * delta := by linarith [delta_pos]
    have hge : 2 ≤ |Real.log (v / eB) / (2 * delta)| := by
      rcases hv with hlo | hhi
      · have : v / eB ≤ Real.exp (-(4 * delta)) := by rwa [div_le_iff₀ hB0, mul_comm]
        have hl : Real.log (v / eB) ≤ -(4 * delta) := by
          simpa [Real.log_exp] using Real.log_le_log (div_pos hpos hB0) this
        have hq : Real.log (v / eB) / (2 * delta) ≤ -2 := by rw [div_le_iff₀ hd0]; linarith
        exact le_abs.mpr (Or.inr (by linarith))
      · have : Real.exp (4 * delta) ≤ v / eB := by rwa [le_div_iff₀ hB0, mul_comm]
        have hl : 4 * delta ≤ Real.log (v / eB) := by
          simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
        have hq : 2 ≤ Real.log (v / eB) / (2 * delta) := by rw [le_div_iff₀ hd0]; linarith
        exact le_abs.mpr (Or.inl hq)
    rw [bspline3_d1_eq_zero_of_ge hge, bspline3_d2_eq_zero_of_ge hge]; simp
  · unfold phiD2; exact ite_eq_right hpos

theorem phiD1_eq_zero_outside_A11 {v : ℝ} (hv : v ≤ eA ∨ eC ≤ v) : phiD1 v = 0 := by
  have ⟨h1, _, h3⟩ := support_strictly_inside_A11
  refine phiD1_eq_zero_of_outside ?_
  rcases hv with h | h
  · exact Or.inl (h.trans h1.le)
  · exact Or.inr (h3.le.trans h)

theorem phiD2_eq_zero_outside_A11 {v : ℝ} (hv : v ≤ eA ∨ eC ≤ v) : phiD2 v = 0 := by
  have ⟨h1, _, h3⟩ := support_strictly_inside_A11
  refine phiD2_eq_zero_of_outside ?_
  rcases hv with h | h
  · exact Or.inl (h.trans h1.le)
  · exact Or.inr (h3.le.trans h)

theorem Wsm_eq_zero_outside_A11 {v : ℝ} (hv : v ≤ eA ∨ eC ≤ v) : Wsm v = 0 := by
  unfold Wsm; rw [phiD1_eq_zero_outside_A11 hv, mul_zero]

theorem Wsm_eq_zero_outside_1_2 {v : ℝ} (hv : v ≤ 1 ∨ 2 ≤ v) : Wsm v = 0 := by
  refine Wsm_eq_zero_outside_A11 ?_
  unfold eA eC
  rcases hv with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

theorem phiD1_continuous : Continuous phiD1 := by
  rw [continuous_iff_continuousAt]; intro v
  by_cases hp : 0 < v
  · have hev : phiD1 =ᶠ[nhds v] fun x => psiD1 (Real.log (x / eB)) / x := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with x hx; unfold phiD1; exact ite_eq_left hx
    refine ContinuousAt.congr ?_ hev.symm
    have hlog : ContinuousAt (fun x : ℝ => Real.log (x / eB)) v :=
      ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => x / eB)
        (Real.continuousAt_log (div_ne_zero hp.ne' (by unfold eB; norm_num))) (continuousAt_id.div_const eB)
    exact (((bspline3_d1_continuous.comp (continuous_id.div_const _)).div_const _).continuousAt.comp hlog).div
      continuousAt_id hp.ne'
  · have hlt : v < aStar := by linarith [aStar_pos]
    exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt)
      fun x hx => (phiD1_eq_zero_of_outside (Or.inl hx.le)).symm)

theorem phiD2_continuous : Continuous phiD2 := by
  rw [continuous_iff_continuousAt]; intro v
  by_cases hp : 0 < v
  · have hev : phiD2 =ᶠ[nhds v] fun x => (psiD2 (Real.log (x / eB)) - psiD1 (Real.log (x / eB))) / x ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with x hx; unfold phiD2; exact ite_eq_left hx
    refine ContinuousAt.congr ?_ hev.symm
    have hlog : ContinuousAt (fun x : ℝ => Real.log (x / eB)) v :=
      ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => x / eB)
        (Real.continuousAt_log (div_ne_zero hp.ne' (by unfold eB; norm_num))) (continuousAt_id.div_const eB)
    have h1 : ContinuousAt (fun x : ℝ => psiD1 (Real.log (x / eB))) v :=
      ((bspline3_d1_continuous.comp (continuous_id.div_const _)).div_const _).continuousAt.comp hlog
    have h2 : ContinuousAt (fun x : ℝ => psiD2 (Real.log (x / eB))) v :=
      ((bspline3_d2_continuous.comp (continuous_id.div_const _)).div_const _).continuousAt.comp hlog
    exact (h2.sub h1).div (continuousAt_id.pow 2) (pow_ne_zero 2 hp.ne')
  · have hlt : v < aStar := by linarith [aStar_pos]
    exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt)
      fun x hx => (phiD2_eq_zero_of_outside (Or.inl hx.le)).symm)

theorem Wsm_continuous : Continuous Wsm := continuous_id.mul phiD1_continuous

private lemma hasDerivAt_log_div_eB {v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun x : ℝ => Real.log (x / eB)) v⁻¹ v := by
  have hB0 : (0 : ℝ) < eB := by unfold eB; norm_num
  have hdiv : HasDerivAt (fun x : ℝ => x / eB) (1 / eB) v := (hasDerivAt_id v).div_const eB
  have hl := (Real.hasDerivAt_log (div_ne_zero hv.ne' hB0.ne')).comp v hdiv
  exact hl.congr_deriv (by field_simp [hv.ne', hB0.ne'])

theorem phiSmoothC_hasDerivAt (v : ℝ) : HasDerivAt phiSmoothC (phiD1 v) v := by
  by_cases hp : 0 < v
  · have hev : phiSmoothC =ᶠ[nhds v] fun x => psiDelta delta (Real.log (x / eB)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with x hx; unfold phiSmoothC; exact ite_eq_left hx
    have hpsi : ∀ y : ℝ, HasDerivAt (psiDelta delta) (psiD1 y) y := fun y => by
      unfold psiDelta psiD1
      have hd := (bspline3_hasDerivAt (y / (2 * delta))).comp y ((hasDerivAt_id y).div_const (2 * delta))
      exact (hd.div_const (2 * delta)).congr_deriv (by
        have hd0 : 0 < 2 * delta := by linarith [delta_pos]
        field_simp [hd0.ne'])
    have hcomp := (hpsi (Real.log (v / eB))).comp v (hasDerivAt_log_div_eB hp)
    rw [show phiD1 v = psiD1 (Real.log (v / eB)) / v by unfold phiD1; exact ite_eq_left hp]
    exact (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq hev
  · have hlt : v < aStar := by linarith [aStar_pos]
    rw [phiD1_eq_zero_of_outside (Or.inl hlt.le)]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun x hx =>
        phiSmoothC_eq_zero_outside_support (Or.inl hx))

theorem phiD1_hasDerivAt (v : ℝ) : HasDerivAt phiD1 (phiD2 v) v := by
  by_cases hp : 0 < v
  · have hev : phiD1 =ᶠ[nhds v] fun x => psiD1 (Real.log (x / eB)) / x := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with x hx; unfold phiD1; exact ite_eq_left hx
    have hpsi1 : ∀ y : ℝ, HasDerivAt psiD1 (psiD2 y) y := fun y => by
      unfold psiD1 psiD2
      have hd := (bspline3_d1_hasDerivAt (y / (2 * delta))).comp y ((hasDerivAt_id y).div_const (2 * delta))
      exact (hd.div_const ((2 * delta) ^ 2)).congr_deriv (by
        have hd0 : 0 < 2 * delta := by linarith [delta_pos]
        field_simp [hd0.ne'])
    have hnum := (hpsi1 (Real.log (v / eB))).comp v (hasDerivAt_log_div_eB hp)
    have hq := hnum.div (hasDerivAt_id v) hp.ne'
    rw [show phiD2 v = (psiD2 (Real.log (v / eB)) - psiD1 (Real.log (v / eB))) / v ^ 2 by
      unfold phiD2; exact ite_eq_left hp]
    exact (hq.congr_deriv (by simp only [Function.comp_apply, id_eq]; field_simp [hp.ne'])).congr_of_eventuallyEq hev
  · have hlt : v < aStar := by linarith [aStar_pos]
    rw [phiD2_eq_zero_of_outside (Or.inl hlt.le)]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hlt) fun x hx =>
        phiD1_eq_zero_of_outside (Or.inl hx.le))

theorem phiD2_hasDerivAt_on_knot_Ioo (j : Fin 4) {v : ℝ}
    (hv : v ∈ Set.Ioo (bsplineKnot j.castSucc) (bsplineKnot j.succ)) :
    HasDerivAt phiD2 (phiD3Reg v) v := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  have hd0 : 0 < 2 * delta := by linarith [delta_pos]
  have hp : 0 < v := lt_trans (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hv.1
  set u := Real.log (v / eB) / (2 * delta)
  have hu_lo : (j.val : ℝ) - 2 < u := by
    change ((j.castSucc).val : ℝ) - 2 < u
    rw [← log_knot_div_two_delta j.castSucc]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (div_pos (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hB0)
        (div_lt_div_of_pos_right hv.1 hB0)) hd0
  have hu_hi : u < (j.val : ℝ) - 1 := by
    have hsucc : ((j.succ).val : ℝ) - 2 = (j.val : ℝ) - 1 := by simp [Fin.val_succ]; ring
    rw [← hsucc, ← log_knot_div_two_delta j.succ]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (div_pos hp hB0) (div_lt_div_of_pos_right hv.2 hB0)) hd0
  have hne : u ≠ -2 ∧ u ≠ -1 ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 2 := by
    fin_cases j <;> (simp at hu_lo hu_hi; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hev : phiD2 =ᶠ[nhds v] fun x => (psiD2 (Real.log (x / eB)) - psiD1 (Real.log (x / eB))) / x ^ 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hp] with x hx; unfold phiD2; exact ite_eq_left hx
  have hsc : HasDerivAt (fun t : ℝ => t / (2 * delta)) (1 / (2 * delta)) (Real.log (v / eB)) :=
    (hasDerivAt_id _).div_const (2 * delta)
  have hpsi1 : HasDerivAt psiD1 (psiD2 (Real.log (v / eB))) (Real.log (v / eB)) := by
    unfold psiD1 psiD2
    exact (((bspline3_d1_hasDerivAt u).comp (Real.log (v / eB)) hsc).div_const ((2 * delta) ^ 2)).congr_deriv
      (by ring)
  have hpsi2 : HasDerivAt psiD2 (psiD3 (Real.log (v / eB))) (Real.log (v / eB)) := by
    unfold psiD2 psiD3
    exact (((bspline3_d2_hasDerivAt_of_non_int hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2).comp
      (Real.log (v / eB)) hsc).div_const ((2 * delta) ^ 3)).congr_deriv (by ring)
  have hnum := (hpsi2.sub hpsi1).comp v (hasDerivAt_log_div_eB hp)
  have hq := hnum.div (hasDerivAt_pow 2 v) (pow_ne_zero 2 hp.ne')
  rw [show phiD3Reg v = (psiD3 (Real.log (v / eB)) - 3 * psiD2 (Real.log (v / eB)) +
      2 * psiD1 (Real.log (v / eB))) / v ^ 3 by unfold phiD3Reg; exact ite_eq_left hp]
  exact (hq.congr_deriv (by simp only [Function.comp_apply, Pi.sub_apply]; field_simp [hp.ne']; ring)).congr_of_eventuallyEq hev

/-- Constant value of `bspline3_d3` on each of the four open knot intervals `(j - 2, j - 1)`. -/
def d3Const (j : Fin 4) : ℝ :=
  match j with
  | 0 => 1
  | 1 => -3
  | 2 => 3
  | 3 => -1

theorem bspline3_d3_on_Ioo (j : Fin 4) {u : ℝ} (hlo : (j.val : ℝ) - 2 < u) (hhi : u < (j.val : ℝ) - 1) :
    bspline3_d3 u = d3Const j := by
  unfold bspline3_d3 d3Const
  fin_cases j <;> (simp at hlo hhi ⊢; split_ifs <;> linarith)

theorem phiD3Reg_hasDerivAt_on_knot_Ioo (j : Fin 4) {v : ℝ}
    (hv : v ∈ Set.Ioo (bsplineKnot j.castSucc) (bsplineKnot j.succ)) :
    HasDerivAt phiD3Reg (wD2Reg v) v := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  have hd0 : 0 < 2 * delta := by linarith [delta_pos]
  have hp : 0 < v := lt_trans (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hv.1
  have hpsi3_const : ∀ x ∈ Set.Ioo (bsplineKnot j.castSucc) (bsplineKnot j.succ),
      psiD3 (Real.log (x / eB)) = d3Const j / (2 * delta) ^ 4 := by
    intro x hx
    have hxp : 0 < x := lt_trans (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hx.1
    unfold psiD3; congr 1
    refine bspline3_d3_on_Ioo j ?_ ?_
    · change ((j.castSucc).val : ℝ) - 2 < Real.log (x / eB) / (2 * delta)
      rw [← log_knot_div_two_delta j.castSucc]
      exact div_lt_div_of_pos_right
        (Real.log_lt_log (div_pos (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hB0)
          (div_lt_div_of_pos_right hx.1 hB0)) hd0
    · have hsucc : ((j.succ).val : ℝ) - 2 = (j.val : ℝ) - 1 := by simp [Fin.val_succ]; ring
      rw [← hsucc, ← log_knot_div_two_delta j.succ]
      exact div_lt_div_of_pos_right
        (Real.log_lt_log (div_pos hxp hB0) (div_lt_div_of_pos_right hx.2 hB0)) hd0
  set c3 : ℝ := d3Const j / (2 * delta) ^ 4
  have hloc : phiD3Reg =ᶠ[nhds v] fun x =>
      (c3 - 3 * psiD2 (Real.log (x / eB)) + 2 * psiD1 (Real.log (x / eB))) / x ^ 3 := by
    filter_upwards [isOpen_Ioo.mem_nhds hv] with x hx
    have hxp : 0 < x := lt_trans (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hx.1
    unfold phiD3Reg; rw [ite_eq_left hxp, hpsi3_const x hx]
  set u := Real.log (v / eB) / (2 * delta)
  have hu_lo : (j.val : ℝ) - 2 < u := by
    change ((j.castSucc).val : ℝ) - 2 < u
    rw [← log_knot_div_two_delta j.castSucc]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (div_pos (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hB0)
        (div_lt_div_of_pos_right hv.1 hB0)) hd0
  have hu_hi : u < (j.val : ℝ) - 1 := by
    have hsucc : ((j.succ).val : ℝ) - 2 = (j.val : ℝ) - 1 := by simp [Fin.val_succ]; ring
    rw [← hsucc, ← log_knot_div_two_delta j.succ]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (div_pos hp hB0) (div_lt_div_of_pos_right hv.2 hB0)) hd0
  have hne : u ≠ -2 ∧ u ≠ -1 ∧ u ≠ 0 ∧ u ≠ 1 ∧ u ≠ 2 := by
    fin_cases j <;> (simp at hu_lo hu_hi; refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩)
  have hsc : HasDerivAt (fun t : ℝ => t / (2 * delta)) (1 / (2 * delta)) (Real.log (v / eB)) :=
    (hasDerivAt_id _).div_const (2 * delta)
  have hpsi1 : HasDerivAt psiD1 (psiD2 (Real.log (v / eB))) (Real.log (v / eB)) := by
    unfold psiD1 psiD2
    exact (((bspline3_d1_hasDerivAt u).comp (Real.log (v / eB)) hsc).div_const ((2 * delta) ^ 2)).congr_deriv
      (by ring)
  have hpsi2 : HasDerivAt psiD2 c3 (Real.log (v / eB)) := by
    have hc3_eq : psiD3 (Real.log (v / eB)) = c3 := hpsi3_const v hv
    rw [← hc3_eq]; unfold psiD2 psiD3
    exact (((bspline3_d2_hasDerivAt_of_non_int hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2).comp
      (Real.log (v / eB)) hsc).div_const ((2 * delta) ^ 3)).congr_deriv (by ring)
  have hnum := (((hasDerivAt_const _ c3).sub (hpsi2.const_mul 3)).add (hpsi1.const_mul 2)).comp v (hasDerivAt_log_div_eB hp)
  have hq := hnum.div (hasDerivAt_pow 3 v) (pow_ne_zero 3 hp.ne')
  rw [show wD2Reg v = (-6 * c3 + 11 * psiD2 (Real.log (v / eB)) - 6 * psiD1 (Real.log (v / eB))) / v ^ 4 by
    unfold wD2Reg; rw [ite_eq_left hp, hpsi3_const v hv]]
  exact (hq.congr_deriv (by simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply]; field_simp [hp.ne']; ring)).congr_of_eventuallyEq hloc

/-- Continuous extension of `phiD3Reg` to the closed knot interval `[v_j, v_{j+1}]`. -/
noncomputable def phiD3Seg (j : Fin 4) (v : ℝ) : ℝ :=
  (d3Const j / (2 * delta) ^ 4 - 3 * psiD2 (Real.log (v / eB)) + 2 * psiD1 (Real.log (v / eB))) / v ^ 3

/-- Continuous extension of `wD2Reg` to the closed knot interval `[v_j, v_{j+1}]`. -/
noncomputable def wD2Seg (j : Fin 4) (v : ℝ) : ℝ :=
  (-6 * (d3Const j / (2 * delta) ^ 4) + 11 * psiD2 (Real.log (v / eB)) - 6 * psiD1 (Real.log (v / eB))) / v ^ 4

theorem phiD3Seg_continuousOn (j : Fin 4) :
    ContinuousOn (phiD3Seg j) (Set.Icc (bsplineKnot j.castSucc) (bsplineKnot j.succ)) := by
  intro v hv
  have hp : 0 < v := lt_of_lt_of_le (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hv.1
  have hlog : ContinuousAt (fun x : ℝ => Real.log (x / eB)) v :=
    ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => x / eB)
      (Real.continuousAt_log (div_ne_zero hp.ne' (by unfold eB; norm_num))) (continuousAt_id.div_const eB)
  have h1 : ContinuousAt (fun x : ℝ => psiD1 (Real.log (x / eB))) v :=
    ((bspline3_d1_continuous.comp (continuous_id.div_const _)).div_const _).continuousAt.comp hlog
  have h2 : ContinuousAt (fun x : ℝ => psiD2 (Real.log (x / eB))) v :=
    ((bspline3_d2_continuous.comp (continuous_id.div_const _)).div_const _).continuousAt.comp hlog
  exact (((continuousAt_const.sub (continuousAt_const.mul h2)).add (continuousAt_const.mul h1)).div
    (continuousAt_id.pow 3) (pow_ne_zero 3 hp.ne')).continuousWithinAt

theorem wD2Seg_continuousOn (j : Fin 4) :
    ContinuousOn (wD2Seg j) (Set.Icc (bsplineKnot j.castSucc) (bsplineKnot j.succ)) := by
  intro v hv
  have hp : 0 < v := lt_of_lt_of_le (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hv.1
  have hlog : ContinuousAt (fun x : ℝ => Real.log (x / eB)) v :=
    ContinuousAt.comp (g := Real.log) (f := fun x : ℝ => x / eB)
      (Real.continuousAt_log (div_ne_zero hp.ne' (by unfold eB; norm_num))) (continuousAt_id.div_const eB)
  have h1 : ContinuousAt (fun x : ℝ => psiD1 (Real.log (x / eB))) v :=
    ((bspline3_d1_continuous.comp (continuous_id.div_const _)).div_const _).continuousAt.comp hlog
  have h2 : ContinuousAt (fun x : ℝ => psiD2 (Real.log (x / eB))) v :=
    ((bspline3_d2_continuous.comp (continuous_id.div_const _)).div_const _).continuousAt.comp hlog
  exact (((continuousAt_const.add (continuousAt_const.mul h2)).sub (continuousAt_const.mul h1)).div
    (continuousAt_id.pow 4) (pow_ne_zero 4 hp.ne')).continuousWithinAt

theorem phiD3Seg_eq_phiD3Reg_on_Ioo (j : Fin 4) {v : ℝ}
    (hv : v ∈ Set.Ioo (bsplineKnot j.castSucc) (bsplineKnot j.succ)) :
    phiD3Seg j v = phiD3Reg v := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  have hd0 : 0 < 2 * delta := by linarith [delta_pos]
  have hp : 0 < v := lt_trans (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hv.1
  unfold phiD3Seg phiD3Reg psiD3; rw [ite_eq_left hp]
  have hc : bspline3_d3 (Real.log (v / eB) / (2 * delta)) = d3Const j := by
    refine bspline3_d3_on_Ioo j ?_ ?_
    · change ((j.castSucc).val : ℝ) - 2 < Real.log (v / eB) / (2 * delta)
      rw [← log_knot_div_two_delta j.castSucc]
      exact div_lt_div_of_pos_right
        (Real.log_lt_log (div_pos (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hB0)
          (div_lt_div_of_pos_right hv.1 hB0)) hd0
    · have hsucc : ((j.succ).val : ℝ) - 2 = (j.val : ℝ) - 1 := by simp [Fin.val_succ]; ring
      rw [← hsucc, ← log_knot_div_two_delta j.succ]
      exact div_lt_div_of_pos_right
        (Real.log_lt_log (div_pos hp hB0) (div_lt_div_of_pos_right hv.2 hB0)) hd0
  rw [hc]

theorem wD2Seg_eq_wD2Reg_on_Ioo (j : Fin 4) {v : ℝ}
    (hv : v ∈ Set.Ioo (bsplineKnot j.castSucc) (bsplineKnot j.succ)) :
    wD2Seg j v = wD2Reg v := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  have hd0 : 0 < 2 * delta := by linarith [delta_pos]
  have hp : 0 < v := lt_trans (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hv.1
  unfold wD2Seg wD2Reg psiD3; rw [ite_eq_left hp]
  have hc : bspline3_d3 (Real.log (v / eB) / (2 * delta)) = d3Const j := by
    refine bspline3_d3_on_Ioo j ?_ ?_
    · change ((j.castSucc).val : ℝ) - 2 < Real.log (v / eB) / (2 * delta)
      rw [← log_knot_div_two_delta j.castSucc]
      exact div_lt_div_of_pos_right
        (Real.log_lt_log (div_pos (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hB0)
          (div_lt_div_of_pos_right hv.1 hB0)) hd0
    · have hsucc : ((j.succ).val : ℝ) - 2 = (j.val : ℝ) - 1 := by simp [Fin.val_succ]; ring
      rw [← hsucc, ← log_knot_div_two_delta j.succ]
      exact div_lt_div_of_pos_right
        (Real.log_lt_log (div_pos hp hB0) (div_lt_div_of_pos_right hv.2 hB0)) hd0
  rw [hc]

/-- Exact vanishing moments of `phiD1` and `phiD2` on `[eA, eC]`. -/
theorem phiD1_integral_zero : ∫ v in eA..eC, phiD1 v = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => phiSmoothC_hasDerivAt v) (phiD1_continuous.intervalIntegrable eA eC)
  rw [h, phiSmoothC_eq_zero_outside_A11 (Or.inr le_rfl),
    phiSmoothC_eq_zero_outside_A11 (Or.inl le_rfl), sub_self]

theorem phiD2_integral_zero : ∫ v in eA..eC, phiD2 v = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => phiD1_hasDerivAt v) (phiD2_continuous.intervalIntegrable eA eC)
  rw [h, phiD1_eq_zero_outside_A11 (Or.inr le_rfl),
    phiD1_eq_zero_outside_A11 (Or.inl le_rfl), sub_self]

theorem phiD2_first_moment_zero : ∫ v in eA..eC, v * phiD2 v = 0 := by
  have h1 : IntervalIntegrable (fun v => v * phiD2 v) volume eA eC :=
    (continuous_id.mul phiD2_continuous).intervalIntegrable eA eC
  have h2 : IntervalIntegrable phiD1 volume eA eC := phiD1_continuous.intervalIntegrable eA eC
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun v => v * phiD1 v)
    (fun v _ => ((hasDerivAt_id v).mul (phiD1_hasDerivAt v)).congr_deriv (by simp only [id_eq]; ring))
    (h1.add h2)
  rw [intervalIntegral.integral_add h1 h2, phiD1_eq_zero_outside_A11 (Or.inr le_rfl),
    phiD1_eq_zero_outside_A11 (Or.inl le_rfl), phiD1_integral_zero] at hftc
  linarith

/-! ### Section 2 (Priorität 1): Exact arithmetic bridge `B_w(X) = ∑ μ(n) φ'(n/X)` -/

/-- Exact identity `K_H'(u) = ∑_{1 ≤ d ≤ H} μ(d) k'(u / d)` for `u ≥ 0`. -/
theorem KHDeriv_eq_sum_moebius_kDeriv (H : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    KHDeriv H u = ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * kDeriv (u / (d : ℝ)) := by
  have hfloor : ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * (⌊u / (d : ℝ)⌋₊ : ℝ) =
      ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (GreenV6.CoupledTrap.cH H n : ℝ) := by
    have h1 : ∀ d ∈ Finset.Icc 1 H,
        (ArithmeticFunction.moebius d : ℝ) * (⌊u / (d : ℝ)⌋₊ : ℝ) =
        ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
      have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hcard : ((Finset.Icc 1 ⌊u⌋₊).filter (fun n => d ∣ n)).card = (Finset.Icc 1 ⌊u / (d : ℝ)⌋₊).card := by
        refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
        · intro n hn
          have ⟨hni, hdvd⟩ := Finset.mem_filter.mp hn
          have ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hni
          rw [Finset.mem_Icc]
          have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
          have hq2 : n / d ≤ ⌊u / (d : ℝ)⌋₊ := by
            refine Nat.le_floor ?_
            rw [le_div_iff₀ hd0]
            calc ((n / d : ℕ) : ℝ) * (d : ℝ) = ((n / d * d : ℕ) : ℝ) := by push_cast; rfl
              _ = (n : ℝ) := by rw [Nat.div_mul_cancel hdvd]
              _ ≤ u := (by exact_mod_cast hn2 : (n : ℝ) ≤ (⌊u⌋₊ : ℝ)).trans (Nat.floor_le hu)
          exact ⟨hq1, hq2⟩
        · intro n₁ hn₁ n₂ hn₂ heq
          have d1 := (Finset.mem_filter.mp hn₁).2
          have d2 := (Finset.mem_filter.mp hn₂).2
          have := congrArg (· * d) heq
          simpa [Nat.div_mul_cancel d1, Nat.div_mul_cancel d2] using this
        · intro q hq
          have ⟨hq1, hq2⟩ := Finset.mem_Icc.mp hq
          refine ⟨q * d, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, ?_⟩, dvd_mul_left d q⟩,
            Nat.mul_div_cancel q (by omega)⟩
          refine Nat.le_floor ?_
          calc ((q * d : ℕ) : ℝ) = (q : ℝ) * (d : ℝ) := by push_cast; rfl
            _ ≤ (u / (d : ℝ)) * (d : ℝ) := mul_le_mul_of_nonneg_right
                ((by exact_mod_cast hq2 : (q : ℝ) ≤ (⌊u / (d : ℝ)⌋₊ : ℝ)).trans
                  (Nat.floor_le (div_nonneg hu hd0.le))) hd0.le
            _ = u := div_mul_cancel₀ u hd0.ne'
      rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, ← hcard]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    unfold GreenV6.CoupledTrap.cH; push_cast; rfl
  have hk_rw : ∀ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℝ) * kDeriv (u / (d : ℝ)) =
      (ArithmeticFunction.moebius d : ℝ) / 2 - (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) * u +
      (ArithmeticFunction.moebius d : ℝ) * (⌊u / (d : ℝ)⌋₊ : ℝ) := by
    intro d _
    have hd0 : 0 ≤ u / (d : ℝ) := div_nonneg hu (Nat.cast_nonneg d)
    unfold kDeriv Int.fract
    rw [← Int.natCast_floor_eq_floor hd0]
    push_cast; ring
  rw [Finset.sum_congr rfl hk_rw, Finset.sum_add_distrib, Finset.sum_sub_distrib, hfloor]
  unfold KHDeriv mertens ahHarmonic
  rw [← Finset.sum_div, ← Finset.sum_mul]
  push_cast; ring

/-- Exact decomposition `B_w(X) = ∑_{1 ≤ d ≤ ⌊X⌋₊} μ(d) I_d(X)`. -/
theorem BwC_eq_sum_moebius_channel {X : ℝ} (hX : 0 < X) :
    BwC X = ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius d : ℝ) *
      ∫ v in eA..eC, phiD2 v * kDeriv (v * X / (d : ℝ)) := by
  unfold BwC
  have hrew : ∀ v ∈ Set.uIcc eA eC, phiD2 v * KHDeriv ⌊X⌋₊ (v * X) =
      ∑ d ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.moebius d : ℝ) * (phiD2 v * kDeriv (v * X / (d : ℝ))) := by
    intro v hv
    rw [Set.uIcc_of_le (by unfold eA eC; norm_num : eA ≤ eC)] at hv
    have hv0 : 0 ≤ v * X := mul_nonneg (by unfold eA at hv; linarith [hv.1]) hX.le
    rw [KHDeriv_eq_sum_moebius_kDeriv ⌊X⌋₊ hv0, Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_finsetSum]
  · exact Finset.sum_congr rfl fun d _ => intervalIntegral.integral_const_mul _ _
  · intro d _
    have hmeas : Measurable (fun v : ℝ => (ArithmeticFunction.moebius d : ℝ) * (phiD2 v * kDeriv (v * X / (d : ℝ)))) :=
      measurable_const.mul (phiD2_continuous.measurable.mul
        ((measurable_const.sub measurable_fract).comp ((measurable_id.mul_const X).div_const _)))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn phiD2_continuous.continuousOn (s := Set.Icc eA eC)
    refine IntervalIntegrable.mono_fun' (g := fun _ => max B 0) intervalIntegrable_const hmeas.aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun v hv => ?_
    rw [Set.uIoc_of_le (by unfold eA eC; norm_num : eA ≤ eC)] at hv
    have hBv : |phiD2 v| ≤ B := by simpa [Real.norm_eq_abs] using hB v ⟨hv.1.le, hv.2⟩
    have hvB : |phiD2 v| ≤ max B 0 := hBv.trans (le_max_left _ _)
    have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    have hk : |kDeriv (v * X / (d : ℝ))| ≤ 1 := by
      unfold kDeriv; rw [abs_le]; constructor <;> linarith [Int.fract_nonneg (v * X / (d : ℝ)), Int.fract_lt_one (v * X / (d : ℝ))]
    dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |(ArithmeticFunction.moebius d : ℝ)| * (|phiD2 v| * |kDeriv (v * X / (d : ℝ))|)
        ≤ 1 * (max B 0 * 1) := mul_le_mul hμ
            (mul_le_mul hvB hk (abs_nonneg _) (le_max_right _ _)) (by positivity) zero_le_one
      _ = max B 0 := by ring

/-- **Priorität 1 — Exact arithmetic bridge (ZERO extra hypotheses!):**
for every `X ≥ 1`,
`B_w(X) = ∑' n : ℕ, μ(n) * φ'(n / X)`. -/
theorem BwC_eq_sum_moebius_deriv_phi {X : ℝ} (hX : 1 ≤ X) :
    BwC X = ∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) * phiD1 ((n : ℝ) / X) := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  set H : ℕ := ⌊X⌋₊
  have hH_le : (H : ℝ) ≤ X := Nat.floor_le hX0.le
  have hX_lt : X < (H : ℝ) + 1 := Nat.lt_floor_add_one X
  rw [BwC_eq_sum_moebius_channel hX0]
  have hch : ∀ d ∈ Finset.Icc 1 H,
      ∫ v in eA..eC, phiD2 v * kDeriv (v * X / (d : ℝ)) =
        -∑ j ∈ Finset.Ico ⌈eA * X / (d : ℝ)⌉₊ ⌈eC * X / (d : ℝ)⌉₊, phiD1 ((j : ℝ) * (d : ℝ) / X) :=
    fun d hd => channel_integral_eq_neg_sum phiD1_hasDerivAt phiD2_continuous
      (phiD1_eq_zero_outside_A11 (Or.inl le_rfl))
      (phiD1_eq_zero_outside_A11 (Or.inr le_rfl))
      phiD1_integral_zero
      hX0 (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_congr rfl fun d hd => by rw [hch d hd]]
  -- Set finite ambient range N = ⌈eC * X⌉₊
  set N : ℕ := ⌈eC * X⌉₊
  have hinner_eq : ∀ d ∈ Finset.Icc 1 H,
      (ArithmeticFunction.moebius d : ℝ) *
        (-∑ j ∈ Finset.Ico ⌈eA * X / (d : ℝ)⌉₊ ⌈eC * X / (d : ℝ)⌉₊, phiD1 ((j : ℝ) * (d : ℝ) / X)) =
      -∑ n ∈ Finset.Ico ⌈eA * X⌉₊ N,
        if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * phiD1 ((n : ℝ) / X) else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd1)
    rw [mul_neg, neg_inj, Finset.mul_sum]
    have hfilt : ∑ n ∈ Finset.Ico ⌈eA * X⌉₊ N,
        (if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * phiD1 ((n : ℝ) / X) else 0) =
      ∑ n ∈ (Finset.Ico ⌈eA * X⌉₊ N).filter (fun n => d ∣ n),
        (ArithmeticFunction.moebius d : ℝ) * phiD1 ((n : ℝ) / X) := by
      rw [← Finset.sum_filter]
    rw [hfilt]
    refine Finset.sum_nbij' (fun j => j * d) (fun n => n / d) ?_ ?_ ?_ ?_ ?_
    · intro j hj
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
      have hlo : eA * X ≤ ((j * d : ℕ) : ℝ) := by
        have := (Nat.le_ceil _).trans (by exact_mod_cast h1 : (⌈eA * X / (d : ℝ)⌉₊ : ℝ) ≤ (j : ℝ))
        have h' := (div_le_iff₀ hd0).mp this
        push_cast; linarith
      have hhi : ((j * d : ℕ) : ℝ) < eC * X := by
        have hlt : (j : ℝ) < eC * X / (d : ℝ) := by
          by_contra hc; push Not at hc
          exact not_lt_of_ge (Nat.ceil_le.mpr hc) h2
        push_cast; exact (lt_div_iff₀ hd0).mp hlt
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hlo, by
        by_contra hc; push Not at hc
        have : (N : ℝ) ≤ ((j * d : ℕ) : ℝ) := by exact_mod_cast hc
        linarith [Nat.le_ceil (eC * X)]⟩, ⟨j, by ring⟩⟩
    · intro n hn
      have ⟨hmem, hdvd⟩ := Finset.mem_filter.mp hn
      have ⟨h1, h2⟩ := Finset.mem_Ico.mp hmem
      have hmul_eq : ((n / d : ℕ) : ℝ) * (d : ℝ) = (n : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hlo : eA * X / (d : ℝ) ≤ ((n / d : ℕ) : ℝ) := by
        rw [div_le_iff₀ hd0, hmul_eq]
        exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have hhi : ((n / d : ℕ) : ℝ) < eC * X / (d : ℝ) := by
        rw [lt_div_iff₀ hd0, hmul_eq]
        by_contra hc; push Not at hc
        exact not_lt_of_ge (Nat.ceil_le.mpr hc) h2
      exact Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hlo, by
        by_contra hc; push Not at hc
        have : (⌈eC * X / (d : ℝ)⌉₊ : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast hc
        linarith [Nat.le_ceil (eC * X / (d : ℝ))]⟩
    · intro j _; exact Nat.mul_div_cancel j (Nat.pos_of_ne_zero (by omega))
    · intro n hn; exact Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
    · intro j _; push_cast; rfl
  rw [Finset.sum_congr rfl hinner_eq, Finset.sum_neg_distrib, Finset.sum_comm]
  have hseam : ∀ n ∈ Finset.Ico ⌈eA * X⌉₊ N,
      (∑ d ∈ Finset.Icc 1 H, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * phiD1 ((n : ℝ) / X) else 0) =
      -(ArithmeticFunction.moebius n : ℝ) * phiD1 ((n : ℝ) / X) := by
    intro n hn
    have ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    have hlo : eA * X ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hhi : (n : ℝ) < eC * X := by
      by_contra hc; push Not at hc
      exact not_lt_of_ge (Nat.ceil_le.mpr hc) h2
    have ⟨hn_lo, hn_hi⟩ := a11_index_in_seam hX hlo hhi
    have hH1 : 1 ≤ H := Nat.le_floor (by exact_mod_cast hX)
    have hcH : GreenV6.CoupledTrap.cH H n = -ArithmeticFunction.moebius n := cH_seam_eq_neg_moebius hH1 hn_lo hn_hi
    have hsum_d : (∑ d ∈ Finset.Icc 1 H, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) =
        (GreenV6.CoupledTrap.cH H n : ℝ) := by
      unfold GreenV6.CoupledTrap.cH; push_cast; rfl
    calc ∑ d ∈ Finset.Icc 1 H, (if d ∣ n then (ArithmeticFunction.moebius d : ℝ) * phiD1 ((n : ℝ) / X) else 0)
        = (∑ d ∈ Finset.Icc 1 H, if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0) * phiD1 ((n : ℝ) / X) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
      _ = (GreenV6.CoupledTrap.cH H n : ℝ) * phiD1 ((n : ℝ) / X) := by rw [hsum_d]
      _ = -(ArithmeticFunction.moebius n : ℝ) * phiD1 ((n : ℝ) / X) := by rw [hcH]; push_cast; ring
  rw [Finset.sum_congr rfl hseam]
  have hneg_cancel : -∑ n ∈ Finset.Ico ⌈eA * X⌉₊ N, -(ArithmeticFunction.moebius n : ℝ) * phiD1 ((n : ℝ) / X) =
      ∑ n ∈ Finset.Ico ⌈eA * X⌉₊ N, (ArithmeticFunction.moebius n : ℝ) * phiD1 ((n : ℝ) / X) := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun n _ => by ring
  rw [hneg_cancel]
  symm
  refine tsum_eq_sum fun n hn => ?_
  have hnot : (n : ℝ) / X ≤ eA ∨ eC ≤ (n : ℝ) / X := by
    simp only [Finset.mem_Ico, not_and_or, not_lt] at hn
    rcases hn with hlo | hhi
    · left; rw [div_le_iff₀ hX0]
      have : (n : ℝ) < eA * X := by
        by_contra hc; push Not at hc
        exact hlo (Nat.ceil_le.mpr hc)
      linarith
    · right; rw [le_div_iff₀ hX0]
      exact (Nat.le_ceil _).trans (by exact_mod_cast hhi)
  rw [phiD1_eq_zero_outside_A11 hnot, mul_zero]

/-- Exact normalized bridge `B_w(X) / X = prodTW Wsm X` for every `X ≥ 1`. -/
theorem BwC_div_X_eq_prodTW {X : ℝ} (hX : 1 ≤ X) :
    BwC X / X = prodTW Wsm X := by
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  rw [BwC_eq_sum_moebius_deriv_phi hX, div_eq_mul_inv, ← tsum_mul_right]
  unfold prodTW Wsm
  refine tsum_congr fun n => ?_
  by_cases h0 : n = 0
  · subst h0; simp [phiD1]
  · simp only [h0, ite_false]
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast h0
    field_simp [hX0.ne', hn0]

/-! ### Section 3 (Priorität 2): Exact Stieltjes / piecewise-classical double IBP & analytic `C_w` -/

private lemma knot_subinterval_IBP1 (j : Fin 4) {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    let h : ℝ := (d : ℝ) / X
    let a := bsplineKnot j.castSucc
    let b := bsplineKnot j.succ
    ∫ v in a..b, phiD2 v * kDeriv (v / h) =
      h * (phiD2 b * kCore (b / h) - phiD2 a * kCore (a / h)) -
      h * ∫ v in a..b, phiD3Seg j v * kCore (v / h) := by
  dsimp only
  set h : ℝ := (d : ℝ) / X
  set a := bsplineKnot j.castSucc
  set b := bsplineKnot j.succ
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hh0 : 0 < h := div_pos hd0 hX
  have hab : a ≤ b := bsplineKnot_strictMono.monotone (by simp [Fin.le_def])
  -- Change of variables u = v / h to step cleanly over integer breaks of kCore
  have hcont_seg := phiD3Seg_continuousOn j
  have hder_oo : ∀ v ∈ Set.Ioo a b, HasDerivAt phiD2 (phiD3Seg j v) v := fun v hv => by
    rw [phiD3Seg_eq_phiD3Reg_on_Ioo j hv]
    exact phiD2_hasDerivAt_on_knot_Ioo j hv
  have hcont_k : Continuous (fun v : ℝ => kCore (v / h)) :=
    kCore_continuous.comp (continuous_id.div_const h)
  have hseg_int : IntervalIntegrable (fun v : ℝ => phiD3Seg j v * kCore (v / h)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    exact hcont_seg.mul hcont_k.continuousOn
  have hk_int : IntervalIntegrable (fun v : ℝ => phiD2 v * kDeriv (v / h)) volume a b := by
    have hmeas : Measurable (fun v : ℝ => phiD2 v * kDeriv (v / h)) :=
      phiD2_continuous.measurable.mul ((measurable_const.sub measurable_fract).comp (measurable_id.div_const h))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn phiD2_continuous.continuousOn (s := Set.Icc a b)
    refine IntervalIntegrable.mono_fun' (g := fun _ => max B 0) intervalIntegrable_const hmeas.aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun v hv => ?_
    rw [Set.uIoc_of_le hab] at hv
    have hBv : |phiD2 v| ≤ B := by simpa [Real.norm_eq_abs] using hB v ⟨hv.1.le, hv.2⟩
    have hvB : |phiD2 v| ≤ max B 0 := hBv.trans (le_max_left _ _)
    have hk : |kDeriv (v / h)| ≤ 1 := by
      unfold kDeriv; rw [abs_le]; constructor <;> linarith [Int.fract_nonneg (v / h), Int.fract_lt_one (v / h)]
    dsimp only; rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (phiD2 v), abs_nonneg (kDeriv (v / h))]
  -- Prove FTC on any subinterval [x, y] ⊆ [a, b] with no integer strictly inside (x/h, y/h)
  have hpiece : ∀ {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b →
      (∀ v ∈ Set.Ioo x y, ∀ m : ℤ, v / h ≠ (m : ℝ)) →
      ∫ v in x..y, (phiD2 v * kDeriv (v / h) + h * (phiD3Seg j v * kCore (v / h))) =
        h * (phiD2 y * kCore (y / h) - phiD2 x * kCore (x / h)) := by
    intro x y hax hxy hyb hno
    have hi1 : IntervalIntegrable (fun v : ℝ => phiD2 v * kDeriv (v / h)) volume x y :=
      hk_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hab]; exact ⟨hax, by linarith⟩)
        (by rw [Set.uIcc_of_le hab]; exact ⟨by linarith, hyb⟩))
    have hi2 : IntervalIntegrable (fun v : ℝ => h * (phiD3Seg j v * kCore (v / h))) volume x y :=
      (hseg_int.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hab]; exact ⟨hax, by linarith⟩)
        (by rw [Set.uIcc_of_le hab]; exact ⟨by linarith, hyb⟩))).const_mul h
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxy
      (f := fun v : ℝ => h * (phiD2 v * kCore (v / h)))
      (f' := fun v : ℝ => phiD2 v * kDeriv (v / h) + h * (phiD3Seg j v * kCore (v / h)))
      ((continuous_const.mul (phiD2_continuous.mul hcont_k)).continuousOn)
      (fun v hv => by
        have hvoo : v ∈ Set.Ioo a b := ⟨lt_of_le_of_lt hax hv.1, lt_of_lt_of_le hv.2 hyb⟩
        have hfr : Int.fract (v / h) ≠ 0 := fun h0 =>
          hno v hv ⌊v / h⌋ (by unfold Int.fract at h0; linarith)
        have hk_der : HasDerivAt (fun t : ℝ => kCore (t / h)) (kDeriv (v / h) / h) v := by
          have hc := (kCore_hasDerivAt_of_not_int (x := v / h) hfr).comp v ((hasDerivAt_id v).div_const h)
          exact (hc.congr_deriv (by ring) : HasDerivAt (kCore ∘ fun t : ℝ => t / h) (kDeriv (v / h) / h) v)
        have hp := ((hder_oo v hvoo).mul hk_der).const_mul h
        exact hp.congr_deriv (by field_simp [hh0.ne']; ring))
      (hi1.add hi2)
    simpa [mul_sub] using hftc
  -- Induction on ⌈y/h⌉₊ - ⌊x/h⌋₊ splitting at integer multiples of h
  have hgen : ∀ (k : ℕ) {x y : ℝ}, a ≤ x → x ≤ y → y ≤ b → ⌈y / h⌉₊ - ⌊x / h⌋₊ = k →
      ∫ v in x..y, (phiD2 v * kDeriv (v / h) + h * (phiD3Seg j v * kCore (v / h))) =
        h * (phiD2 y * kCore (y / h) - phiD2 x * kCore (x / h)) := by
    intro k; induction k with
    | zero =>
      intro x y hax hxy hyb hk
      refine hpiece hax hxy hyb fun v hv m hm => ?_
      have hx0 : 0 < x / h := div_pos (lt_of_lt_of_le (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hax) hh0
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
      have hxp : x < p := by
        have : x / h < ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one _
        exact (div_lt_iff₀ hh0).mp this
      by_cases hpy : p ≤ y
      · have hl := hpiece hax hxp.le (by linarith) fun v hv m hm => by
          have hx0 : 0 < x / h := div_pos (lt_of_lt_of_le (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hax) hh0
          have hv1 : x / h < (m : ℝ) := by rw [← hm]; exact div_lt_div_of_pos_right hv.1 hh0
          have hv2 : (m : ℝ) < ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) := by
            rw [← hm]; have := div_lt_div_of_pos_right hv.2 hh0
            rwa [show p / h = ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) by dsimp [p]; field_simp [hh0.ne']] at this
          have hfx : (⌊x / h⌋₊ : ℝ) ≤ x / h := Nat.floor_le hx0.le
          have h1 : (⌊x / h⌋₊ : ℤ) < m := by exact_mod_cast lt_of_le_of_lt hfx hv1
          have h2 : m < (⌊x / h⌋₊ + 1 : ℤ) := by exact_mod_cast hv2
          omega
        have hfl_p : ⌊p / h⌋₊ = ⌊x / h⌋₊ + 1 := by
          rw [show p / h = ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) by dsimp [p]; field_simp [hh0.ne'], Nat.floor_natCast]
        have hr := ih (by linarith) hpy hyb (by rw [hfl_p]; omega)
        have hsub : ∀ {s t : ℝ}, a ≤ s → s ≤ t → t ≤ b →
            IntervalIntegrable (fun v : ℝ => phiD2 v * kDeriv (v / h) + h * (phiD3Seg j v * kCore (v / h))) volume s t := by
          intro s t hs hst ht
          exact (hk_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab]; exact ⟨hs, by linarith⟩)
            (by rw [Set.uIcc_of_le hab]; exact ⟨by linarith, ht⟩))).add
            ((hseg_int.mono_set (Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hab]; exact ⟨hs, by linarith⟩)
              (by rw [Set.uIcc_of_le hab]; exact ⟨by linarith, ht⟩))).const_mul h)
        rw [← intervalIntegral.integral_add_adjacent_intervals (hsub hax hxp.le (by linarith)) (hsub (by linarith) hpy hyb), hl, hr]
        ring
      · push Not at hpy
        refine hpiece hax hxy hyb fun v hv m hm => ?_
        have hx0 : 0 < x / h := div_pos (lt_of_lt_of_le (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hax) hh0
        have hv1 : x / h < (m : ℝ) := by rw [← hm]; exact div_lt_div_of_pos_right hv.1 hh0
        have hv2 : (m : ℝ) < ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) := by
          rw [← hm]; have := div_lt_div_of_pos_right (lt_trans hv.2 hpy) hh0
          rwa [show p / h = ((⌊x / h⌋₊ + 1 : ℕ) : ℝ) by dsimp [p]; field_simp [hh0.ne']] at this
        have hfx : (⌊x / h⌋₊ : ℝ) ≤ x / h := Nat.floor_le hx0.le
        have h1 : (⌊x / h⌋₊ : ℤ) < m := by exact_mod_cast lt_of_le_of_lt hfx hv1
        have h2 : m < (⌊x / h⌋₊ + 1 : ℤ) := by exact_mod_cast hv2
        omega
  have hres := hgen (⌈b / h⌉₊ - ⌊a / h⌋₊) le_rfl hab le_rfl rfl
  rw [intervalIntegral.integral_add hk_int (hseg_int.const_mul h), intervalIntegral.integral_const_mul] at hres
  linarith

private lemma knot_subinterval_IBP2 (j : Fin 4) {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    let h : ℝ := (d : ℝ) / X
    let a := bsplineKnot j.castSucc
    let b := bsplineKnot j.succ
    ∫ v in a..b, phiD3Seg j v * gCore (v / h) =
      h * (phiD3Seg j b * primP (b / h) - phiD3Seg j a * primP (a / h)) -
      h * ∫ v in a..b, wD2Seg j v * primP (v / h) := by
  dsimp only
  set h : ℝ := (d : ℝ) / X
  set a := bsplineKnot j.castSucc
  set b := bsplineKnot j.succ
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hh0 : 0 < h := div_pos hd0 hX
  have hab : a ≤ b := bsplineKnot_strictMono.monotone (by simp [Fin.le_def])
  have hP_cont : Continuous (fun v : ℝ => primP (v / h)) := primP_continuous.comp (continuous_id.div_const h)
  have hg_cont : Continuous (fun v : ℝ => gCore (v / h)) := by
    have : (fun v : ℝ => gCore (v / h)) = fun v => kCore (v / h) - 1 / 12 := rfl
    rw [this]; exact (kCore_continuous.comp (continuous_id.div_const h)).sub continuous_const
  have hi1 : IntervalIntegrable (fun v : ℝ => phiD3Seg j v * gCore (v / h)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
    exact (phiD3Seg_continuousOn j).mul hg_cont.continuousOn
  have hi2 : IntervalIntegrable (fun v : ℝ => h * (wD2Seg j v * primP (v / h))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
    exact continuousOn_const.mul ((wD2Seg_continuousOn j).mul hP_cont.continuousOn)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := fun v : ℝ => h * (phiD3Seg j v * primP (v / h)))
    (f' := fun v : ℝ => phiD3Seg j v * gCore (v / h) + h * (wD2Seg j v * primP (v / h)))
    (continuousOn_const.mul ((phiD3Seg_continuousOn j).mul hP_cont.continuousOn))
    (fun v hv => by
      have hloc : phiD3Seg j =ᶠ[nhds v] phiD3Reg :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun x hx => phiD3Seg_eq_phiD3Reg_on_Ioo j hx
      have hd_seg : HasDerivAt (phiD3Seg j) (wD2Seg j v) v := by
        rw [wD2Seg_eq_wD2Reg_on_Ioo j hv]
        exact (phiD3Reg_hasDerivAt_on_knot_Ioo j hv).congr_of_eventuallyEq hloc
      have hd_P : HasDerivAt (fun t : ℝ => primP (t / h)) (gCore (v / h) / h) v := by
        have hc := (primP_hasDerivAt (v / h)).comp v ((hasDerivAt_id v).div_const h)
        exact (hc.congr_deriv (by rw [div_eq_mul_inv (a := gCore _)]; ring) :
          HasDerivAt (primP ∘ fun t : ℝ => t / h) (gCore (v / h) / h) v)
      exact ((hd_seg.mul hd_P).const_mul h).congr_deriv (by field_simp [hh0.ne']; ring))
    (hi1.add hi2)
  rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma bspline_jump_match (k : Fin 5) :
    (match k with
     | 0 => phiD3Seg 0 (bsplineKnot 0)
     | 1 => phiD3Seg 1 (bsplineKnot 1) - phiD3Seg 0 (bsplineKnot 1)
     | 2 => phiD3Seg 2 (bsplineKnot 2) - phiD3Seg 1 (bsplineKnot 2)
     | 3 => phiD3Seg 3 (bsplineKnot 3) - phiD3Seg 2 (bsplineKnot 3)
     | 4 => -phiD3Seg 3 (bsplineKnot 4)) = bsplineJump k := by
  have hd0 : 0 < 2 * delta := by linarith [delta_pos]
  have hp : ∀ j : Fin 5, 0 < bsplineKnot j := fun j =>
    lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j).1
  have h1_0 : psiD1 (Real.log (bsplineKnot 0 / eB)) = 0 := by
    unfold psiD1; rw [log_knot_div_two_delta 0]; norm_num [bspline3_d1]
  have h2_0 : psiD2 (Real.log (bsplineKnot 0 / eB)) = 0 := by
    unfold psiD2; rw [log_knot_div_two_delta 0]; norm_num [bspline3_d2]
  have h1_4 : psiD1 (Real.log (bsplineKnot 4 / eB)) = 0 := by
    unfold psiD1; rw [log_knot_div_two_delta 4]; norm_num [bspline3_d1]
  have h2_4 : psiD2 (Real.log (bsplineKnot 4 / eB)) = 0 := by
    unfold psiD2; rw [log_knot_div_two_delta 4]; norm_num [bspline3_d2]
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue, phiD3Seg, d3Const, bsplineJump, Nat.choose_zero_right]
    rw [h1_0, h2_0]; push_cast; field_simp [hd0.ne', (hp 0).ne']; ring
  · simp only [Fin.mk_one, Fin.isValue, phiD3Seg, d3Const, bsplineJump]
    have : Nat.choose 4 1 = 4 := by decide
    rw [this]; push_cast; field_simp [hd0.ne', (hp 1).ne']; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, phiD3Seg, d3Const, bsplineJump]
    have : Nat.choose 4 2 = 6 := by decide
    rw [this]; push_cast; field_simp [hd0.ne', (hp 2).ne']; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, phiD3Seg, d3Const, bsplineJump]
    have : Nat.choose 4 3 = 4 := by decide
    rw [this]; push_cast; field_simp [hd0.ne', (hp 3).ne']; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, phiD3Seg, d3Const, bsplineJump]
    have : Nat.choose 4 4 = 1 := by decide
    rw [this, h1_4, h2_4]; push_cast; field_simp [hd0.ne', (hp 4).ne']; ring

/-- **Priorität 2 — Exact Stieltjes / piecewise-classical double-IBP identity (ZERO `hIBP`!):**
for every `X > 0` and `d ≥ 1`,
`∫_{eA}^{eC} φ''(v) k'(vX/d) dv = (d/X)² * (∑_{j : Fin 4} ∫_{v_j}^{v_{j+1}} w''_reg(v) P(vX/d) dv + ∑_{j : Fin 5} Δw'(v_j) P(v_j X/d))`.
Notice all five discrete knot jumps are included explicitly — repairing Audit Defect V8-1. -/
theorem channel_integral_eq_stieltjes_bspline {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    ∫ v in eA..eC, phiD2 v * kDeriv (v * X / (d : ℝ)) =
      ((d : ℝ) / X) ^ 2 *
        ((∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ),
            wD2Seg j v * primP (v * X / (d : ℝ))) +
          ∑ j : Fin 5, bsplineJump j * primP (bsplineKnot j * X / (d : ℝ))) := by
  set h : ℝ := (d : ℝ) / X
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hh0 : 0 < h := div_pos hd0 hX
  have hdiv : ∀ v : ℝ, v / h = v * X / (d : ℝ) := fun v => by dsimp [h]; field_simp [hX.ne', hd0.ne']
  have hAC : eA ≤ eC := by unfold eA eC; norm_num
  have hv0 : eA < bsplineKnot 0 := (bsplineKnot_in_A11 0).1
  have hv4 : bsplineKnot 4 < eC := (bsplineKnot_in_A11 4).2
  -- Restrict integral from [eA, eC] to [v_0, v_4]
  have hint_fn : ∀ {x y : ℝ}, x ≤ y → IntervalIntegrable (fun v : ℝ => phiD2 v * kDeriv (v / h)) volume x y := by
    intro x y hxy
    have hmeas : Measurable (fun v : ℝ => phiD2 v * kDeriv (v / h)) :=
      phiD2_continuous.measurable.mul ((measurable_const.sub measurable_fract).comp (measurable_id.div_const h))
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn phiD2_continuous.continuousOn (s := Set.Icc x y)
    refine IntervalIntegrable.mono_fun' (g := fun _ => max B 0) intervalIntegrable_const hmeas.aestronglyMeasurable ?_
    refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun v hv => ?_
    rw [Set.uIoc_of_le hxy] at hv
    have hBv : |phiD2 v| ≤ B := by simpa [Real.norm_eq_abs] using hB v ⟨hv.1.le, hv.2⟩
    have hvB : |phiD2 v| ≤ max B 0 := hBv.trans (le_max_left _ _)
    have hk : |kDeriv (v / h)| ≤ 1 := by
      unfold kDeriv; rw [abs_le]; constructor <;> linarith [Int.fract_nonneg (v / h), Int.fract_lt_one (v / h)]
    dsimp only; rw [Real.norm_eq_abs, abs_mul]; nlinarith [abs_nonneg (phiD2 v), abs_nonneg (kDeriv (v / h))]
  have hL0 : ∫ v in eA..(bsplineKnot 0), phiD2 v * kDeriv (v / h) = 0 := by
    rw [intervalIntegral.integral_congr fun v hv => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hv0.le] at hv
    rw [phiD2_eq_zero_of_outside (Or.inl (by rw [← bsplineKnot_zero]; exact hv.2)), zero_mul]
  have hR0 : ∫ v in (bsplineKnot 4)..eC, phiD2 v * kDeriv (v / h) = 0 := by
    rw [intervalIntegral.integral_congr fun v hv => ?_, intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hv4.le] at hv
    rw [phiD2_eq_zero_of_outside (Or.inr (by rw [← bsplineKnot_four]; exact hv.1)), zero_mul]
  have hsplit_e : ∫ v in eA..eC, phiD2 v * kDeriv (v * X / (d : ℝ)) =
      ∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), phiD2 v * kDeriv (v / h) := by
    simp_rw [← hdiv]
    have h04 : ∫ v in eA..eC, phiD2 v * kDeriv (v / h) = ∫ v in (bsplineKnot 0)..(bsplineKnot 4), phiD2 v * kDeriv (v / h) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_fn hv0.le)
        (hint_fn (bsplineKnot_strictMono.monotone (by omega : (0 : Fin 5) ≤ 4)))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hint_fn (by linarith [bsplineKnot_strictMono.monotone (by omega : (0 : Fin 5) ≤ 4)] : eA ≤ bsplineKnot 4))
        (hint_fn hv4.le)
      linarith [hL0, hR0]
    rw [h04, Fin.sum_univ_four]
    have h01 := bsplineKnot_strictMono.monotone (by omega : (0 : Fin 5) ≤ 1)
    have h12 := bsplineKnot_strictMono.monotone (by omega : (1 : Fin 5) ≤ 2)
    have h23 := bsplineKnot_strictMono.monotone (by omega : (2 : Fin 5) ≤ 3)
    have h34 := bsplineKnot_strictMono.monotone (by omega : (3 : Fin 5) ≤ 4)
    have a1 := intervalIntegral.integral_add_adjacent_intervals (hint_fn h01) (hint_fn h12)
    have a2 := intervalIntegral.integral_add_adjacent_intervals (hint_fn (h01.trans h12)) (hint_fn h23)
    have a3 := intervalIntegral.integral_add_adjacent_intervals (hint_fn ((h01.trans h12).trans h23)) (hint_fn h34)
    have hc2 : Fin.castSucc (2 : Fin 4) = (2 : Fin 5) := rfl
    have hs2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl
    have hc3 : Fin.castSucc (3 : Fin 4) = (3 : Fin 5) := rfl
    have hs3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two, hc2, hs2, hc3, hs3]
    linarith
  rw [hsplit_e]
  have h1 : ∀ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), phiD2 v * kDeriv (v / h) =
      h * (phiD2 (bsplineKnot j.succ) * kCore (bsplineKnot j.succ / h) -
        phiD2 (bsplineKnot j.castSucc) * kCore (bsplineKnot j.castSucc / h)) -
      h * ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), phiD3Seg j v * kCore (v / h) :=
    fun j => knot_subinterval_IBP1 j hX hd
  simp_rw [h1]
  have hphi_0 : phiD2 (bsplineKnot 0) = 0 := phiD2_eq_zero_of_outside (Or.inl (by rw [bsplineKnot_zero]))
  have hphi_4 : phiD2 (bsplineKnot 4) = 0 := phiD2_eq_zero_of_outside (Or.inr (by rw [bsplineKnot_four]))
  have hbd_cancel : ∑ j : Fin 4, h * (phiD2 (bsplineKnot j.succ) * kCore (bsplineKnot j.succ / h) -
      phiD2 (bsplineKnot j.castSucc) * kCore (bsplineKnot j.castSucc / h)) = 0 := by
    rw [Fin.sum_univ_four]
    change h * (phiD2 (bsplineKnot 1) * kCore (bsplineKnot 1 / h) - phiD2 (bsplineKnot 0) * kCore (bsplineKnot 0 / h)) +
      h * (phiD2 (bsplineKnot 2) * kCore (bsplineKnot 2 / h) - phiD2 (bsplineKnot 1) * kCore (bsplineKnot 1 / h)) +
      h * (phiD2 (bsplineKnot 3) * kCore (bsplineKnot 3 / h) - phiD2 (bsplineKnot 2) * kCore (bsplineKnot 2 / h)) +
      h * (phiD2 (bsplineKnot 4) * kCore (bsplineKnot 4 / h) - phiD2 (bsplineKnot 3) * kCore (bsplineKnot 3 / h)) = 0
    rw [hphi_0, hphi_4]; ring
  rw [Finset.sum_sub_distrib, hbd_cancel, zero_sub]
  -- Replace kCore with gCore = kCore - 1/12 since ∫ phiD3Seg = phiD2(b) - phiD2(a) telescopes to 0
  have hcenter : ∀ j : Fin 4,
      ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), phiD3Seg j v * kCore (v / h) =
        (∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), phiD3Seg j v * gCore (v / h)) +
        (1 / 12 : ℝ) * (phiD2 (bsplineKnot j.succ) - phiD2 (bsplineKnot j.castSucc)) := by
    intro j
    have hab : bsplineKnot j.castSucc ≤ bsplineKnot j.succ := bsplineKnot_strictMono.monotone (by simp [Fin.le_def])
    have hi_seg : IntervalIntegrable (phiD3Seg j) volume (bsplineKnot j.castSucc) (bsplineKnot j.succ) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]; exact phiD3Seg_continuousOn j
    have hi_g : IntervalIntegrable (fun v : ℝ => phiD3Seg j v * gCore (v / h)) volume (bsplineKnot j.castSucc) (bsplineKnot j.succ) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
      exact (phiD3Seg_continuousOn j).mul ((kCore_continuous.comp (continuous_id.div_const h)).sub continuous_const).continuousOn
    have hftc_phi : ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), phiD3Seg j v =
        phiD2 (bsplineKnot j.succ) - phiD2 (bsplineKnot j.castSucc) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab phiD2_continuous.continuousOn
        (fun v hv => by rw [phiD3Seg_eq_phiD3Reg_on_Ioo j hv]; exact phiD2_hasDerivAt_on_knot_Ioo j hv) hi_seg
    have hrew : (fun v : ℝ => phiD3Seg j v * kCore (v / h)) =
        fun v => phiD3Seg j v * gCore (v / h) + (1 / 12 : ℝ) * phiD3Seg j v := by
      ext v; unfold gCore; ring
    rw [hrew, intervalIntegral.integral_add hi_g (hi_seg.const_mul _), intervalIntegral.integral_const_mul, hftc_phi]
  have hmean_cancel : ∑ j : Fin 4, h * ((1 / 12 : ℝ) * (phiD2 (bsplineKnot j.succ) - phiD2 (bsplineKnot j.castSucc))) = 0 := by
    rw [Fin.sum_univ_four]
    change h * ((1 / 12) * (phiD2 (bsplineKnot 1) - phiD2 (bsplineKnot 0))) +
      h * ((1 / 12) * (phiD2 (bsplineKnot 2) - phiD2 (bsplineKnot 1))) +
      h * ((1 / 12) * (phiD2 (bsplineKnot 3) - phiD2 (bsplineKnot 2))) +
      h * ((1 / 12) * (phiD2 (bsplineKnot 4) - phiD2 (bsplineKnot 3))) = 0
    rw [hphi_0, hphi_4]; ring
  simp_rw [hcenter, mul_add]
  rw [Finset.sum_add_distrib, hmean_cancel, add_zero]
  have h2 : ∀ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), phiD3Seg j v * gCore (v / h) =
      h * (phiD3Seg j (bsplineKnot j.succ) * primP (bsplineKnot j.succ / h) -
        phiD3Seg j (bsplineKnot j.castSucc) * primP (bsplineKnot j.castSucc / h)) -
      h * ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), wD2Seg j v * primP (v / h) :=
    fun j => knot_subinterval_IBP2 j hX hd
  simp_rw [h2, hdiv]
  have hj0 := bspline_jump_match 0
  have hj1 := bspline_jump_match 1
  have hj2 := bspline_jump_match 2
  have hj3 := bspline_jump_match 3
  have hj4 := bspline_jump_match 4
  rw [Fin.sum_univ_four, Fin.sum_univ_five, Fin.sum_univ_four]
  simp only [Fin.isValue] at hj0 hj1 hj2 hj3 hj4
  change -(h * (h * (phiD3Seg 0 (bsplineKnot 1) * primP (bsplineKnot 1 * X / d) -
              phiD3Seg 0 (bsplineKnot 0) * primP (bsplineKnot 0 * X / d)) -
          h * ∫ v in bsplineKnot 0..bsplineKnot 1, wD2Seg 0 v * primP (v * X / d)) +
      h * (h * (phiD3Seg 1 (bsplineKnot 2) * primP (bsplineKnot 2 * X / d) -
              phiD3Seg 1 (bsplineKnot 1) * primP (bsplineKnot 1 * X / d)) -
          h * ∫ v in bsplineKnot 1..bsplineKnot 2, wD2Seg 1 v * primP (v * X / d)) +
      h * (h * (phiD3Seg 2 (bsplineKnot 3) * primP (bsplineKnot 3 * X / d) -
              phiD3Seg 2 (bsplineKnot 2) * primP (bsplineKnot 2 * X / d)) -
          h * ∫ v in bsplineKnot 2..bsplineKnot 3, wD2Seg 2 v * primP (v * X / d)) +
      h * (h * (phiD3Seg 3 (bsplineKnot 4) * primP (bsplineKnot 4 * X / d) -
              phiD3Seg 3 (bsplineKnot 3) * primP (bsplineKnot 3 * X / d)) -
          h * ∫ v in bsplineKnot 3..bsplineKnot 4, wD2Seg 3 v * primP (v * X / d))) = _
  rw [← hj0, ← hj1, ← hj2, ← hj3, ← hj4]
  have hc0 : Fin.castSucc (0 : Fin 4) = (0 : Fin 5) := rfl
  have hs0 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := rfl
  have hc1 : Fin.castSucc (1 : Fin 4) = (1 : Fin 5) := rfl
  have hs1 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := rfl
  have hc2 : Fin.castSucc (2 : Fin 4) = (2 : Fin 5) := rfl
  have hs2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl
  have hc3 : Fin.castSucc (3 : Fin 4) = (3 : Fin 5) := rfl
  have hs3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl
  simp only [hc0, hs0, hc1, hs1, hc2, hs2, hc3, hs3]
  dsimp only [h]
  ring

/-- Analytic total-variation bound:
`∑_{j : Fin 4} ∫_{v_j}^{v_{j+1}} |w''_reg(v)| dv + ∑_{j : Fin 5} |Δw'(v_j)| ≤ 48 * analyticCw`. -/
theorem tv_wSmoothC_d1_le :
    (∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |wD2Seg j v|) +
      (∑ j : Fin 5, |bsplineJump j|) ≤ 48 * analyticCw := by
  have hd : 0 < delta := delta_pos
  have ha : 0 < aStar := aStar_pos
  have hB0 : 0 < eB := by unfold eB; norm_num
  -- Jump sum bound: ∑_{j : Fin 5} |Δw'(v_j)| ≤ δ⁻⁴ / a_*³
  have hjump_bd : ∑ j : Fin 5, |bsplineJump j| ≤ delta⁻¹ ^ 4 / aStar ^ 3 := by
    have hterm : ∀ j : Fin 5, |bsplineJump j| ≤ (Nat.choose 4 j.val : ℝ) / ((2 * delta) ^ 4 * aStar ^ 3) := by
      intro j
      have hv_ge : aStar ≤ bsplineKnot j := by
        rw [← bsplineKnot_zero]; exact bsplineKnot_strictMono.monotone (Fin.zero_le j)
      have hv_pos : 0 < bsplineKnot j := lt_of_lt_of_le ha hv_ge
      unfold bsplineJump
      rw [abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hv_ge 3) (by positivity))
    calc ∑ j : Fin 5, |bsplineJump j|
        ≤ ∑ j : Fin 5, (Nat.choose 4 j.val : ℝ) / ((2 * delta) ^ 4 * aStar ^ 3) := Finset.sum_le_sum fun j _ => hterm j
      _ = (∑ j : Fin 5, (Nat.choose 4 j.val : ℝ)) / ((2 * delta) ^ 4 * aStar ^ 3) := (Finset.sum_div _ _ _).symm
      _ = 16 / ((2 * delta) ^ 4 * aStar ^ 3) := by
          congr 1; rw [Fin.sum_univ_five]; norm_num [Nat.choose]
      _ = delta⁻¹ ^ 4 / aStar ^ 3 := by field_simp [hd.ne', ha.ne']; ring
  -- Change of variables u = log(v/eB) / (2δ) gives ∫ |psiD_k(log(v/eB))| / v dv = (1/(2δ)^k) ∫ |bspline3^(k)(u)| du
  have hL1_cv : ∀ (g : ℝ → ℝ) (j : Fin 4), ContinuousOn g (Set.Icc ((j.val : ℝ) - 2) ((j.val : ℝ) - 1)) →
      ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |g (Real.log (v / eB) / (2 * delta))| / v =
        (2 * delta) * ∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |g u| := by
    intro g j hgc
    have hab : bsplineKnot j.castSucc ≤ bsplineKnot j.succ := bsplineKnot_strictMono.monotone (by simp [Fin.le_def])
    have hu_lo : (j.val : ℝ) - 2 ≤ (j.val : ℝ) - 1 := by linarith
    have hcv := intervalIntegral.integral_comp_mul_add (a := (j.val : ℝ) - 2) (b := (j.val : ℝ) - 1)
      (f := fun y : ℝ => |g (y / (2 * delta))|) (c := 2 * delta) (d := 0)
    -- Direct FTC substitution with y = eB * exp(2δ * u)
    have hsub : ∀ v ∈ Set.Icc (bsplineKnot j.castSucc) (bsplineKnot j.succ),
        HasDerivAt (fun x : ℝ => Real.log (x / eB) / (2 * delta)) (1 / (2 * delta * v)) v := by
      intro v hv
      have hvp : 0 < v := lt_of_lt_of_le (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hv.1
      exact ((hasDerivAt_log_div_eB hvp).div_const (2 * delta)).congr_deriv (by field_simp [hd.ne', hvp.ne'])
    have hmul := intervalIntegral.integral_comp_mul_deriv'
      (f := fun u : ℝ => eB * Real.exp (2 * delta * u))
      (f' := fun u : ℝ => 2 * delta * (eB * Real.exp (2 * delta * u)))
      (g := fun v : ℝ => |g (Real.log (v / eB) / (2 * delta))| / v)
      (a := (j.val : ℝ) - 2) (b := (j.val : ℝ) - 1)
      (fun u _ => by
        have hd1 : HasDerivAt (fun t : ℝ => 2 * delta * t) (2 * delta) u := by simpa using (hasDerivAt_id u).const_mul (2 * delta)
        exact ((hd1.exp).const_mul eB).congr_deriv (by ring))
      (by fun_prop)
      (by
        intro v hv
        have hpos : 0 < v := by
          rcases hv with ⟨u, hu, rfl⟩; positivity
        have hcont_g : ContinuousWithinAt (fun x : ℝ => |g (Real.log (x / eB) / (2 * delta))|)
            ((fun u => eB * Real.exp (2 * delta * u)) '' Set.uIcc ((j.val : ℝ) - 2) ((j.val : ℝ) - 1)) v := by
          rcases hv with ⟨u, hu, rfl⟩
          rw [Set.uIcc_of_le hu_lo] at hu
          have hmem : Real.log ((eB * Real.exp (2 * delta * u)) / eB) / (2 * delta) = u := by
            rw [mul_div_cancel_left₀ _ hB0.ne', Real.log_exp]; field_simp [hd.ne']
          have himg : Set.MapsTo (fun x : ℝ => Real.log (x / eB) / (2 * delta))
              ((fun u => eB * Real.exp (2 * delta * u)) '' Set.uIcc ((j.val : ℝ) - 2) ((j.val : ℝ) - 1))
              (Set.Icc ((j.val : ℝ) - 2) ((j.val : ℝ) - 1)) := by
            rintro _ ⟨t, ht, rfl⟩
            rw [Set.uIcc_of_le hu_lo] at ht
            change Real.log ((eB * Real.exp (2 * delta * t)) / eB) / (2 * delta) ∈ _
            rw [mul_div_cancel_left₀ _ hB0.ne', Real.log_exp]
            rwa [show 2 * delta * t / (2 * delta) = t by field_simp [hd.ne']]
          have hlogc : ContinuousAt (fun x : ℝ => Real.log (x / eB) / (2 * delta)) (eB * Real.exp (2 * delta * u)) :=
            ((Real.continuousAt_log (div_ne_zero (by positivity) hB0.ne')).comp
              (f := fun x : ℝ => x / eB) (continuousAt_id.div_const eB)).div_const (2 * delta)
          have hg_c : ContinuousWithinAt g (Set.Icc ((j.val : ℝ) - 2) ((j.val : ℝ) - 1))
              ((fun x : ℝ => Real.log (x / eB) / (2 * delta)) (eB * Real.exp (2 * delta * u))) := by
            rw [show (fun x : ℝ => Real.log (x / eB) / (2 * delta)) (eB * Real.exp (2 * delta * u)) = u from hmem]
            exact hgc u hu
          exact (ContinuousWithinAt.comp (f := fun x : ℝ => Real.log (x / eB) / (2 * delta)) (g := g)
            hg_c hlogc.continuousWithinAt himg).abs
        exact hcont_g.div continuousWithinAt_id hpos.ne')
    have hfa : eB * Real.exp (2 * delta * ((j.val : ℝ) - 2)) = bsplineKnot j.castSucc := by
      unfold bsplineKnot; congr 2; simp [Fin.val_castSucc]; ring
    have hfb : eB * Real.exp (2 * delta * ((j.val : ℝ) - 1)) = bsplineKnot j.succ := by
      unfold bsplineKnot; congr 2; simp [Fin.val_succ]; ring
    rw [hfa, hfb] at hmul
    rw [← hmul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hlog : Real.log ((eB * Real.exp (2 * delta * u)) / eB) / (2 * delta) = u := by
      rw [mul_div_cancel_left₀ _ hB0.ne', Real.log_exp]; field_simp [hd.ne']
    have hpos : eB * Real.exp (2 * delta * u) ≠ 0 := by positivity
    simp only [Function.comp_apply]
    rw [hlog]; field_simp [hpos]
  -- Pointwise triangle bound on each segment using 1/v^4 ≤ (1/a_*^3) * (1/v)
  have hseg_bd : ∀ j : Fin 4,
      ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |wD2Seg j v| ≤
        (1 / aStar ^ 3) * (6 * (2 * delta) * (∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |d3Const j| / (2 * delta) ^ 4) +
          11 * (2 * delta) * (∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |bspline3_d2 u| / (2 * delta) ^ 3) +
          6 * (2 * delta) * (∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |bspline3_d1 u| / (2 * delta) ^ 2)) := by
    intro j
    have hab : bsplineKnot j.castSucc ≤ bsplineKnot j.succ := bsplineKnot_strictMono.monotone (by simp [Fin.le_def])
    have hpt : ∀ v ∈ Set.Icc (bsplineKnot j.castSucc) (bsplineKnot j.succ),
        |wD2Seg j v| ≤ (1 / aStar ^ 3) *
          (6 * (|d3Const j| / (2 * delta) ^ 4 / v) +
           11 * (|bspline3_d2 (Real.log (v / eB) / (2 * delta))| / (2 * delta) ^ 3 / v) +
           6 * (|bspline3_d1 (Real.log (v / eB) / (2 * delta))| / (2 * delta) ^ 2 / v)) := by
      intro v hv
      have hv_ge : aStar ≤ v := le_trans (by rw [← bsplineKnot_zero]; exact bsplineKnot_strictMono.monotone (Fin.zero_le j.castSucc)) hv.1
      have hv_pos : 0 < v := lt_of_lt_of_le ha hv_ge
      unfold wD2Seg psiD1 psiD2
      rw [abs_div, abs_of_pos (pow_pos hv_pos 4)]
      have hnum : |-6 * (d3Const j / (2 * delta) ^ 4) +
            11 * (bspline3_d2 (Real.log (v / eB) / (2 * delta)) / (2 * delta) ^ 3) -
            6 * (bspline3_d1 (Real.log (v / eB) / (2 * delta)) / (2 * delta) ^ 2)| ≤
          6 * (|d3Const j| / (2 * delta) ^ 4) +
          11 * (|bspline3_d2 (Real.log (v / eB) / (2 * delta))| / (2 * delta) ^ 3) +
          6 * (|bspline3_d1 (Real.log (v / eB) / (2 * delta))| / (2 * delta) ^ 2) := by
        have t1 := abs_sub (-6 * (d3Const j / (2 * delta) ^ 4) +
          11 * (bspline3_d2 (Real.log (v / eB) / (2 * delta)) / (2 * delta) ^ 3))
          (6 * (bspline3_d1 (Real.log (v / eB) / (2 * delta)) / (2 * delta) ^ 2))
        have t2 := abs_add_le (-6 * (d3Const j / (2 * delta) ^ 4))
          (11 * (bspline3_d2 (Real.log (v / eB) / (2 * delta)) / (2 * delta) ^ 3))
        simp only [abs_mul, abs_neg, abs_div, abs_of_pos (by positivity : 0 < (2 * delta) ^ 4),
          abs_of_pos (by positivity : 0 < (2 * delta) ^ 3),
          abs_of_pos (by positivity : 0 < (2 * delta) ^ 2),
          show |(6 : ℝ)| = 6 by norm_num, show |(11 : ℝ)| = 11 by norm_num] at t1 t2
        linarith
      have hinv : 1 / v ^ 4 ≤ (1 / aStar ^ 3) * (1 / v) := by
        rw [show (1 / aStar ^ 3) * (1 / v) = 1 / (aStar ^ 3 * v) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (by positivity)
          (by calc aStar ^ 3 * v ≤ v ^ 3 * v := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hv_ge 3) hv_pos.le
              _ = v ^ 4 := by ring)
      calc _ ≤ (6 * (|d3Const j| / (2 * delta) ^ 4) +
              11 * (|bspline3_d2 (Real.log (v / eB) / (2 * delta))| / (2 * delta) ^ 3) +
              6 * (|bspline3_d1 (Real.log (v / eB) / (2 * delta))| / (2 * delta) ^ 2)) * (1 / v ^ 4) := by
            rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_right hnum (by positivity)
        _ ≤ (6 * (|d3Const j| / (2 * delta) ^ 4) +
              11 * (|bspline3_d2 (Real.log (v / eB) / (2 * delta))| / (2 * delta) ^ 3) +
              6 * (|bspline3_d1 (Real.log (v / eB) / (2 * delta))| / (2 * delta) ^ 2)) * ((1 / aStar ^ 3) * (1 / v)) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = _ := by ring
    have hc_log : ∀ v ∈ Set.Icc (bsplineKnot j.castSucc) (bsplineKnot j.succ), ContinuousAt (fun x : ℝ => Real.log (x / eB) / (2 * delta)) v :=
      fun v hv =>
        have hvp : 0 < v := lt_of_lt_of_le (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hv.1
        ((Real.continuousAt_log (div_ne_zero hvp.ne' hB0.ne')).comp
          (f := fun x : ℝ => x / eB) (continuousAt_id.div_const eB)).div_const (2 * delta)
    have hint_c : ∀ (g : ℝ → ℝ), Continuous g →
        IntervalIntegrable (fun v : ℝ => |g (Real.log (v / eB) / (2 * delta))| / v) volume (bsplineKnot j.castSucc) (bsplineKnot j.succ) := by
      intro g hg
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]; intro v hv
      have hvp : 0 < v := lt_of_lt_of_le (lt_trans (by unfold eA; norm_num) (bsplineKnot_in_A11 j.castSucc).1) hv.1
      exact ((hg.continuousAt.comp (hc_log v hv)).abs.div continuousAt_id hvp.ne').continuousWithinAt
    have hi_lhs : IntervalIntegrable (fun v => |wD2Seg j v|) volume (bsplineKnot j.castSucc) (bsplineKnot j.succ) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]; exact (wD2Seg_continuousOn j).abs
    have hi3 := (hint_c (fun _ => d3Const j / (2 * delta) ^ 4) continuous_const).const_mul 6
    have hi2 := (hint_c (fun u => bspline3_d2 u / (2 * delta) ^ 3) (bspline3_d2_continuous.div_const _)).const_mul 11
    have hi1 := (hint_c (fun u => bspline3_d1 u / (2 * delta) ^ 2) (bspline3_d1_continuous.div_const _)).const_mul 6
    have hmono := intervalIntegral.integral_mono_on hab hi_lhs (((hi3.add hi2).add hi1).const_mul (1 / aStar ^ 3)) fun v hv => by
      simpa only [abs_div, abs_of_pos (by positivity : 0 < (2 * delta) ^ 4),
        abs_of_pos (by positivity : 0 < (2 * delta) ^ 3),
        abs_of_pos (by positivity : 0 < (2 * delta) ^ 2)] using hpt v hv
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi3.add hi2) hi1,
      intervalIntegral.integral_add hi3 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
    have h3eq := hL1_cv (fun _ => d3Const j / (2 * delta) ^ 4) j continuousOn_const
    have h2eq := hL1_cv (fun u => bspline3_d2 u / (2 * delta) ^ 3) j (bspline3_d2_continuous.div_const _).continuousOn
    have h1eq := hL1_cv (fun u => bspline3_d1 u / (2 * delta) ^ 2) j (bspline3_d1_continuous.div_const _).continuousOn
    rw [h3eq, h2eq, h1eq] at hmono
    simp only [abs_div, abs_of_pos (by positivity : 0 < (2 * delta) ^ 4),
      abs_of_pos (by positivity : 0 < (2 * delta) ^ 3),
      abs_of_pos (by positivity : 0 < (2 * delta) ^ 2)] at hmono
    linarith
  -- Compute exact L1 norms of bspline3^(3), bspline3^(2), bspline3^(1) on [-2, 2]: 8, 8/3 ≤ 4, 4/3 ≤ 2
  have hL1_d3 : ∑ j : Fin 4, ∫ _u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |d3Const j| = 8 := by
    rw [Fin.sum_univ_four]; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, d3Const]
    norm_num [intervalIntegral.integral_const]
  have hL1_d2 : ∑ j : Fin 4, ∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |bspline3_d2 u| ≤ 4 := by
    have h2_int : ∀ a b : ℝ, IntervalIntegrable (fun u => |bspline3_d2 u|) volume a b := fun a b =>
      bspline3_d2_continuous.abs.intervalIntegrable a b
    have hint_lin : ∀ a b m c : ℝ, ∫ u in a..b, (m * u + c) = (m * b ^ 2 / 2 + c * b) - (m * a ^ 2 / 2 + c * a) :=
      fun a b m c => intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u => m * u ^ 2 / 2 + c * u) (a := a) (b := b)
        (fun u _ => ((((hasDerivAt_pow 2 u).const_mul m).div_const 2).add ((hasDerivAt_id u).const_mul c)).congr_deriv (by ring))
        ((by fun_prop : Continuous fun u : ℝ => m * u + c).intervalIntegrable _ _)
    have hlin_abs : ∀ a b m c : ℝ, a ≤ b →
        (∀ u ∈ Set.Icc a b, |bspline3_d2 u| = m * u + c) →
        ∫ u in a..b, |bspline3_d2 u| = (m * b ^ 2 / 2 + c * b) - (m * a ^ 2 / 2 + c * a) := by
      intro a b m c hab heq
      rw [intervalIntegral.integral_congr (g := fun u => m * u + c) fun u hu => by
        rw [Set.uIcc_of_le hab] at hu; exact heq u hu]
      exact hint_lin a b m c
    have h01 : ∫ u in (-2 : ℝ)..(-1), |bspline3_d2 u| = 1 / 2 := by
      rw [hlin_abs (-2) (-1) 1 2 (by norm_num) fun u hu => by
        rw [bspline3_d2_eq_seg1 hu.1 (by linarith [hu.2]), abs_of_nonneg (by linarith [hu.1])]; ring]; norm_num
    have h12a : ∫ u in (-1 : ℝ)..(-2 / 3), |bspline3_d2 u| = 1 / 6 := by
      rw [hlin_abs (-1) (-2 / 3) (-3) (-2) (by norm_num) fun u hu => by
        rw [bspline3_d2_eq_seg2 hu.1 (by linarith [hu.2]), abs_of_nonneg (by linarith [hu.2])]; ring]; norm_num
    have h12b : ∫ u in (-2 / 3 : ℝ)..0, |bspline3_d2 u| = 2 / 3 := by
      rw [hlin_abs (-2 / 3) 0 3 2 (by norm_num) fun u hu => by
        rw [bspline3_d2_eq_seg2 (by linarith [hu.1]) hu.2, abs_of_nonpos (by linarith [hu.1])]; ring]; norm_num
    have h12 : ∫ u in (-1 : ℝ)..0, |bspline3_d2 u| = 5 / 6 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (h2_int (-1) (-2 / 3)) (h2_int (-2 / 3) 0), h12a, h12b]; norm_num
    have h23a : ∫ u in (0 : ℝ)..(2 / 3), |bspline3_d2 u| = 2 / 3 := by
      rw [hlin_abs 0 (2 / 3) (-3) 2 (by norm_num) fun u hu => by
        rw [bspline3_d2_eq_seg3 hu.1 (by linarith [hu.2]), abs_of_nonpos (by linarith [hu.2])]; ring]; norm_num
    have h23b : ∫ u in (2 / 3 : ℝ)..1, |bspline3_d2 u| = 1 / 6 := by
      rw [hlin_abs (2 / 3) 1 3 (-2) (by norm_num) fun u hu => by
        rw [bspline3_d2_eq_seg3 (by linarith [hu.1]) hu.2, abs_of_nonneg (by linarith [hu.1])]; ring]; norm_num
    have h23 : ∫ u in (0 : ℝ)..1, |bspline3_d2 u| = 5 / 6 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (h2_int 0 (2 / 3)) (h2_int (2 / 3) 1), h23a, h23b]; norm_num
    have h34 : ∫ u in (1 : ℝ)..2, |bspline3_d2 u| = 1 / 2 := by
      rw [hlin_abs 1 2 (-1) 2 (by norm_num) fun u hu => by
        rw [bspline3_d2_eq_seg4 hu.1 hu.2, abs_of_nonneg (by linarith [hu.2])]; ring]; norm_num
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num [h01, h12, h23, h34]
  have hL1_d1 : ∑ j : Fin 4, ∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |bspline3_d1 u| ≤ 2 := by
    have h1_int : ∀ a b : ℝ, IntervalIntegrable (fun u => |bspline3_d1 u|) volume a b := fun a b =>
      bspline3_d1_continuous.abs.intervalIntegrable a b
    have hnn : ∀ u ∈ Set.Icc (-2 : ℝ) 0, 0 ≤ bspline3_d1 u := by
      intro u hu; unfold bspline3_d1
      split_ifs <;> nlinarith [hu.1, hu.2]
    have hnp : ∀ u ∈ Set.Icc (0 : ℝ) 2, bspline3_d1 u ≤ 0 := by
      intro u hu; unfold bspline3_d1
      split_ifs <;> nlinarith [hu.1, hu.2]
    have hL : ∫ u in (-2 : ℝ)..0, |bspline3_d1 u| = 2 / 3 := by
      rw [intervalIntegral.integral_congr (g := bspline3_d1) fun u hu => by
        rw [Set.uIcc_of_le (by norm_num : (-2 : ℝ) ≤ 0)] at hu; exact abs_of_nonneg (hnn u hu)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := bspline3) (a := -2) (b := 0)
        (fun u _ => bspline3_hasDerivAt u) (bspline3_d1_continuous.intervalIntegrable _ _)
      rw [hftc]; norm_num [bspline3]
    have hR : ∫ u in (0 : ℝ)..2, |bspline3_d1 u| = 2 / 3 := by
      rw [intervalIntegral.integral_congr (g := fun u => -bspline3_d1 u) fun u hu => by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at hu; exact abs_of_nonpos (hnp u hu)]
      rw [intervalIntegral.integral_neg]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := bspline3) (a := 0) (b := 2)
        (fun u _ => bspline3_hasDerivAt u) (bspline3_d1_continuous.intervalIntegrable _ _)
      rw [hftc]; norm_num [bspline3]
    have haL := intervalIntegral.integral_add_adjacent_intervals (h1_int (-2) (-1)) (h1_int (-1) 0)
    have haR := intervalIntegral.integral_add_adjacent_intervals (h1_int 0 1) (h1_int 1 2)
    rw [Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue]
    norm_num
    linarith [haL, haR, hL, hR]
  have hreg_bd : ∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |wD2Seg j v| ≤
      (6 * delta⁻¹ ^ 3 + 11 * delta⁻¹ ^ 2 + 6 * delta⁻¹) / aStar ^ 3 := by
    calc ∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |wD2Seg j v|
        ≤ ∑ j : Fin 4, (1 / aStar ^ 3) *
            (6 * (2 * delta) * (∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |d3Const j| / (2 * delta) ^ 4) +
             11 * (2 * delta) * (∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |bspline3_d2 u| / (2 * delta) ^ 3) +
             6 * (2 * delta) * (∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |bspline3_d1 u| / (2 * delta) ^ 2)) :=
          Finset.sum_le_sum fun j _ => hseg_bd j
      _ = (1 / aStar ^ 3) *
            (6 / (2 * delta) ^ 3 * (∑ j : Fin 4, ∫ _u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |d3Const j|) +
             11 / (2 * delta) ^ 2 * (∑ j : Fin 4, ∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |bspline3_d2 u|) +
             6 / (2 * delta) * (∑ j : Fin 4, ∫ u in ((j.val : ℝ) - 2)..((j.val : ℝ) - 1), |bspline3_d1 u|)) := by
          simp_rw [intervalIntegral.integral_div]
          rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
          congr 1; simp_rw [Finset.mul_sum]; congr 1
          · congr 1 <;> (refine Finset.sum_congr rfl fun j _ => by field_simp [hd.ne'])
          · refine Finset.sum_congr rfl fun j _ => by field_simp [hd.ne']
      _ ≤ (1 / aStar ^ 3) *
            (6 / (2 * delta) ^ 3 * 8 + 11 / (2 * delta) ^ 2 * 4 + 6 / (2 * delta) * 2) := by
          rw [hL1_d3]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have t2 := mul_le_mul_of_nonneg_left hL1_d2 (by positivity : 0 ≤ 11 / (2 * delta) ^ 2)
          have t1 := mul_le_mul_of_nonneg_left hL1_d1 (by positivity : 0 ≤ 6 / (2 * delta))
          linarith
      _ = (6 * delta⁻¹ ^ 3 + 11 * delta⁻¹ ^ 2 + 6 * delta⁻¹) / aStar ^ 3 := by
          field_simp [hd.ne', ha.ne']; ring
  unfold analyticCw
  have : 48 * ((delta⁻¹ ^ 4 + 6 * delta⁻¹ ^ 3 + 11 * delta⁻¹ ^ 2 + 6 * delta⁻¹) / (48 * aStar ^ 3)) =
      (6 * delta⁻¹ ^ 3 + 11 * delta⁻¹ ^ 2 + 6 * delta⁻¹) / aStar ^ 3 + delta⁻¹ ^ 4 / aStar ^ 3 := by
    field_simp [ha.ne']; ring
  linarith [hreg_bd, hjump_bd]

/-- **Unconditional channel bound for the concrete cubic B-spline window (ZERO `hIBP`!):**
`|I_d(X)| ≤ analyticCw * (d / X)²` for all `X > 0` and `d ≥ 1`. -/
theorem abs_channel_integral_bspline_le_sq {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    |∫ v in eA..eC, phiD2 v * kDeriv (v * X / (d : ℝ))| ≤ analyticCw * ((d : ℝ) / X) ^ 2 := by
  rw [channel_integral_eq_stieltjes_bspline hX hd, abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hseg : ∀ j : Fin 4,
      |∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), wD2Seg j v * primP (v * X / (d : ℝ))| ≤
        (1 / 48 : ℝ) * ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |wD2Seg j v| := by
    intro j
    have hab : bsplineKnot j.castSucc ≤ bsplineKnot j.succ := bsplineKnot_strictMono.monotone (by simp [Fin.le_def])
    have hi_abs : IntervalIntegrable (fun v => |wD2Seg j v * primP (v * X / (d : ℝ))|) volume
        (bsplineKnot j.castSucc) (bsplineKnot j.succ) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
      exact ((wD2Seg_continuousOn j).mul (primP_continuous.comp ((continuous_id.mul continuous_const).div_const _)).continuousOn).abs
    have hi_w : IntervalIntegrable (fun v => |wD2Seg j v|) volume (bsplineKnot j.castSucc) (bsplineKnot j.succ) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]; exact (wD2Seg_continuousOn j).abs
    calc _ ≤ ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |wD2Seg j v * primP (v * X / (d : ℝ))| :=
            intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), (1 / 48 : ℝ) * |wD2Seg j v| :=
            intervalIntegral.integral_mono_on hab hi_abs (hi_w.const_mul _) fun v _ => by
              rw [abs_mul]; nlinarith [abs_primP_le_1_48 (v * X / (d : ℝ)), abs_nonneg (wD2Seg j v)]
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hsum : |(∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ),
          wD2Seg j v * primP (v * X / (d : ℝ))) +
        ∑ j : Fin 5, bsplineJump j * primP (bsplineKnot j * X / (d : ℝ))| ≤ analyticCw := by
    calc _ ≤ |∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ),
            wD2Seg j v * primP (v * X / (d : ℝ))| +
          |∑ j : Fin 5, bsplineJump j * primP (bsplineKnot j * X / (d : ℝ))| := abs_add_le _ _
      _ ≤ (∑ j : Fin 4, |∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ),
            wD2Seg j v * primP (v * X / (d : ℝ))|) +
          (∑ j : Fin 5, |bsplineJump j * primP (bsplineKnot j * X / (d : ℝ))|) :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (1 / 48 : ℝ) * (∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |wD2Seg j v|) +
          (1 / 48 : ℝ) * (∑ j : Fin 5, |bsplineJump j|) := by
          refine add_le_add ?_ ?_
          · rw [Finset.mul_sum]; exact Finset.sum_le_sum fun j _ => hseg j
          · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul]; nlinarith [abs_primP_le_1_48 (bsplineKnot j * X / (d : ℝ)), abs_nonneg (bsplineJump j)]
      _ ≤ (1 / 48 : ℝ) * (48 * analyticCw) := by linarith [tv_wSmoothC_d1_le]
      _ = analyticCw := by ring
  calc ((d : ℝ) / X) ^ 2 * _ ≤ ((d : ℝ) / X) ^ 2 * analyticCw := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = analyticCw * ((d : ℝ) / X) ^ 2 := by ring

/-- **Priorität 2 — Unconditional `Y = ⌊X^{5/6}⌋₊` closure for the concrete cubic B-spline (ZERO `hIBP`!):**
`|∑_{1 ≤ d ≤ ⌊X^{5/6}⌋₊} μ(d) I_d(X)| ≤ analyticCw * √X` for every `X ≥ 1`. -/
theorem small_divisor_bspline_closure_5_6 {X : ℝ} (hX : 1 ≤ X) :
    |∑ d ∈ Finset.Icc 1 ⌊X ^ (5 / 6 : ℝ)⌋₊, (ArithmeticFunction.moebius d : ℝ) *
      ∫ v in eA..eC, phiD2 v * kDeriv (v * X / (d : ℝ))| ≤ analyticCw * Real.sqrt X :=
  small_divisor_closure_5_6 hX analyticCw_pos.le fun _ hd =>
    abs_channel_integral_bspline_le_sq (lt_of_lt_of_le zero_lt_one hX) (Finset.mem_Icc.mp hd).1

/-! ### Section 4 (Alternative Poisson Control): Exact cubic Fourier decay & Poisson bound -/

/-- Exact 3-fold piecewise IBP Fourier decay for `phiD1`:
`‖∫_{eA}^{eC} phiD1(v) e^{-2π i ξ v} dv‖ ≤ (48 * analyticCw) / (2π |ξ|)³` for all `ξ ≠ 0`. -/
theorem bspline_fourier_cubic_decay {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ v : ℝ, Complex.exp (-(2 * Real.pi * ξ * v : ℝ) * Complex.I) * (phiD1 v : ℂ)‖ ≤
      (48 * analyticCw) / (2 * Real.pi * |ξ|) ^ 3 := by
  set ω : ℂ := -(2 * Real.pi * ξ : ℝ) * Complex.I
  have hω_ne : ω ≠ 0 := by
    dsimp [ω]; exact mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast (mul_ne_zero (by positivity : (2 * Real.pi : ℝ) ≠ 0) hξ))) Complex.I_ne_zero
  have hω_norm : ‖ω‖ = 2 * Real.pi * |ξ| := by
    dsimp [ω]; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one,
      abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hexp_d : ∀ (v : ℝ), HasDerivAt (fun t : ℝ => Complex.exp (ω * (t : ℂ)))
      (ω * Complex.exp (ω * (v : ℂ))) v := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => ω * (t : ℂ)) ω v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul ω
    exact h1.cexp.congr_deriv (by ring)
  have hrew : (fun v : ℝ => Complex.exp (-(2 * Real.pi * ξ * v : ℝ) * Complex.I) * (phiD1 v : ℂ)) =
      fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (phiD1 v : ℂ) := by
    ext v; congr 2; dsimp [ω]; push_cast; ring
  rw [hrew]
  -- Reduce ℝ-integral to [v_0, v_4]
  have hred : ∫ v : ℝ, Complex.exp (ω * (v : ℂ)) * (phiD1 v : ℂ) =
      ∫ v in (bsplineKnot 0)..(bsplineKnot 4), Complex.exp (ω * (v : ℂ)) * (phiD1 v : ℂ) := by
    have hle : bsplineKnot 0 ≤ bsplineKnot 4 := bsplineKnot_strictMono.monotone (by omega)
    rw [intervalIntegral.integral_of_le hle,
      MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Icc)]
    symm; exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
      simp only [Set.mem_Icc, not_and_or, not_le] at hv
      rw [phiD1_eq_zero_of_outside (by rcases hv with h | h; exact Or.inl (by rw [← bsplineKnot_zero]; exact h.le); exact Or.inr (by rw [← bsplineKnot_four]; exact h.le))]
      simp
  rw [hred]
  have hphi1_0 : phiD1 (bsplineKnot 0) = 0 := phiD1_eq_zero_of_outside (Or.inl (by rw [bsplineKnot_zero]))
  have hphi1_4 : phiD1 (bsplineKnot 4) = 0 := phiD1_eq_zero_of_outside (Or.inr (by rw [bsplineKnot_four]))
  have hphi2_0 : phiD2 (bsplineKnot 0) = 0 := phiD2_eq_zero_of_outside (Or.inl (by rw [bsplineKnot_zero]))
  have hphi2_4 : phiD2 (bsplineKnot 4) = 0 := phiD2_eq_zero_of_outside (Or.inr (by rw [bsplineKnot_four]))
  have he_cont : Continuous (fun v : ℝ => Complex.exp (ω * (v : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  -- Step 1: IBP on [v_0, v_4]
  have hI1 : ∫ v in (bsplineKnot 0)..(bsplineKnot 4), Complex.exp (ω * (v : ℂ)) * (phiD1 v : ℂ) =
      -(1 / ω) * ∫ v in (bsplineKnot 0)..(bsplineKnot 4), Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ) := by
    have hi1 : IntervalIntegrable (fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (phiD1 v : ℂ)) volume (bsplineKnot 0) (bsplineKnot 4) :=
      (he_cont.mul (Complex.continuous_ofReal.comp phiD1_continuous)).intervalIntegrable (bsplineKnot 0) (bsplineKnot 4)
    have hi2 : IntervalIntegrable (fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ)) volume (bsplineKnot 0) (bsplineKnot 4) :=
      (he_cont.mul (Complex.continuous_ofReal.comp phiD2_continuous)).intervalIntegrable (bsplineKnot 0) (bsplineKnot 4)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (phiD1 v : ℂ))
      (fun v _ => ((hexp_d v).mul (phiD1_hasDerivAt v).ofReal_comp).congr_deriv (by ring))
      ((hi1.const_mul ω).add hi2)
    rw [intervalIntegral.integral_add (hi1.const_mul ω) hi2, intervalIntegral.integral_const_mul,
      hphi1_0, hphi1_4] at hftc
    simp only [Complex.ofReal_zero, mul_zero, sub_self] at hftc
    field_simp [hω_ne]; linear_combination hftc
  -- Step 2: IBP on [v_0, v_4] split into 4 knot intervals
  have hI2 : ∫ v in (bsplineKnot 0)..(bsplineKnot 4), Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ) =
      -(1 / ω) * ∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ),
        Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ) := by
    have hi2 : ∀ {x y : ℝ}, IntervalIntegrable (fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ)) volume x y :=
      fun {x y} => (he_cont.mul (Complex.continuous_ofReal.comp phiD2_continuous)).intervalIntegrable x y
    have h01 := bsplineKnot_strictMono.monotone (by omega : (0 : Fin 5) ≤ 1)
    have h12 := bsplineKnot_strictMono.monotone (by omega : (1 : Fin 5) ≤ 2)
    have h23 := bsplineKnot_strictMono.monotone (by omega : (2 : Fin 5) ≤ 3)
    have h34 := bsplineKnot_strictMono.monotone (by omega : (3 : Fin 5) ≤ 4)
    have hsp : ∫ v in (bsplineKnot 0)..(bsplineKnot 4), Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ) =
        ∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ) := by
      rw [Fin.sum_univ_four]
      have a1 := intervalIntegral.integral_add_adjacent_intervals (@hi2 _ _) (@hi2 _ _) (a := bsplineKnot 0) (b := bsplineKnot 1) (c := bsplineKnot 2)
      have a2 := intervalIntegral.integral_add_adjacent_intervals (@hi2 _ _) (@hi2 _ _) (a := bsplineKnot 0) (b := bsplineKnot 2) (c := bsplineKnot 3)
      have a3 := intervalIntegral.integral_add_adjacent_intervals (@hi2 _ _) (@hi2 _ _) (a := bsplineKnot 0) (b := bsplineKnot 3) (c := bsplineKnot 4)
      have hc2 : Fin.castSucc (2 : Fin 4) = (2 : Fin 5) := rfl
      have hs2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl
      have hc3 : Fin.castSucc (3 : Fin 4) = (3 : Fin 5) := rfl
      have hs3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two, hc2, hs2, hc3, hs3]
      rw [← a3, ← a2, ← a1]
    have hseg2 : ∀ j : Fin 4,
        (ω * ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ)) +
        (∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ)) =
        Complex.exp (ω * (bsplineKnot j.succ : ℂ)) * (phiD2 (bsplineKnot j.succ) : ℂ) -
        Complex.exp (ω * (bsplineKnot j.castSucc : ℂ)) * (phiD2 (bsplineKnot j.castSucc) : ℂ) := by
      intro j
      have hab : bsplineKnot j.castSucc ≤ bsplineKnot j.succ := bsplineKnot_strictMono.monotone (by simp [Fin.le_def])
      have hi3 : IntervalIntegrable (fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ)) volume (bsplineKnot j.castSucc) (bsplineKnot j.succ) := by
        refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
        exact he_cont.continuousOn.mul (Complex.continuous_ofReal.continuousOn.comp (phiD3Seg_continuousOn j) fun _ _ => Set.mem_univ _)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
        (f := fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ))
        (f' := fun v : ℝ => ω * (Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ)) + Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ))
        ((he_cont.mul (Complex.continuous_ofReal.comp phiD2_continuous)).continuousOn)
        (fun v hv => by
          have hd2 : HasDerivAt phiD2 (phiD3Seg j v) v := by
            rw [phiD3Seg_eq_phiD3Reg_on_Ioo j hv]; exact phiD2_hasDerivAt_on_knot_Ioo j hv
          exact ((hexp_d v).mul hd2.ofReal_comp).congr_deriv (by ring))
        ((hi2.const_mul ω).add hi3)
      rw [intervalIntegral.integral_add (hi2.const_mul ω) hi3, intervalIntegral.integral_const_mul] at hftc
      exact hftc
    have hsum2 : ω * (∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ)) +
        ∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ) = 0 := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      have heq2 : ∑ j : Fin 4,
          ((ω * ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD2 v : ℂ)) +
           (∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ))) =
          ∑ j : Fin 4,
            (Complex.exp (ω * (bsplineKnot j.succ : ℂ)) * (phiD2 (bsplineKnot j.succ) : ℂ) -
             Complex.exp (ω * (bsplineKnot j.castSucc : ℂ)) * (phiD2 (bsplineKnot j.castSucc) : ℂ)) :=
        Finset.sum_congr rfl fun j _ => hseg2 j
      rw [heq2, Fin.sum_univ_four]
      have hc2 : Fin.castSucc (2 : Fin 4) = (2 : Fin 5) := rfl
      have hs2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl
      have hc3 : Fin.castSucc (3 : Fin 4) = (3 : Fin 5) := rfl
      have hs3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl
      simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two, hc2, hs2, hc3, hs3]
      rw [hphi2_0, hphi2_4]; simp
    rw [hsp]; field_simp [hω_ne]; linear_combination hsum2
  -- Step 3: Piecewise IBP on each knot interval collecting all 5 jumps
  have hseg3 : ∀ j : Fin 4,
      (ω * ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ)) +
      (∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ)) =
      Complex.exp (ω * (bsplineKnot j.succ : ℂ)) * (phiD3Seg j (bsplineKnot j.succ) : ℂ) -
      Complex.exp (ω * (bsplineKnot j.castSucc : ℂ)) * (phiD3Seg j (bsplineKnot j.castSucc) : ℂ) := by
    intro j
    have hab : bsplineKnot j.castSucc ≤ bsplineKnot j.succ := bsplineKnot_strictMono.monotone (by simp [Fin.le_def])
    have hi3 : IntervalIntegrable (fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ)) volume (bsplineKnot j.castSucc) (bsplineKnot j.succ) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
      exact he_cont.continuousOn.mul (Complex.continuous_ofReal.continuousOn.comp (phiD3Seg_continuousOn j) fun _ _ => Set.mem_univ _)
    have hi4 : IntervalIntegrable (fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ)) volume (bsplineKnot j.castSucc) (bsplineKnot j.succ) := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hab]
      exact he_cont.continuousOn.mul (Complex.continuous_ofReal.continuousOn.comp (wD2Seg_continuousOn j) fun _ _ => Set.mem_univ _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (f := fun v : ℝ => Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ))
      (f' := fun v : ℝ => ω * (Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ)) + Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ))
      (he_cont.continuousOn.mul (Complex.continuous_ofReal.continuousOn.comp (phiD3Seg_continuousOn j) fun _ _ => Set.mem_univ _))
      (fun v hv => by
        have hloc : phiD3Seg j =ᶠ[nhds v] phiD3Reg :=
          Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hv) fun x hx => phiD3Seg_eq_phiD3Reg_on_Ioo j hx
        have hd_s : HasDerivAt (phiD3Seg j) (wD2Seg j v) v := by
          rw [wD2Seg_eq_wD2Reg_on_Ioo j hv]
          exact (phiD3Reg_hasDerivAt_on_knot_Ioo j hv).congr_of_eventuallyEq hloc
        exact ((hexp_d v).mul hd_s.ofReal_comp).congr_deriv (by ring))
      ((hi3.const_mul ω).add hi4)
    rw [intervalIntegral.integral_add (hi3.const_mul ω) hi4, intervalIntegral.integral_const_mul] at hftc
    exact hftc
  have hI3 : ω ^ 3 * ∫ v in (bsplineKnot 0)..(bsplineKnot 4), Complex.exp (ω * (v : ℂ)) * (phiD1 v : ℂ) =
      -(∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ)) -
      ∑ k : Fin 5, Complex.exp (ω * (bsplineKnot k : ℂ)) * (bsplineJump k : ℂ) := by
    rw [hI1, hI2]
    have h12 : ω ^ 3 * (-(1 / ω) * (-(1 / ω) * ∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ),
        Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ))) =
        ω * ∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ) := by
      field_simp [hω_ne]
    rw [h12, Finset.mul_sum]
    have hsum3 : ∑ j : Fin 4, ω * ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (phiD3Seg j v : ℂ) =
        ∑ j : Fin 4, ((Complex.exp (ω * (bsplineKnot j.succ : ℂ)) * (phiD3Seg j (bsplineKnot j.succ) : ℂ) -
            Complex.exp (ω * (bsplineKnot j.castSucc : ℂ)) * (phiD3Seg j (bsplineKnot j.castSucc) : ℂ)) -
          ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ)) :=
      Finset.sum_congr rfl fun j _ => eq_sub_of_add_eq (hseg3 j)
    rw [hsum3, Finset.sum_sub_distrib, Fin.sum_univ_four, Fin.sum_univ_five]
    have hc0 : Fin.castSucc (0 : Fin 4) = (0 : Fin 5) := rfl
    have hs0 : Fin.succ (0 : Fin 4) = (1 : Fin 5) := rfl
    have hc1 : Fin.castSucc (1 : Fin 4) = (1 : Fin 5) := rfl
    have hs1 : Fin.succ (1 : Fin 4) = (2 : Fin 5) := rfl
    have hc2 : Fin.castSucc (2 : Fin 4) = (2 : Fin 5) := rfl
    have hs2 : Fin.succ (2 : Fin 4) = (3 : Fin 5) := rfl
    have hc3 : Fin.castSucc (3 : Fin 4) = (3 : Fin 5) := rfl
    have hs3 : Fin.succ (3 : Fin 4) = (4 : Fin 5) := rfl
    simp only [hc0, hs0, hc1, hs1, hc2, hs2, hc3, hs3]
    have hj0 := bspline_jump_match 0; have hj1 := bspline_jump_match 1; have hj2 := bspline_jump_match 2
    have hj3 := bspline_jump_match 3; have hj4 := bspline_jump_match 4
    simp only [Fin.isValue] at hj0 hj1 hj2 hj3 hj4
    rw [← hj0, ← hj1, ← hj2, ← hj3, ← hj4]
    push_cast; ring
  have hnorm_e : ∀ v : ℝ, ‖Complex.exp (ω * (v : ℂ))‖ = 1 := fun v => by
    rw [Complex.norm_exp]; dsimp [ω]; simp
  have hbd3 : ‖ω ^ 3 * ∫ v in (bsplineKnot 0)..(bsplineKnot 4), Complex.exp (ω * (v : ℂ)) * (phiD1 v : ℂ)‖ ≤
      48 * analyticCw := by
    rw [hI3]
    calc _ ≤ ‖-(∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ))‖ +
            ‖∑ k : Fin 5, Complex.exp (ω * (bsplineKnot k : ℂ)) * (bsplineJump k : ℂ)‖ := norm_sub_le _ _
      _ = ‖∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ)‖ +
            ‖∑ k : Fin 5, Complex.exp (ω * (bsplineKnot k : ℂ)) * (bsplineJump k : ℂ)‖ := by rw [norm_neg]
      _ ≤ (∑ j : Fin 4, ‖∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ)‖) +
            (∑ k : Fin 5, ‖Complex.exp (ω * (bsplineKnot k : ℂ)) * (bsplineJump k : ℂ)‖) :=
          add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
      _ ≤ (∑ j : Fin 4, ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |wD2Seg j v|) +
            (∑ k : Fin 5, |bsplineJump k|) := by
          refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_le_sum fun k _ => ?_)
          · have hab : bsplineKnot j.castSucc ≤ bsplineKnot j.succ := bsplineKnot_strictMono.monotone (by simp [Fin.le_def])
            calc ‖∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ)‖
                ≤ ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), ‖Complex.exp (ω * (v : ℂ)) * (wD2Seg j v : ℂ)‖ :=
                  intervalIntegral.norm_integral_le_integral_norm hab
              _ = ∫ v in (bsplineKnot j.castSucc)..(bsplineKnot j.succ), |wD2Seg j v| :=
                  intervalIntegral.integral_congr fun v _ => by
                    rw [norm_mul, hnorm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
          · rw [norm_mul, hnorm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ 48 * analyticCw := tv_wSmoothC_d1_le
  rw [norm_mul, norm_pow, hω_norm] at hbd3
  rw [le_div_iff₀ (pow_pos (by positivity : 0 < 2 * Real.pi * |ξ|) 3)]
  linarith

/-- **Alternative Poisson channel bound for `phiD1` (item 2 of Audit Correction):**
`|I_d(X)| ≤ (∑' m : ℕ, ((m+1 : ℝ)^3)⁻¹) / (4 π³) * (48 * analyticCw) * (d / X)²` for all `X > 0`, `d ≥ 1`. -/
theorem abs_channel_integral_poisson_le {X : ℝ} (hX : 0 < X) {d : ℕ} (hd : 1 ≤ d) :
    |∫ v in eA..eC, phiD2 v * kDeriv (v * X / (d : ℝ))| ≤
      ((∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹) / (4 * Real.pi ^ 3)) * (48 * analyticCw) * ((d : ℝ) / X) ^ 2 := by
  have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  set q : ℝ := X / (d : ℝ)
  have hq : 0 < q := div_pos hX hd0
  -- Express I_d as -∑' j : ℤ, g(j) where g(x) = (phiD1 (x / q) : ℂ)
  let g : ℝ → ℂ := fun x => (phiD1 (x / q) : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp (phiD1_continuous.comp (continuous_id.div_const q))
  have hg_supp : ∀ x : ℝ, (x ≤ eA * q ∨ eC * q ≤ x) → g x = 0 := fun x hx => by
    dsimp [g]
    have : x / q ≤ eA ∨ eC ≤ x / q := by
      rcases hx with h | h
      · left; exact (div_le_iff₀ hq).mpr h
      · right; exact (le_div_iff₀ hq).mpr h
    rw [phiD1_eq_zero_outside_A11 this, Complex.ofReal_zero]
  have hId_eq : ((∫ v in eA..eC, phiD2 v * kDeriv (v * X / (d : ℝ)) : ℝ) : ℂ) = -∑' j : ℤ, g (j : ℝ) := by
    have h1 := channel_integral_eq_neg_sum phiD1_hasDerivAt phiD2_continuous
      (phiD1_eq_zero_outside_A11 (Or.inl le_rfl))
      (phiD1_eq_zero_outside_A11 (Or.inr le_rfl))
      phiD1_integral_zero hX hd
    rw [h1, Complex.ofReal_neg, Complex.ofReal_sum]
    congr 1
    rw [show eA * X / (d : ℝ) = eA * q by dsimp [q]; ring,
      show eC * X / (d : ℝ) = eC * q by dsimp [q]; ring]
    rw [show (∑' j : ℤ, g (j : ℝ)) =
        ∑ j ∈ (Finset.Ico ⌈eA * q⌉₊ ⌈eC * q⌉₊).image (fun j : ℕ => (j : ℤ)), g (j : ℝ) from by
      refine tsum_eq_sum fun n hn => ?_
      by_cases hnn : 0 ≤ n
      · lift n to ℕ using hnn
        have hnot : n ∉ Finset.Ico ⌈eA * q⌉₊ ⌈eC * q⌉₊ := fun hm =>
          hn (Finset.mem_image.mpr ⟨n, hm, rfl⟩)
        simp only [Finset.mem_Ico, not_and_or, not_lt] at hnot
        refine hg_supp (n : ℝ) ?_
        rcases hnot with hlo | hhi
        · left; by_contra hc; push Not at hc; exact hlo (Nat.ceil_le.mpr hc.le)
        · right; exact (Nat.le_ceil _).trans (by exact_mod_cast hhi)
      · refine hg_supp (n : ℝ) (Or.inl ?_)
        have : (n : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hnn
        have : 0 < eA * q := mul_pos (by unfold eA; norm_num) hq
        linarith]
    rw [Finset.sum_image (f := fun j : ℤ => g (j : ℝ)) (g := fun j : ℕ => (j : ℤ))
      (fun _ _ _ _ h => Int.ofNat.inj h)]
    exact Finset.sum_congr rfl fun j _ => by dsimp [g, q]; congr 2; push_cast; field_simp [hX.ne', hd0.ne']
  -- Compute Fourier transform of g: 𝓕 g ξ = q * 𝓕 phiD1 (ξ * q)
  have hFg : ∀ ξ : ℝ, FourierTransform.fourier g ξ =
      (q : ℂ) * ∫ v : ℝ, Complex.exp (-(2 * Real.pi * (ξ * q) * v : ℝ) * Complex.I) * (phiD1 v : ℂ) := by
    intro ξ
    rw [Real.fourier_eq']
    have hcv' := MeasureTheory.Measure.integral_comp_mul_left
      (fun v : ℝ => Complex.exp (-(2 * Real.pi * (ξ * q) * v : ℝ) * Complex.I) * (phiD1 v : ℂ)) q⁻¹
    rw [inv_inv, abs_of_pos hq, Complex.real_smul] at hcv'
    rw [← hcv']
    congr 1; ext x; dsimp [g]; simp only [RCLike.conj_to_real]; congr 1
    · congr 2; push_cast; field_simp [hq.ne']
    · congr 2; ring
  have hFg_zero : FourierTransform.fourier g 0 = 0 := by
    rw [hFg 0, zero_mul]
    simp only [mul_zero, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [show (∫ v : ℝ, (phiD1 v : ℂ)) = ((∫ v : ℝ, phiD1 v : ℝ) : ℂ) from integral_ofReal,
      show ∫ v : ℝ, phiD1 v = ∫ v in eA..eC, phiD1 v by
        rw [intervalIntegral.integral_of_le (by unfold eA eC; norm_num),
          MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Icc)]
        exact (MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
          simp only [Set.mem_Icc, not_and_or, not_le] at hv
          exact phiD1_eq_zero_outside_A11 (by rcases hv with h | h; exact Or.inl h.le; exact Or.inr h.le)).symm,
      phiD1_integral_zero, Complex.ofReal_zero, mul_zero]
  have hFg_bd : ∀ ξ : ℝ, ξ ≠ 0 → ‖FourierTransform.fourier g ξ‖ ≤ (48 * analyticCw) / ((2 * Real.pi) ^ 3 * q ^ 2) * |ξ| ^ (-(3 : ℝ)) := by
    intro ξ hξ
    rw [hFg ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le]
    have hbd := bspline_fourier_cubic_decay (ξ := ξ * q) (mul_ne_zero hξ hq.ne')
    calc q * _ ≤ q * ((48 * analyticCw) / (2 * Real.pi * |ξ * q|) ^ 3) := mul_le_mul_of_nonneg_left hbd hq.le
      _ = (48 * analyticCw) / ((2 * Real.pi) ^ 3 * q ^ 2) * (|ξ| ^ 3)⁻¹ := by
          rw [abs_mul, abs_of_pos hq]; field_simp [hq.ne', (abs_pos.mpr hξ).ne', Real.pi_pos.ne']
      _ = (48 * analyticCw) / ((2 * Real.pi) ^ 3 * q ^ 2) * |ξ| ^ (-(3 : ℝ)) := by
          rw [← Real.rpow_natCast |ξ| 3, ← Real.rpow_neg (abs_nonneg ξ)]; norm_num
  have hg_O : g =O[Filter.cocompact ℝ] fun x : ℝ => |x| ^ (-(3 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    have hcomp : IsCompact (Set.Icc (eA * q) (eC * q)) := isCompact_Icc
    filter_upwards [hcomp.compl_mem_cocompact] with x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    rw [hg_supp x (by rcases hx with h | h; exact Or.inl h.le; exact Or.inr h.le), norm_zero, zero_mul]
  have hFg_O : FourierTransform.fourier g =O[Filter.cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(3 : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound ((48 * analyticCw) / ((2 * Real.pi) ^ 3 * q ^ 2)) ?_
    filter_upwards [(isCompact_Icc (a := (-1 : ℝ)) (b := 1)).compl_mem_cocompact] with ξ hξ
    have hne : ξ ≠ 0 := fun h => hξ (by simp [h])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _)]
    exact hFg_bd ξ hne
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hg_cont (b := 3) (by norm_num) hg_O hFg_O 0
  have hfev : ∀ n : ℤ, fourier n ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := fun n => by
    simp [fourier_apply]
  simp only [zero_add, hfev, mul_one] at hpois
  have hnorm_id : |∫ v in eA..eC, phiD2 v * kDeriv (v * X / (d : ℝ))| = ‖∑' m : ℤ, FourierTransform.fourier g (m : ℝ)‖ := by
    have := congrArg norm hId_eq
    simpa [Complex.norm_real, Real.norm_eq_abs, norm_neg, hpois] using this
  rw [hnorm_id]
  have hs3 : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 3)).comp_injective Nat.succ_injective
  set K : ℝ := (48 * analyticCw) / ((2 * Real.pi) ^ 3 * q ^ 2)
  have hK : 0 ≤ K := by have := analyticCw_pos; positivity
  have hpos_s : Summable (fun m : ℕ => ‖FourierTransform.fourier g (((m + 1 : ℕ) : ℤ) : ℝ)‖) :=
    (hs3.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      have hm0 : (((m + 1 : ℕ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      calc _ ≤ K * |(((m + 1 : ℕ) : ℤ) : ℝ)| ^ (-(3 : ℝ)) := hFg_bd _ hm0
        _ = K * (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
            rw [Int.cast_natCast, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
              Real.rpow_neg (Nat.cast_nonneg _)]; norm_num
  have hneg_s : Summable (fun m : ℕ => ‖FourierTransform.fourier g ((-((m + 1 : ℕ) : ℤ) : ℝ))‖) :=
    (hs3.mul_left K).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      have hm0 : (-((m + 1 : ℕ) : ℤ) : ℝ) ≠ 0 := by
        have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        intro heq; push_cast at hpos heq; linarith
      calc _ ≤ K * |(-((m + 1 : ℕ) : ℤ) : ℝ)| ^ (-(3 : ℝ)) := hFg_bd _ hm0
        _ = K * (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
            rw [show (-((m + 1 : ℕ) : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) by push_cast; rfl,
              abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
              Real.rpow_neg (Nat.cast_nonneg _)]; norm_num
  let f : ℤ → ℝ := fun m => ‖FourierTransform.fourier g (m : ℝ)‖
  have hpos_0 : Summable (fun n : ℕ => f (n : ℤ)) :=
    (summable_nat_add_iff 1).mp (by simpa [f, Nat.cast_add, Nat.cast_one] using hpos_s)
  have hneg_0 : Summable (fun n : ℕ => f (-((n : ℤ) + 1))) := by
    refine hneg_s.congr fun n => ?_
    dsimp [f]; congr 3; push_cast; ring
  have hZ_sum : Summable f := Summable.of_nat_of_neg_add_one hpos_0 hneg_0
  calc ‖∑' m : ℤ, FourierTransform.fourier g (m : ℝ)‖
      ≤ ∑' m : ℤ, f m := norm_tsum_le_tsum_norm hZ_sum
    _ = (∑' m : ℕ, ‖FourierTransform.fourier g (((m + 1 : ℕ) : ℤ) : ℝ)‖) +
          (∑' m : ℕ, ‖FourierTransform.fourier g ((-((m + 1 : ℕ) : ℤ) : ℝ))‖) := by
        rw [tsum_of_nat_of_neg_add_one hpos_0 hneg_0, hpos_0.tsum_eq_zero_add]
        have hf0 : f (0 : ℤ) = 0 := by dsimp [f]; simp [hFg_zero]
        rw [Nat.cast_zero, hf0, zero_add]
        congr 1
        exact tsum_congr fun m => by dsimp [f]; congr 3; push_cast; ring
    _ ≤ (∑' m : ℕ, K * (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹) + (∑' m : ℕ, K * (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹) :=
        add_le_add
          (hpos_s.tsum_le_tsum (fun m => by
            have hm0 : (((m + 1 : ℕ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
            calc _ ≤ K * |(((m + 1 : ℕ) : ℤ) : ℝ)| ^ (-(3 : ℝ)) := hFg_bd _ hm0
              _ = K * (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
                  rw [Int.cast_natCast, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
                    Real.rpow_neg (Nat.cast_nonneg _)]; norm_num) (hs3.mul_left K))
          (hneg_s.tsum_le_tsum (fun m => by
            have hm0 : (-((m + 1 : ℕ) : ℤ) : ℝ) ≠ 0 := by
              have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
              intro heq; push_cast at hpos heq; linarith
            calc _ ≤ K * |(-((m + 1 : ℕ) : ℤ) : ℝ)| ^ (-(3 : ℝ)) := hFg_bd _ hm0
              _ = K * (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹ := by
                  rw [show (-(((m + 1 : ℕ) : ℤ) : ℝ)) = -((m + 1 : ℕ) : ℝ) by push_cast; rfl,
                    abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
                    Real.rpow_neg (Nat.cast_nonneg _)]; norm_num) (hs3.mul_left K))
    _ = ((∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ 3)⁻¹) / (4 * Real.pi ^ 3)) * (48 * analyticCw) * ((d : ℝ) / X) ^ 2 := by
        rw [tsum_mul_left]; dsimp [K, q]; field_simp [hX.ne', hd0.ne', Real.pi_pos.ne']; ring

/-! ### Section 5 (Priorität 6): Exact Mellin transform of `Wsm` & `E_w(s) = W(s) / s` -/

/-- Exact Laplace transform of the cardinal cubic B-spline:
`∫_{-2}^{2} bspline3(u) e^{w u} du = (sinhFactor (w / 2))⁴` for all `w : ℂ`. -/
theorem laplace_bspline3_eq (w : ℂ) :
    ∫ u in (-2 : ℝ)..2, (bspline3 u : ℂ) * Complex.exp (w * (u : ℂ)) = (sinhFactor (w / 2)) ^ 4 := by
  by_cases hw : w = 0
  · subst hw
    simp only [zero_mul, Complex.exp_zero, mul_one, zero_div, sinhFactor_zero, one_pow]
    rw [show (∫ u in (-2 : ℝ)..2, (bspline3 u : ℂ)) = ((∫ u in (-2 : ℝ)..2, bspline3 u : ℝ) : ℂ) from intervalIntegral.integral_ofReal]
    have h1 : ∫ u in (-2 : ℝ)..2, bspline3 u = 1 := by
      rw [← integral_bspline3_eq_one, intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
        MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Icc)]
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
        apply bspline3_eq_zero_of_gt_two
        simp only [Set.mem_Icc, not_and_or, not_le] at hu
        rcases hu with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; exact h2
    rw [h1, Complex.ofReal_one]
  · have hhalf : w / 2 ≠ 0 := div_ne_zero hw (by norm_num)
    have hcongr_e : ∀ a b : ℝ, ∀ f : ℝ → ℝ, (∀ u ∈ Set.Icc a b, bspline3 u = f u) → a ≤ b →
        ∫ u in a..b, (bspline3 u : ℂ) * Complex.exp (w * (u : ℂ)) =
          ∫ u in a..b, (f u : ℂ) * Complex.exp (w * (u : ℂ)) := fun a b f hf hab =>
      intervalIntegral.integral_congr fun u hu => by rw [Set.uIcc_of_le hab] at hu; rw [hf u hu]
    have hpoly : ∀ (a b : ℝ) (P P1 P2 P3 : ℝ → ℝ),
        (∀ u : ℝ, HasDerivAt P (P1 u) u) →
        (∀ u : ℝ, HasDerivAt P1 (P2 u) u) →
        (∀ u : ℝ, HasDerivAt P2 (P3 u) u) →
        (∀ u : ℝ, HasDerivAt P3 0 u) →
        Continuous P → Continuous P1 → Continuous P2 → Continuous P3 →
        ∫ u in a..b, (P u : ℂ) * Complex.exp (w * (u : ℂ)) =
          (((P b : ℂ) / w - (P1 b : ℂ) / w ^ 2 + (P2 b : ℂ) / w ^ 3 - (P3 b : ℂ) / w ^ 4) * Complex.exp (w * (b : ℂ))) -
          (((P a : ℂ) / w - (P1 a : ℂ) / w ^ 2 + (P2 a : ℂ) / w ^ 3 - (P3 a : ℂ) / w ^ 4) * Complex.exp (w * (a : ℂ))) := by
      intro a b P P1 P2 P3 d0 d1 d2 d3 c0 _ _ _
      have hi : IntervalIntegrable (fun u : ℝ => (P u : ℂ) * Complex.exp (w * (u : ℂ))) volume a b :=
        ((Complex.continuous_ofReal.comp c0).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable a b
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ => ((P u : ℂ) / w - (P1 u : ℂ) / w ^ 2 + (P2 u : ℂ) / w ^ 3 - (P3 u : ℂ) / w ^ 4) * Complex.exp (w * (u : ℂ)))
        (fun u _ => ?_) hi
      have he : HasDerivAt (fun t : ℝ => Complex.exp (w * (t : ℂ))) (w * Complex.exp (w * (u : ℂ))) u := by
        have h1 : HasDerivAt (fun t : ℝ => w * (t : ℂ)) w u := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).const_mul w
        exact h1.cexp.congr_deriv (by ring)
      have hfac := (((((d0 u).ofReal_comp.div_const w).sub ((d1 u).ofReal_comp.div_const (w ^ 2))).add
        ((d2 u).ofReal_comp.div_const (w ^ 3))).sub ((d3 u).ofReal_comp.div_const (w ^ 4))).mul he
      exact hfac.congr_deriv (by simp only [Complex.ofReal_zero, Pi.sub_apply, Pi.add_apply]; field_simp [hw]; ring)
    have h1 := hpoly (-2) (-1) (fun u => (u + 2) ^ 3 / 6) (fun u => (u + 2) ^ 2 / 2) (fun u => u + 2) (fun _ => 1)
      (fun u => ((((hasDerivAt_id u).add_const 2).pow 3).div_const 6).congr_deriv (by simp; ring))
      (fun u => ((((hasDerivAt_id u).add_const 2).pow 2).div_const 2).congr_deriv (by simp))
      (fun u => ((hasDerivAt_id u).add_const 2).congr_deriv (by simp))
      (fun u => hasDerivAt_const u 1) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have h2 := hpoly (-1) 0 (fun u => (4 - 6 * u ^ 2 - 3 * u ^ 3) / 6) (fun u => -(4 * u + 3 * u ^ 2) / 2) (fun u => -2 - 3 * u) (fun _ => -3)
      (fun u => ((((hasDerivAt_const u (4 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 6)).sub ((hasDerivAt_pow 3 u).const_mul 3)).div_const 6).congr_deriv (by ring))
      (fun u => (((((hasDerivAt_id u).const_mul 4).add ((hasDerivAt_pow 2 u).const_mul 3)).neg).div_const 2).congr_deriv (by simp; ring))
      (fun u => ((hasDerivAt_const u (-2 : ℝ)).sub ((hasDerivAt_id u).const_mul 3)).congr_deriv (by simp))
      (fun u => hasDerivAt_const u (-3)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have h3 := hpoly 0 1 (fun u => (4 - 6 * u ^ 2 + 3 * u ^ 3) / 6) (fun u => (-4 * u + 3 * u ^ 2) / 2) (fun u => -2 + 3 * u) (fun _ => 3)
      (fun u => ((((hasDerivAt_const u (4 : ℝ)).sub ((hasDerivAt_pow 2 u).const_mul 6)).add ((hasDerivAt_pow 3 u).const_mul 3)).div_const 6).congr_deriv (by ring))
      (fun u => ((((hasDerivAt_id u).const_mul (-4)).add ((hasDerivAt_pow 2 u).const_mul 3)).div_const 2).congr_deriv (by simp; ring))
      (fun u => ((hasDerivAt_const u (-2 : ℝ)).add ((hasDerivAt_id u).const_mul 3)).congr_deriv (by simp))
      (fun u => hasDerivAt_const u 3) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have h4 := hpoly 1 2 (fun u => (2 - u) ^ 3 / 6) (fun u => -(2 - u) ^ 2 / 2) (fun u => 2 - u) (fun _ => -1)
      (fun u => ((((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).pow 3).div_const 6).congr_deriv (by simp; ring))
      (fun u => (((((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).pow 2).neg).div_const 2).congr_deriv (by simp))
      (fun u => ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).congr_deriv (by simp))
      (fun u => hasDerivAt_const u (-1)) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun u : ℝ => (bspline3 u : ℂ) * Complex.exp (w * (u : ℂ))) volume a b := fun a b =>
      ((Complex.continuous_ofReal.comp bspline3_continuous).mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable a b
    have hsp : ∫ u in (-2 : ℝ)..2, (bspline3 u : ℂ) * Complex.exp (w * (u : ℂ)) =
        (∫ u in (-2 : ℝ)..(-1), (bspline3 u : ℂ) * Complex.exp (w * (u : ℂ))) +
        (∫ u in (-1 : ℝ)..0, (bspline3 u : ℂ) * Complex.exp (w * (u : ℂ))) +
        (∫ u in (0 : ℝ)..1, (bspline3 u : ℂ) * Complex.exp (w * (u : ℂ))) +
        (∫ u in (1 : ℝ)..2, (bspline3 u : ℂ) * Complex.exp (w * (u : ℂ))) := by
      have a1 := intervalIntegral.integral_add_adjacent_intervals (hint (-2) (-1)) (hint (-1) 0)
      have a2 := intervalIntegral.integral_add_adjacent_intervals (hint (-2) 0) (hint 0 1)
      have a3 := intervalIntegral.integral_add_adjacent_intervals (hint (-2) 1) (hint 1 2)
      rw [← a3, ← a2, ← a1]
    rw [hsp,
      hcongr_e (-2) (-1) _ (fun u hu => bspline3_eq_seg1 hu.1 hu.2) (by norm_num),
      hcongr_e (-1) 0 _ (fun u hu => bspline3_eq_seg2 hu.1 hu.2) (by norm_num),
      hcongr_e 0 1 _ (fun u hu => bspline3_eq_seg3 hu.1 hu.2) (by norm_num),
      hcongr_e 1 2 _ (fun u hu => bspline3_eq_seg4 hu.1 hu.2) (by norm_num),
      h1, h2, h3, h4]
    unfold sinhFactor; rw [ite_eq_right hhalf, Complex.sinh]
    have he2m : Complex.exp (w * ((-2 : ℝ) : ℂ)) = (Complex.exp (-(w / 2))) ^ 4 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have he1m : Complex.exp (w * ((-1 : ℝ) : ℂ)) = Complex.exp (w / 2) * (Complex.exp (-(w / 2))) ^ 3 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have he0 : Complex.exp (w * ((0 : ℝ) : ℂ)) = (Complex.exp (w / 2)) ^ 2 * (Complex.exp (-(w / 2))) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have he1p : Complex.exp (w * ((1 : ℝ) : ℂ)) = (Complex.exp (w / 2)) ^ 3 * Complex.exp (-(w / 2)) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have he2p : Complex.exp (w * ((2 : ℝ) : ℂ)) = (Complex.exp (w / 2)) ^ 4 := by
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [he2m, he1m, he0, he1p, he2p]
    push_cast; field_simp [hw]; ring

/-- **Priorität 6 — Exact concrete Mellin transform of `Wsm(y) = y * phiD1(y)`:**
`∫_{1}^{2} Wsm(y) y^{z-1} dy = mellinFactorM 4 z` for every `z : ℂ`! -/
theorem mellin_Wsm_eq_mellinFactorM4 (z : ℂ) :
    ∫ y in (1 : ℝ)..2, (Wsm y : ℂ) * (y : ℂ) ^ (z - 1) = mellinFactorM 4 z := by
  have hAC : eA ≤ eC := by unfold eA eC; norm_num
  have hA1 : (1 : ℝ) ≤ eA := by unfold eA; norm_num
  have hC2 : eC ≤ 2 := by unfold eC; norm_num
  have hred : ∫ y in (1 : ℝ)..2, (Wsm y : ℂ) * (y : ℂ) ^ (z - 1) =
      ∫ y in eA..eC, (Wsm y : ℂ) * (y : ℂ) ^ (z - 1) := by
    have hcont : ContinuousOn (fun y : ℝ => (Wsm y : ℂ) * (y : ℂ) ^ (z - 1)) (Set.Icc 1 2) := fun y hy => by
      have hyp : 0 < y := by linarith [hy.1]
      exact ((Complex.continuous_ofReal.comp Wsm_continuous).continuousAt.mul
        ((continuousAt_cpow_const (Or.inl (by simp [hyp]))).comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    have h1A : ∫ y in (1 : ℝ)..eA, (Wsm y : ℂ) * (y : ℂ) ^ (z - 1) = 0 := by
      have hc : ∫ y in (1 : ℝ)..eA, (Wsm y : ℂ) * (y : ℂ) ^ (z - 1) = ∫ _y in (1 : ℝ)..eA, (0 : ℂ) :=
        intervalIntegral.integral_congr fun y hy => by
          rw [Set.uIcc_of_le hA1] at hy
          rw [Wsm_eq_zero_outside_A11 (Or.inl hy.2), Complex.ofReal_zero, zero_mul]
      rw [hc, intervalIntegral.integral_zero]
    have hC2i : ∫ y in eC..2, (Wsm y : ℂ) * (y : ℂ) ^ (z - 1) = 0 := by
      have hc : ∫ y in eC..2, (Wsm y : ℂ) * (y : ℂ) ^ (z - 1) = ∫ _y in eC..2, (0 : ℂ) :=
        intervalIntegral.integral_congr fun y hy => by
          rw [Set.uIcc_of_le hC2] at hy
          rw [Wsm_eq_zero_outside_A11 (Or.inr hy.1), Complex.ofReal_zero, zero_mul]
      rw [hc, intervalIntegral.integral_zero]
    have a1 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono (Set.Icc_subset_Icc_right (hAC.trans hC2))).intervalIntegrable_of_Icc (μ := volume) hA1)
      ((hcont.mono (Set.Icc_subset_Icc hA1 hC2)).intervalIntegrable_of_Icc (μ := volume) hAC)
    have a2 := intervalIntegral.integral_add_adjacent_intervals
      ((hcont.mono (Set.Icc_subset_Icc_right hC2)).intervalIntegrable_of_Icc (μ := volume) (hA1.trans hAC))
      ((hcont.mono (Set.Icc_subset_Icc_left (hA1.trans hAC))).intervalIntegrable_of_Icc (μ := volume) hC2)
    rw [← a2, ← a1, h1A, hC2i, zero_add, add_zero]
  have hderiv_eq : deriv phiSmoothC = phiD1 := by
    ext v; exact (phiSmoothC_hasDerivAt v).deriv
  have hibp := mellin_y_deriv_eq (φ := phiSmoothC) (fun v => (phiSmoothC_hasDerivAt v).differentiableAt)
    (by rw [hderiv_eq]; exact phiD1_continuous)
    (phiSmoothC_eq_zero_outside_A11 (Or.inl le_rfl))
    (phiSmoothC_eq_zero_outside_A11 (Or.inr le_rfl)) z
  rw [hderiv_eq] at hibp
  rw [hred]
  change ∫ y in eA..eC, ((y * phiD1 y : ℝ) : ℂ) * (y : ℂ) ^ (z - 1) = mellinFactorM 4 z
  rw [hibp]
  -- Substitute y = eB * exp(2δ * u) on Ioc (-2) 2 (Banach-space change of variables)
  have hd : 0 < delta := delta_pos
  have hB0 : 0 < eB := by unfold eB; norm_num
  have hfa : eB * Real.exp (2 * delta * (-2)) = aStar := by unfold aStar; congr 2; ring
  have hfb : eB * Real.exp (2 * delta * 2) = eB * Real.exp (4 * delta) := by congr 2; ring
  have hcv : ∫ u in (-2 : ℝ)..2,
      (2 * delta * (eB * Real.exp (2 * delta * u))) •
        ((phiSmoothC (eB * Real.exp (2 * delta * u)) : ℂ) * ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) ^ (z - 1)) =
      ∫ y in aStar..(eB * Real.exp (4 * delta)), (phiSmoothC y : ℂ) * (y : ℂ) ^ (z - 1) := by
    let φ : ℝ → ℝ := fun u => eB * Real.exp (2 * delta * u)
    have hφ_mono : StrictMono φ := fun u₁ u₂ hu =>
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hu (by linarith))) hB0
    have himg : φ '' Set.Ioc (-2 : ℝ) 2 = Set.Ioc aStar (eB * Real.exp (4 * delta)) := by
      ext y; simp only [Set.mem_image, Set.mem_Ioc]; constructor
      · rintro ⟨u, ⟨hlo, hhi⟩, rfl⟩
        exact ⟨hfa ▸ hφ_mono hlo, hfb ▸ hφ_mono.monotone hhi⟩
      · rintro ⟨hlo, hhi⟩
        refine ⟨Real.log (y / eB) / (2 * delta), ?_, ?_⟩
        · have hy0 : 0 < y := lt_trans aStar_pos hlo
          have h1 : Real.exp (-(4 * delta)) < y / eB := by
            rw [lt_div_iff₀ hB0]; linarith [show eB * Real.exp (-(4 * delta)) = aStar from rfl]
          have h2 : y / eB ≤ Real.exp (4 * delta) := by
            rw [div_le_iff₀ hB0]; linarith
          constructor
          · rw [lt_div_iff₀ (by linarith : 0 < 2 * delta)]
            have := Real.log_lt_log (Real.exp_pos _) h1; rw [Real.log_exp] at this; linarith
          · rw [div_le_iff₀ (by linarith : 0 < 2 * delta)]
            have := Real.log_le_log (div_pos hy0 hB0) h2; rw [Real.log_exp] at this; linarith
        · have hy0 : 0 < y := lt_trans aStar_pos hlo
          dsimp [φ]
          rw [mul_div_cancel₀ _ (by linarith : (2 * delta : ℝ) ≠ 0), Real.exp_log (div_pos hy0 hB0),
            mul_div_cancel₀ _ hB0.ne']
    have hab_s : aStar ≤ eB * Real.exp (4 * delta) := by
      rw [← hfa, ← hfb]; exact hφ_mono.monotone (by norm_num)
    rw [intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
      intervalIntegral.integral_of_le hab_s, ← himg]
    have hcv_m := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      (s := Set.Ioc (-2 : ℝ) 2) measurableSet_Ioc
      (f := φ) (f' := fun u : ℝ => 2 * delta * φ u)
      (fun u _ => by
        have h1 : HasDerivAt (fun t : ℝ => 2 * delta * t) (2 * delta) u := by
          simpa using (hasDerivAt_id u).const_mul (2 * delta)
        exact ((h1.exp.const_mul eB).congr_deriv (by dsimp [φ]; ring)).hasDerivWithinAt)
      (fun _ _ _ _ h => hφ_mono.injective h)
      (fun y : ℝ => (phiSmoothC y : ℂ) * (y : ℂ) ^ (z - 1))
    rw [hcv_m]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
    rw [abs_of_pos (by dsimp [φ]; positivity)]
  have hsupp_phi : ∫ y in eA..eC, (phiSmoothC y : ℂ) * (y : ℂ) ^ (z - 1) =
      ∫ y in aStar..(eB * Real.exp (4 * delta)), (phiSmoothC y : ℂ) * (y : ℂ) ^ (z - 1) := by
    have ⟨h1, h2, h3⟩ := support_strictly_inside_A11
    have h1' : eA < aStar := h1
    have h2' : aStar < eB * Real.exp (4 * delta) := h2
    have hc_phi : ContinuousOn (fun y : ℝ => (phiSmoothC y : ℂ) * (y : ℂ) ^ (z - 1)) (Set.Icc eA eC) := fun y hy => by
      have hyp : 0 < y := lt_of_lt_of_le (by unfold eA; norm_num) hy.1
      exact ((Complex.continuous_ofReal.comp phiSmoothC_continuous).continuousAt.mul
        ((continuousAt_cpow_const (Or.inl (by simp [hyp]))).comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
    have hL : ∫ y in eA..aStar, (phiSmoothC y : ℂ) * (y : ℂ) ^ (z - 1) = 0 := by
      have hc : ∫ y in eA..aStar, (phiSmoothC y : ℂ) * (y : ℂ) ^ (z - 1) = ∫ _y in eA..aStar, (0 : ℂ) :=
        intervalIntegral.integral_congr fun y hy => by
          rw [Set.uIcc_of_le h1'.le] at hy
          rw [show phiSmoothC y = 0 from by
            by_cases hlt : y < aStar
            · exact phiSmoothC_eq_zero_outside_support (Or.inl hlt)
            · have heq : y = aStar := le_antisymm hy.2 (le_of_not_gt hlt)
              subst heq; unfold phiSmoothC aStar
              rw [ite_eq_left (by positivity), mul_div_cancel_left₀ _ hB0.ne', Real.log_exp]; unfold psiDelta
              rw [show -(4 * delta) / (2 * delta) = -2 by field_simp [hd.ne']; ring, bspline3_eq_seg0 le_rfl, zero_div],
            Complex.ofReal_zero, zero_mul]
      rw [hc, intervalIntegral.integral_zero]
    have hR : ∫ y in (eB * Real.exp (4 * delta))..eC, (phiSmoothC y : ℂ) * (y : ℂ) ^ (z - 1) = 0 := by
      have hc : ∫ y in (eB * Real.exp (4 * delta))..eC, (phiSmoothC y : ℂ) * (y : ℂ) ^ (z - 1) =
          ∫ _y in (eB * Real.exp (4 * delta))..eC, (0 : ℂ) :=
        intervalIntegral.integral_congr fun y hy => by
          rw [Set.uIcc_of_le h3.le] at hy
          rw [show phiSmoothC y = 0 from by
            by_cases hgt : eB * Real.exp (4 * delta) < y
            · exact phiSmoothC_eq_zero_outside_support (Or.inr hgt)
            · have heq : y = eB * Real.exp (4 * delta) := le_antisymm (le_of_not_gt hgt) hy.1
              subst heq; unfold phiSmoothC
              rw [ite_eq_left (by positivity), mul_div_cancel_left₀ _ hB0.ne', Real.log_exp]; unfold psiDelta
              rw [show 4 * delta / (2 * delta) = 2 by field_simp [hd.ne']; ring, bspline3_eq_seg5 le_rfl, zero_div],
            Complex.ofReal_zero, zero_mul]
      rw [hc, intervalIntegral.integral_zero]
    have a1 := intervalIntegral.integral_add_adjacent_intervals
      ((hc_phi.mono (Set.Icc_subset_Icc_right (h2'.le.trans h3.le))).intervalIntegrable_of_Icc (μ := volume) h1'.le)
      ((hc_phi.mono (Set.Icc_subset_Icc h1'.le h3.le)).intervalIntegrable_of_Icc (μ := volume) h2'.le)
    have a2 := intervalIntegral.integral_add_adjacent_intervals
      ((hc_phi.mono (Set.Icc_subset_Icc_right h3.le)).intervalIntegrable_of_Icc (μ := volume) (h1'.le.trans h2'.le))
      ((hc_phi.mono (Set.Icc_subset_Icc_left (h1'.le.trans h2'.le))).intervalIntegrable_of_Icc (μ := volume) h3.le)
    rw [← a2, ← a1, hL, hR, zero_add, add_zero]
  rw [hsupp_phi, ← hcv]
  have hsimp : ∫ u in (-2 : ℝ)..2,
      (2 * delta * (eB * Real.exp (2 * delta * u))) •
        ((phiSmoothC (eB * Real.exp (2 * delta * u)) : ℂ) * ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) ^ (z - 1)) =
      (eB : ℂ) ^ z * ∫ u in (-2 : ℝ)..2, (bspline3 u : ℂ) * Complex.exp (((2 * delta : ℝ) : ℂ) * z * (u : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hyp : 0 < eB * Real.exp (2 * delta * u) := by positivity
    have hphi_u : phiSmoothC (eB * Real.exp (2 * delta * u)) = bspline3 u / (2 * delta) := by
      unfold phiSmoothC psiDelta
      rw [ite_eq_left hyp, mul_div_cancel_left₀ _ hB0.ne', Real.log_exp]
      congr 2; field_simp [hd.ne']
    have hpow : ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) * ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) ^ (z - 1) =
        (eB : ℂ) ^ z * Complex.exp (((2 * delta : ℝ) : ℂ) * z * (u : ℂ)) := by
      have hyc : ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hyp.ne'
      have h1 : ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) * ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) ^ (z - 1) =
          ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) ^ z := by
        have := (Complex.cpow_add 1 (z - 1) hyc).symm
        rwa [Complex.cpow_one, show (1 : ℂ) + (z - 1) = z by ring] at this
      rw [h1, Complex.cpow_def_of_ne_zero hyc, Complex.cpow_def_of_ne_zero (by exact_mod_cast hB0.ne'),
        ← Complex.ofReal_log hyp.le, ← Complex.ofReal_log hB0.le,
        Real.log_mul hB0.ne' (Real.exp_pos _).ne', Real.log_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
      congr 2; push_cast; ring
    rw [hphi_u, Complex.real_smul, Complex.ofReal_div]
    calc ((2 * delta * (eB * Real.exp (2 * delta * u)) : ℝ) : ℂ) *
            ((bspline3 u : ℂ) / ((2 * delta : ℝ) : ℂ) * ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) ^ (z - 1))
        = (bspline3 u : ℂ) * (((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) * ((eB * Real.exp (2 * delta * u) : ℝ) : ℂ) ^ (z - 1)) := by
            rw [Complex.ofReal_mul]; field_simp [hd.ne']
      _ = (eB : ℂ) ^ z * ((bspline3 u : ℂ) * Complex.exp (((2 * delta : ℝ) : ℂ) * z * (u : ℂ))) := by
            rw [hpow]; ring
  rw [hsimp, laplace_bspline3_eq]
  unfold mellinFactorM deltaM
  have hd4 : (2 * delta : ℝ) / 2 = ell / (2 * (4 : ℕ)) := by unfold delta; push_cast; ring
  rw [show ((2 * delta : ℝ) : ℂ) * z / 2 = ((ell / (2 * (4 : ℕ)) : ℝ) : ℂ) * z by
    have := congrArg (fun t : ℝ => (t : ℂ) * z) hd4; push_cast at this ⊢; linear_combination this]
  ring

/-- **Direct Mellin product identity for the concrete cubic B-spline producer `BwC X / X` on `Re z > 0`:**
`∫_1^∞ (BwC X / X) X^{-z-1} dX = mellinFactorM 4 z * (1 / ζ(1 + z) - 1)`. -/
theorem mellin_BwC_product_identity {z : ℂ} (hz : 0 < z.re) :
    ∫ X in Ioi (1 : ℝ), ((BwC X / X : ℝ) : ℂ) * (X : ℂ) ^ (-z - 1) =
      mellinFactorM 4 z * (1 / riemannZeta (1 + z) - 1) := by
  have heq : EqOn (fun X : ℝ => ((BwC X / X : ℝ) : ℂ) * (X : ℂ) ^ (-z - 1))
      (fun X : ℝ => (prodTW Wsm X : ℂ) * (X : ℂ) ^ (-z - 1)) (Ioi (1 : ℝ)) := fun X hX => by
    dsimp only; rw [BwC_div_X_eq_prodTW (le_of_lt hX)]
  rw [setIntegral_congr_fun measurableSet_Ioi heq,
    mellin_TW_product_identity Wsm_continuous (fun y hy => Wsm_eq_zero_outside_1_2 hy) hz,
    mellin_Wsm_eq_mellinFactorM4]

/-- **Exact evaluation of the Rev-7 correction term `E_w(s) = W(s) / s` (Section 7 of audit):**
for any continuous `w` on `[eA, eC]` with `∫_{eA}^{eC} w = 0` and any `s ≠ 0`,
`∫_{eA}^{eC} w(v) v^s (∫_1^v y^{-s-1} dy) dv = (∫_{eA}^{eC} w(v) v^s dv) / s`. -/
theorem Ew_eq_W_div_s {w : ℝ → ℝ} (hw : Continuous w) (hm0 : ∫ v in eA..eC, w v = 0)
    {s : ℂ} (hs : s ≠ 0) :
    ∫ v in eA..eC, (w v : ℂ) * (v : ℂ) ^ s * (∫ y in (1 : ℝ)..v, (y : ℂ) ^ (-s - 1)) =
      (∫ v in eA..eC, (w v : ℂ) * (v : ℂ) ^ s) / s := by
  have hAC : eA ≤ eC := by unfold eA eC; norm_num
  have hA1 : (1 : ℝ) < eA := by unfold eA; norm_num
  have hinner : ∀ v ∈ Set.uIcc eA eC,
      ∫ y in (1 : ℝ)..v, (y : ℂ) ^ (-s - 1) = (1 - (v : ℂ) ^ (-s)) / s := by
    intro v hv; rw [Set.uIcc_of_le hAC] at hv
    have h1v : (1 : ℝ) ≤ v := by linarith [hv.1]
    have hcont_y : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (-s - 1)) (Set.uIcc (1 : ℝ) v) := by
      intro y hy; rw [Set.uIcc_of_le h1v] at hy
      have hyp : 0 < y := by linarith [hy.1]
      exact ((continuousAt_cpow_const (Or.inl (by simp [hyp]))).comp Complex.continuous_ofReal.continuousAt).continuousWithinAt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => -((y : ℂ) ^ (-s)) / s)
      (f' := fun y : ℝ => (y : ℂ) ^ (-s - 1))
      (fun y hy => by
        rw [Set.uIcc_of_le h1v] at hy
        have hyp : y ≠ 0 := by linarith [hy.1]
        exact ((hasDerivAt_ofReal_cpow_const hyp (neg_ne_zero.mpr hs)).neg.div_const s).congr_deriv
          (by field_simp [hs]))
      hcont_y.intervalIntegrable
    rw [hftc, Complex.ofReal_one, Complex.one_cpow]; ring
  rw [intervalIntegral.integral_congr fun v hv => by rw [hinner v hv]]
  have hsimp : ∀ v ∈ Set.uIcc eA eC,
      (w v : ℂ) * (v : ℂ) ^ s * ((1 - (v : ℂ) ^ (-s)) / s) =
        ((w v : ℂ) * (v : ℂ) ^ s - (w v : ℂ)) / s := by
    intro v hv; rw [Set.uIcc_of_le hAC] at hv
    have hvc : (v : ℂ) ≠ 0 := by exact_mod_cast (by linarith [hv.1] : v ≠ 0)
    have hmul : (v : ℂ) ^ s * (v : ℂ) ^ (-s) = 1 := by
      rw [← Complex.cpow_add s (-s) hvc, add_neg_cancel, Complex.cpow_zero]
    calc (w v : ℂ) * (v : ℂ) ^ s * ((1 - (v : ℂ) ^ (-s)) / s)
        = ((w v : ℂ) * (v : ℂ) ^ s - (w v : ℂ) * ((v : ℂ) ^ s * (v : ℂ) ^ (-s))) / s := by ring
      _ = ((w v : ℂ) * (v : ℂ) ^ s - (w v : ℂ)) / s := by rw [hmul, mul_one]
  rw [intervalIntegral.integral_congr hsimp, intervalIntegral.integral_div]
  have hi1 : IntervalIntegrable (fun v : ℝ => (w v : ℂ) * (v : ℂ) ^ s) volume eA eC :=
    ((Complex.continuous_ofReal.comp hw).continuousOn.mul fun v hv => by
      rw [Set.uIcc_of_le hAC] at hv
      have hvp : 0 < v := by linarith [hv.1]
      exact ((continuousAt_cpow_const (Or.inl (by simp [hvp]))).comp Complex.continuous_ofReal.continuousAt).continuousWithinAt).intervalIntegrable
  have hi2 : IntervalIntegrable (fun v : ℝ => (w v : ℂ)) volume eA eC :=
    (Complex.continuous_ofReal.comp hw).intervalIntegrable eA eC
  rw [intervalIntegral.integral_sub hi1 hi2,
    show (∫ v in eA..eC, (w v : ℂ)) = ((∫ v in eA..eC, w v : ℝ) : ℂ) from intervalIntegral.integral_ofReal,
    hm0, Complex.ofReal_zero, sub_zero]

end GreenV8.BSplineIBP

