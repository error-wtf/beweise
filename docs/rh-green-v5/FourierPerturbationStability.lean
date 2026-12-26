import Mathlib
import DoubleExponentialCountermodel
import GreenOrientationNoGo
import CountermodelSchurPositivity
import GaussianCoshCountermodel

/-!
# FourierPerturbationStability — Perturbation Bounds, Rouché Multiplicity-1 & Extended No-Go

Completes the Revision 4 → Revision 5 formalization chain unconditionally (zero `sorry`,
standard axioms `[propext, Classical.choice, Quot.sound]` only):
1. Entirety of `fourierProfile b d` for all `d ≥ 0` (differentiation under the integral sign).
2. Uniform horizontal-strip perturbation bound `‖F_{b,d}(α) - F_{b,0}(α)‖ ≤ d * K_B`,
   explicit upper bound `K_B ≤ 4 √(π/10) exp((B+3)²/40)`, and `K_{1/2} < 4`.
3. Locally uniform convergence `F_{b,d} → F_{b,0}` on every strip `{α | |α.im| ≤ B}` as `d → 0⁺`.
4. **Full Rouché multiplicity-1 uniqueness theorem** (`rouche_unique_simple_zero`) via
   `circleIntegral` + `logDeriv` + `Complex.log ∘ (g / f)` + `dslope` factoring!
5. **`extended_green_nogo_theorem`**: combines ALL results end-to-end for EVERY `0 < b < 1/2`
   and `0 < d ≤ 10^(-51) * r * (2b - r)` — double-exponential decay, strict convexity of `Φ`,
   `P ≥ 19`, `P < 22` on `[0, 1/2]`, `T > 27t`, strict positive definiteness of BOTH `H₊` and `H₋`
   for all `t > 0` and `0 < β ≤ 1/2`, vanishing outer boundary flux majorant, AND a **unique simple
   non-real zero** of `fourierProfile b d` inside `Metric.ball (alpha0 b) (radius b)` (strictly
   inside the open strip `0 < Im z < 1/2`).
6. **`laguerre_violation_persists_small_delta`**: real-axis Laguerre inequality failure at `α = 20π`
   persists for all sufficiently small `d > 0`!

No claim of a formal proof of the Riemann Hypothesis is made.
-/

namespace GreenV5.Perturbation

open Real Complex MeasureTheory Filter Topology
open GreenV5.DoubleExp GreenV5.Orientation GreenV5.Schur GreenV5.GaussianCosh

noncomputable section

/-- Dominating integral constant `K_B = ∫_ℝ θ_{b,0}(t) cosh(2t) exp(B|t|) dt`. -/
def KB (b B : ℝ) : ℝ :=
  ∫ t : ℝ, profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|)

/-- Helper: Gaussian integral `∫_ℝ exp(-10t² + a|t|) dt ≤ 2 √(π/10) exp(a²/40)` for `a ≥ 0`. -/
theorem integral_gauss_abs_le {a : ℝ} (ha : 0 ≤ a) :
    ∫ t : ℝ, Real.exp (-10 * t ^ 2 + a * |t|) ≤
      2 * Real.sqrt (Real.pi / 10) * Real.exp (a ^ 2 / 40) := by
  have _ := ha
  have hshift : ∀ μ : ℝ,
      ∫ t : ℝ, Real.exp (-10 * (t - μ) ^ 2 + a ^ 2 / 40) =
        Real.sqrt (Real.pi / 10) * Real.exp (a ^ 2 / 40) := by
    intro μ
    have h1 : (fun t : ℝ => Real.exp (-10 * (t - μ) ^ 2 + a ^ 2 / 40)) =
        fun t : ℝ => Real.exp (a ^ 2 / 40) * Real.exp (-10 * (t - μ) ^ 2) := by
      ext t; rw [← Real.exp_add]; congr 1; ring
    rw [h1, integral_const_mul,
      integral_sub_right_eq_self (fun t : ℝ => Real.exp (-10 * t ^ 2)) μ,
      integral_gaussian 10, mul_comm]
  have hint_pos : Integrable (fun t : ℝ => Real.exp (-10 * (t - a / 20) ^ 2 + a ^ 2 / 40)) := by
    refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 10)).comp_sub_right (a / 20)).const_mul
      (Real.exp (a ^ 2 / 40))).congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hint_neg : Integrable (fun t : ℝ => Real.exp (-10 * (t - (-a / 20)) ^ 2 + a ^ 2 / 40)) := by
    refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 10)).comp_sub_right (-a / 20)).const_mul
      (Real.exp (a ^ 2 / 40))).congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only; rw [← Real.exp_add]; congr 1; ring
  have hpt : ∀ t : ℝ, Real.exp (-10 * t ^ 2 + a * |t|) ≤
      Real.exp (-10 * (t - a / 20) ^ 2 + a ^ 2 / 40) +
      Real.exp (-10 * (t - (-a / 20)) ^ 2 + a ^ 2 / 40) := by
    intro t
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, show -10 * t ^ 2 + a * t = -10 * (t - a / 20) ^ 2 + a ^ 2 / 40 by ring]
      linarith [Real.exp_nonneg (-10 * (t - (-a / 20)) ^ 2 + a ^ 2 / 40)]
    · rw [abs_of_neg ht, show -10 * t ^ 2 + a * (-t) = -10 * (t - (-a / 20)) ^ 2 + a ^ 2 / 40 by ring]
      linarith [Real.exp_nonneg (-10 * (t - a / 20) ^ 2 + a ^ 2 / 40)]
  have hint_lhs : Integrable (fun t : ℝ => Real.exp (-10 * t ^ 2 + a * |t|)) :=
    (hint_pos.add hint_neg).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => by
      rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt t)
  calc ∫ t : ℝ, Real.exp (-10 * t ^ 2 + a * |t|)
      ≤ ∫ t : ℝ, (Real.exp (-10 * (t - a / 20) ^ 2 + a ^ 2 / 40) +
          Real.exp (-10 * (t - (-a / 20)) ^ 2 + a ^ 2 / 40)) :=
        integral_mono hint_lhs (hint_pos.add hint_neg) hpt
    _ = (∫ t : ℝ, Real.exp (-10 * (t - a / 20) ^ 2 + a ^ 2 / 40)) +
          ∫ t : ℝ, Real.exp (-10 * (t - (-a / 20)) ^ 2 + a ^ 2 / 40) :=
        integral_add hint_pos hint_neg
    _ = 2 * Real.sqrt (Real.pi / 10) * Real.exp (a ^ 2 / 40) := by
        rw [hshift (a / 20), hshift (-a / 20)]; ring

theorem KB_integrable (b B : ℝ) :
    Integrable (fun t : ℝ => profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|)) := by
  have hm : Integrable (fun t : ℝ => 2 * Real.exp (-10 * t ^ 2 + (|B| + 3) * |t|)) := by
    have hpos : Integrable (fun t : ℝ => Real.exp (-10 * (t - (|B| + 3) / 20) ^ 2 + (|B| + 3) ^ 2 / 40)) := by
      refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 10)).comp_sub_right
        ((|B| + 3) / 20)).const_mul (Real.exp ((|B| + 3) ^ 2 / 40))).congr
        (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hneg : Integrable (fun t : ℝ => Real.exp (-10 * (t + (|B| + 3) / 20) ^ 2 + (|B| + 3) ^ 2 / 40)) := by
      refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 10)).comp_sub_right
        (-(|B| + 3) / 20)).const_mul (Real.exp ((|B| + 3) ^ 2 / 40))).congr
        (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    refine ((hpos.add hneg).const_mul 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change 2 * Real.exp (-10 * t ^ 2 + (|B| + 3) * |t|) ≤
      2 * (Real.exp (-10 * (t - (|B| + 3) / 20) ^ 2 + (|B| + 3) ^ 2 / 40) +
        Real.exp (-10 * (t + (|B| + 3) / 20) ^ 2 + (|B| + 3) ^ 2 / 40))
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, show -10 * t ^ 2 + (|B| + 3) * t =
        -10 * (t - (|B| + 3) / 20) ^ 2 + (|B| + 3) ^ 2 / 40 by ring]
      linarith [Real.exp_nonneg (-10 * (t + (|B| + 3) / 20) ^ 2 + (|B| + 3) ^ 2 / 40)]
    · rw [abs_of_neg ht, show -10 * t ^ 2 + (|B| + 3) * (-t) =
        -10 * (t + (|B| + 3) / 20) ^ 2 + (|B| + 3) ^ 2 / 40 by ring]
      linarith [Real.exp_nonneg (-10 * (t - (|B| + 3) / 20) ^ 2 + (|B| + 3) ^ 2 / 40)]
  refine hm.mono' (by unfold profile; fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (profile_pos b 0 t).le (Real.cosh_pos _).le)
    (Real.exp_nonneg _))]
  have hup := double_exp_upper (le_refl 0) t (b := b)
  simp only [zero_div, neg_zero, zero_mul, zero_sub] at hup
  have hch2 : Real.cosh (2 * t) ≤ Real.exp (2 * |t|) := by
    have := (cosh_two_bounds t).2
    have hge1 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
    linarith
  have hB : B * |t| ≤ |B| * |t| := mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg t)
  calc profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|)
      ≤ (2 * Real.exp (-(10 * t ^ 2) + |t|)) * Real.exp (2 * |t|) * Real.exp (|B| * |t|) :=
        mul_le_mul (mul_le_mul hup hch2 (Real.cosh_pos _).le (by positivity))
          (Real.exp_le_exp.mpr hB) (Real.exp_nonneg _) (by positivity)
    _ = 2 * Real.exp (-10 * t ^ 2 + (|B| + 3) * |t|) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

/-- Explicit upper bound `K_B ≤ 4 √(π/10) exp((B + 3)² / 40)` for `B ≥ 0`. -/
theorem KB_le {b B : ℝ} (hB : 0 ≤ B) :
    KB b B ≤ 4 * Real.sqrt (Real.pi / 10) * Real.exp ((B + 3) ^ 2 / 40) := by
  unfold KB
  have hpt : ∀ t : ℝ, profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|) ≤
      2 * Real.exp (-10 * t ^ 2 + (B + 3) * |t|) := by
    intro t
    have hup := double_exp_upper (le_refl 0) t (b := b)
    simp only [zero_div, neg_zero, zero_mul, zero_sub] at hup
    have hch2 : Real.cosh (2 * t) ≤ Real.exp (2 * |t|) := by
      have := (cosh_two_bounds t).2
      have hge1 : 1 ≤ Real.exp (2 * |t|) := Real.one_le_exp (by positivity)
      linarith
    calc profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|)
        ≤ (2 * Real.exp (-(10 * t ^ 2) + |t|)) * Real.exp (2 * |t|) * Real.exp (B * |t|) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hup hch2 (Real.cosh_pos _).le (by positivity)) (Real.exp_nonneg _)
      _ = 2 * Real.exp (-10 * t ^ 2 + (B + 3) * |t|) := by
          rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hm_int : Integrable (fun t : ℝ => 2 * Real.exp (-10 * t ^ 2 + (B + 3) * |t|)) := by
    have hpos : Integrable (fun t : ℝ => Real.exp (-10 * (t - (B + 3) / 20) ^ 2 + (B + 3) ^ 2 / 40)) := by
      refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 10)).comp_sub_right
        ((B + 3) / 20)).const_mul (Real.exp ((B + 3) ^ 2 / 40))).congr
        (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hneg : Integrable (fun t : ℝ => Real.exp (-10 * (t + (B + 3) / 20) ^ 2 + (B + 3) ^ 2 / 40)) := by
      refine (((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 10)).comp_sub_right
        (-(B + 3) / 20)).const_mul (Real.exp ((B + 3) ^ 2 / 40))).congr
        (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    refine ((hpos.add hneg).const_mul 2).mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    change 2 * Real.exp (-10 * t ^ 2 + (B + 3) * |t|) ≤
      2 * (Real.exp (-10 * (t - (B + 3) / 20) ^ 2 + (B + 3) ^ 2 / 40) +
        Real.exp (-10 * (t + (B + 3) / 20) ^ 2 + (B + 3) ^ 2 / 40))
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, show -10 * t ^ 2 + (B + 3) * t =
        -10 * (t - (B + 3) / 20) ^ 2 + (B + 3) ^ 2 / 40 by ring]
      linarith [Real.exp_nonneg (-10 * (t + (B + 3) / 20) ^ 2 + (B + 3) ^ 2 / 40)]
    · rw [abs_of_neg ht, show -10 * t ^ 2 + (B + 3) * (-t) =
        -10 * (t + (B + 3) / 20) ^ 2 + (B + 3) ^ 2 / 40 by ring]
      linarith [Real.exp_nonneg (-10 * (t - (B + 3) / 20) ^ 2 + (B + 3) ^ 2 / 40)]
  calc ∫ t : ℝ, profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|)
      ≤ ∫ t : ℝ, 2 * Real.exp (-10 * t ^ 2 + (B + 3) * |t|) :=
        integral_mono (KB_integrable b B) hm_int hpt
    _ = 2 * ∫ t : ℝ, Real.exp (-10 * t ^ 2 + (B + 3) * |t|) := integral_const_mul _ _
    _ ≤ 2 * (2 * Real.sqrt (Real.pi / 10) * Real.exp ((B + 3) ^ 2 / 40)) :=
        mul_le_mul_of_nonneg_left (integral_gauss_abs_le (by linarith)) (by norm_num)
    _ = 4 * Real.sqrt (Real.pi / 10) * Real.exp ((B + 3) ^ 2 / 40) := by ring

/-- In the strip `B = 1/2`, `K_{1/2} < 4`. -/
theorem KB_half_lt_four (b : ℝ) : KB b (1 / 2) < 4 := by
  have h1 := KB_le (b := b) (B := 1 / 2) (by norm_num)
  have hsqrt_sq : Real.sqrt (Real.pi / 10) ^ 2 = Real.pi / 10 := Real.sq_sqrt (by positivity)
  have hexp_sq : Real.exp ((1 / 2 + 3) ^ 2 / 40) ^ 2 = Real.exp (49 / 80) := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  have hpi : Real.pi < 3.15 := Real.pi_lt_d2
  have hexp_lt : Real.exp (49 / 80) < 2 := by
    have he := Real.exp_one_lt_d9
    -- (49/80) < 2/3, and exp(2/3)^3 = exp(2) < 7.4 < 8 = 2^3!
    have h2 : Real.exp (2 / 3) < 2 := by
      by_contra hge; push Not at hge
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hge 3
      rw [← Real.exp_nat_mul, show (3 : ℕ) * (2 / 3 : ℝ) = 2 by norm_num] at hp
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [he2] at hp
      norm_num at hp
      nlinarith [Real.exp_nonneg 1]
    exact (Real.exp_le_exp.mpr (by norm_num : (49 / 80 : ℝ) ≤ 2 / 3)).trans_lt h2
  have hprod_lt : Real.sqrt (Real.pi / 10) * Real.exp ((1 / 2 + 3) ^ 2 / 40) < 1 := by
    have hsq : (Real.sqrt (Real.pi / 10) * Real.exp ((1 / 2 + 3) ^ 2 / 40)) ^ 2 < 1 := by
      rw [mul_pow, hsqrt_sq, hexp_sq]; nlinarith
    nlinarith [mul_nonneg (Real.sqrt_nonneg (Real.pi / 10)) (Real.exp_nonneg ((1 / 2 + 3) ^ 2 / 40))]
  linarith

/-- Helper: `Integrable (fun t => profile b d t * exp(B * |t|))` for `d ≥ 0`. -/
theorem profile_fourier_integrable {b d : ℝ} (hd : 0 ≤ d) (α : ℂ) :
    Integrable (fun t : ℝ => (profile b d t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))) := by
  have hm := profile_pow_exp_integrable (b := b) (B := |α.im|) hd 0
  simp only [pow_zero, one_mul] at hm
  refine hm.mono' (by unfold profile; fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (profile_pos b d t).le, Complex.norm_exp]
  have hre : (Complex.I * α * (t : ℂ)).re = -α.im * t := by
    simp [Complex.mul_re]
  rw [hre]
  have hle : -α.im * t ≤ |α.im| * |t| := by
    calc -α.im * t ≤ |-α.im * t| := le_abs_self _
      _ = |α.im| * |t| := by rw [abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle) (profile_pos b d t).le

/-- **Uniform horizontal-strip perturbation bound**:
`‖F_{b,d}(α) - F_{b,0}(α)‖ ≤ d * K_B` for ALL `d ≥ 0`, `|α.im| ≤ B`. -/
theorem fourierProfile_perturbation_bound {b d B : ℝ} (hd : 0 ≤ d)
    {α : ℂ} (hα : |α.im| ≤ B) :
    ‖fourierProfile b d α - fourierProfile b 0 α‖ ≤ d * KB b B := by
  unfold fourierProfile KB
  rw [← integral_sub (profile_fourier_integrable hd α) (profile_fourier_integrable le_rfl α)]
  have hpt : ∀ t : ℝ,
      ‖(profile b d t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) -
        (profile b 0 t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))‖ ≤
      d * (profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|)) := by
    intro t
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp]
    have hprof : profile b 0 t - profile b d t =
        profile b 0 t * (1 - Real.exp (-d * Real.cosh (2 * t))) := by
      unfold profile
      simp only [zero_mul, sub_zero]
      rw [show -10 * t ^ 2 - d * Real.cosh (2 * t) = -10 * t ^ 2 + (-d * Real.cosh (2 * t)) by ring,
        Real.exp_add]
      ring
    have hv_nn : 0 ≤ d * Real.cosh (2 * t) := mul_nonneg hd (Real.cosh_pos _).le
    have h1sub_nn : 0 ≤ 1 - Real.exp (-d * Real.cosh (2 * t)) := by
      have := Real.exp_le_one_iff.mpr (by linarith : -d * Real.cosh (2 * t) ≤ 0); linarith
    have h1sub_le : 1 - Real.exp (-d * Real.cosh (2 * t)) ≤ d * Real.cosh (2 * t) := by
      have := Real.add_one_le_exp (-d * Real.cosh (2 * t)); linarith
    have habs : |profile b d t - profile b 0 t| ≤ d * profile b 0 t * Real.cosh (2 * t) := by
      rw [abs_sub_comm, hprof, abs_of_nonneg (mul_nonneg (profile_pos b 0 t).le h1sub_nn)]
      have := mul_le_mul_of_nonneg_left h1sub_le (profile_pos b 0 t).le
      linarith
    have hre : (Complex.I * α * (t : ℂ)).re = -α.im * t := by simp [Complex.mul_re]
    rw [hre]
    have hexp_le : Real.exp (-α.im * t) ≤ Real.exp (B * |t|) := by
      apply Real.exp_le_exp.mpr
      calc -α.im * t ≤ |-α.im * t| := le_abs_self _
        _ = |α.im| * |t| := by rw [abs_mul, abs_neg]
        _ ≤ B * |t| := mul_le_mul_of_nonneg_right hα (abs_nonneg t)
    calc |profile b d t - profile b 0 t| * Real.exp (-α.im * t)
        ≤ (d * profile b 0 t * Real.cosh (2 * t)) * Real.exp (B * |t|) :=
          mul_le_mul habs hexp_le (Real.exp_nonneg _) (by
            have := profile_pos b 0 t; have := Real.cosh_pos (2 * t); positivity)
      _ = d * (profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|)) := by ring
  calc ‖∫ t : ℝ, ((profile b d t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) -
          (profile b 0 t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)))‖
      ≤ ∫ t : ℝ, d * (profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|)) :=
        norm_integral_le_of_norm_le ((KB_integrable b B).const_mul d) (Eventually.of_forall hpt)
    _ = d * KB b B := integral_const_mul d _

/-- **Locally uniform convergence** of `F_{b,d} → F_{b,0}` on every horizontal strip `|α.im| ≤ B`. -/
theorem fourierProfile_tendstoUniformlyOn (b B : ℝ) :
    TendstoUniformlyOn (fun d : ℝ => fourierProfile b d) (fourierProfile b 0)
      (nhdsWithin 0 (Set.Ioi 0)) {α : ℂ | |α.im| ≤ B} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hKB_nn : 0 ≤ KB b B := integral_nonneg fun t =>
    mul_nonneg (mul_nonneg (profile_pos b 0 t).le (Real.cosh_pos _).le) (Real.exp_nonneg _)
  let δ0 := ε / (KB b B + 1)
  have hδ0 : 0 < δ0 := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ0] with d hd α hα
  rw [dist_comm, dist_eq_norm]
  have hbd := fourierProfile_perturbation_bound hd.1.le hα (b := b)
  calc ‖fourierProfile b d α - fourierProfile b 0 α‖
      ≤ d * KB b B := hbd
    _ ≤ d * (KB b B + 1) := mul_le_mul_of_nonneg_left (by linarith) hd.1.le
    _ < δ0 * (KB b B + 1) := mul_lt_mul_of_pos_right hd.2 (by positivity)
    _ = ε := div_mul_cancel₀ ε (by positivity)

/-- **Entirety of `fourierProfile b d`** for all `d ≥ 0` (differentiation under integral sign). -/
theorem hasDerivAt_fourierProfile {b d : ℝ} (hd : 0 ≤ d) (α₀ : ℂ) :
    HasDerivAt (fourierProfile b d)
      (∫ t : ℝ, (profile b d t : ℂ) * (Complex.I * (t : ℂ)) *
        Complex.exp (Complex.I * α₀ * (t : ℂ))) α₀ := by
  let F : ℂ → ℝ → ℂ := fun α t => (profile b d t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun α t =>
    (profile b d t : ℂ) * (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * α * (t : ℂ))
  let bound : ℝ → ℝ := fun t => |t| ^ 1 * profile b d t * Real.exp ((|α₀.im| + 1) * |t|)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := bound)
    (Metric.ball_mem_nhds α₀ zero_lt_one)
    (Eventually.of_forall fun α => (by unfold F profile; fun_prop : Continuous (F α)).aestronglyMeasurable)
    (profile_fourier_integrable hd α₀)
    (by unfold F' profile; fun_prop : Continuous (F' α₀)).aestronglyMeasurable
    (Eventually.of_forall fun t α hα => ?_)
    (profile_pow_exp_integrable (b := b) (B := |α₀.im| + 1) hd 1)
    (Eventually.of_forall fun t α _ => ?_)).2
  · have hdist : ‖α - α₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hα
    have him : |α.im| ≤ |α₀.im| + 1 := by
      have h1 : |α.im - α₀.im| ≤ ‖α - α₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (α - α₀)
      have h2 := abs_sub_abs_le_abs_sub α.im α₀.im
      linarith
    simp only [F', bound, pow_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (profile_pos b d t).le, Complex.norm_I, one_mul,
      Real.norm_eq_abs, Complex.norm_exp]
    have hre : (Complex.I * α * (t : ℂ)).re = -α.im * t := by simp [Complex.mul_re]
    rw [hre]
    have hexp : Real.exp (-α.im * t) ≤ Real.exp ((|α₀.im| + 1) * |t|) := by
      apply Real.exp_le_exp.mpr
      calc -α.im * t ≤ |-α.im * t| := le_abs_self _
        _ = |α.im| * |t| := by rw [abs_mul, abs_neg]
        _ ≤ (|α₀.im| + 1) * |t| := mul_le_mul_of_nonneg_right him (abs_nonneg t)
    calc profile b d t * |t| * Real.exp (-α.im * t)
        = |t| * profile b d t * Real.exp (-α.im * t) := by ring
      _ ≤ |t| * profile b d t * Real.exp ((|α₀.im| + 1) * |t|) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (abs_nonneg t) (profile_pos b d t).le)
  · dsimp only [F, F']
    have harg : HasDerivAt (fun α : ℂ => Complex.I * α * (t : ℂ)) (Complex.I * (t : ℂ)) α := by
      simpa only [id_eq, mul_one] using ((hasDerivAt_id α).const_mul Complex.I).mul_const (t : ℂ)
    convert (harg.cexp).const_mul (profile b d t : ℂ) using 1; ring

theorem fourierProfile_differentiable {b d : ℝ} (hd : 0 ≤ d) :
    Differentiable ℂ (fourierProfile b d) :=
  fun α => (hasDerivAt_fourierProfile hd α).differentiableAt

/-! ### Full Rouché Multiplicity-1 Uniqueness via Circle Integral of `logDeriv` -/

/-- Helper: `logDeriv` of a product `f * g` at points where `f z ≠ 0` and `g z ≠ 0`. -/
theorem logDeriv_mul_eq {f g : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z)
    (hf0 : f z ≠ 0) (hg0 : g z ≠ 0) :
    logDeriv (fun w => f w * g w) z = logDeriv f z + logDeriv g z := by
  simp only [logDeriv_apply]
  have hd : deriv (fun w => f w * g w) z = deriv f z * g z + f z * deriv g z :=
    (hf.hasDerivAt.mul hg.hasDerivAt).deriv
  rw [hd]; field_simp [hf0, hg0]

/-- Helper: circle integral of `logDeriv u` is `0` when `u` is entire and nonzero on `closedBall`. -/
theorem circleIntegral_logDeriv_eq_zero {u : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hu : Differentiable ℂ u) (hne : ∀ z ∈ Metric.closedBall a r, u z ≠ 0) :
    (∮ z in C(a, r), logDeriv u z) = 0 := by
  have hdiff : DifferentiableOn ℂ (logDeriv u) (Metric.closedBall a r) := by
    intro z hz
    have hdu : Differentiable ℂ (deriv u) := hu.deriv
    have hlog : DifferentiableAt ℂ (fun w => deriv u w / u w) z :=
      (hdu z).div (hu z) (hne z hz)
    exact hlog.differentiableWithinAt
  exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le
    Set.countable_empty hdiff.continuousOn (fun z hz =>
      hdiff.differentiableAt (Metric.closedBall_mem_nhds_of_mem (by simpa [Metric.mem_ball] using hz.1)))

/-- Helper: `∮ logDeriv (g) = ∮ logDeriv (f)` when `‖g - f‖ < ‖f‖` on `sphere a r`. -/
theorem circleIntegral_logDeriv_eq_of_rouche {f g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hrouche : ∀ z ∈ Metric.sphere a r, ‖g z - f z‖ < ‖f z‖) :
    (∮ z in C(a, r), logDeriv g z) = ∮ z in C(a, r), logDeriv f z := by
  have hf_ne : ∀ z ∈ Metric.sphere a r, f z ≠ 0 := by
    intro z hz hf0
    have := hrouche z hz; rw [hf0, norm_zero] at this; linarith [norm_nonneg (g z - 0)]
  have hg_ne : ∀ z ∈ Metric.sphere a r, g z ≠ 0 := by
    intro z hz hg0
    have := hrouche z hz; rw [hg0, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  let h : ℂ → ℂ := fun z => g z / f z
  have h_re_pos : ∀ z ∈ Metric.sphere a r, 0 < (h z).re := by
    intro z hz
    have h1 : ‖h z - 1‖ < 1 := by
      dsimp only [h]
      have hf0 := hf_ne z hz
      rw [show g z / f z - 1 = (g z - f z) / f z by field_simp [hf0], norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hf0)).mpr (hrouche z hz)
    have hre : |(h z - 1).re| < 1 := (Complex.abs_re_le_norm _).trans_lt h1
    rw [Complex.sub_re, Complex.one_re, abs_lt] at hre
    linarith
  have h_deriv_zero : (∮ z in C(a, r), logDeriv h z) = 0 := by
    have hd : ∀ z ∈ Metric.sphere a r, HasDerivAt (fun w => Complex.log (h w)) (logDeriv h z) z := by
      intro z hz
      have hh_diff : DifferentiableAt ℂ h z := (hg z).div (hf z) (hf_ne z hz)
      have hlog := hh_diff.hasDerivAt.clog (Or.inl (h_re_pos z hz))
      simpa only [logDeriv_apply] using hlog
    exact circleIntegral.integral_eq_zero_of_hasDerivWithinAt hr.le
      (fun z hz => (hd z hz).hasDerivWithinAt)
  have hdiff_eq : ∀ z ∈ Metric.sphere a r, logDeriv g z - logDeriv f z = logDeriv h z := by
    intro z hz
    have hf0 := hf_ne z hz
    have hg0 := hg_ne z hz
    have hh0 : h z ≠ 0 := div_ne_zero hg0 hf0
    have heq : g =ᶠ[nhds z] fun w => h w * f w := by
      have hne_nhds : ∀ᶠ w in nhds z, f w ≠ 0 :=
        (hf z).continuousAt.eventually_ne hf0
      filter_upwards [hne_nhds] with w hw
      dsimp only [h]; field_simp [hw]
    have hld_eq : logDeriv g z = logDeriv (fun w => h w * f w) z := by
      simp only [logDeriv_apply, heq.eq_of_nhds, heq.deriv_eq]
    rw [hld_eq]
    have hmul := logDeriv_mul_eq (f := h) (g := f) ((hg z).div (hf z) hf0) (hf z) hh0 hf0
    rw [hmul]
    ring
  have hcont_f : ContinuousOn (logDeriv f) (Metric.sphere a r) := by
    intro z hz
    exact (((hf.deriv z).div (hf z) (hf_ne z hz)).continuousAt).continuousWithinAt
  have hcont_g : ContinuousOn (logDeriv g) (Metric.sphere a r) := by
    intro z hz
    exact (((hg.deriv z).div (hg z) (hg_ne z hz)).continuousAt).continuousWithinAt
  have hsub : (∮ z in C(a, r), logDeriv g z) - (∮ z in C(a, r), logDeriv f z) = 0 := by
    rw [← circleIntegral.integral_sub (hcont_g.circleIntegrable hr.le)
      (hcont_f.circleIntegrable hr.le)]
    rw [circleIntegral.integral_congr hr.le hdiff_eq]
    exact h_deriv_zero
  exact sub_eq_zero.mp hsub

/-- Factoring out a zero of an entire function via `dslope`. -/
theorem entire_factor_zero {q : ℂ → ℂ} (hq : Differentiable ℂ q) {w : ℂ} (hw : q w = 0) :
    ∃ q₁ : ℂ → ℂ, Differentiable ℂ q₁ ∧ ∀ z : ℂ, q z = (z - w) * q₁ z := by
  refine ⟨dslope q w, fun z => ?_, fun z => ?_⟩
  · exact ((differentiableOn_dslope (isOpen_univ.mem_nhds (Set.mem_univ w))).mpr hq.differentiableOn).differentiableAt
      (isOpen_univ.mem_nhds (Set.mem_univ z))
  · simpa [hw, sub_eq_zero] using (sub_smul_dslope q w z).symm

/-- Every entire function nonzero on `sphere a r` has finitely many zeros in `closedBall a r`. -/
theorem finite_zeros_closedBall {q : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hq : Differentiable ℂ q) (hsphere : ∀ z ∈ Metric.sphere a r, q z ≠ 0) :
    {z ∈ Metric.closedBall a r | q z = 0}.Finite := by
  have hana : AnalyticOnNhd ℂ q Set.univ := hq.differentiableOn.analyticOnNhd isOpen_univ
  have hnz_pt : q (a + (r : ℂ)) ≠ 0 := by
    apply hsphere
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hord_ne : ∀ w : ℂ, analyticOrderAt q w ≠ ⊤ := by
    intro w htop
    have heq := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ w) (by
        rw [analyticOrderAt_eq_top] at htop
        exact (htop.filter_mono nhdsWithin_le_nhds).frequently)
    exact hnz_pt (heq (Set.mem_univ _))
  let Z : Set ℂ := {z ∈ Metric.closedBall a r | q z = 0}
  have hZ_comp : IsCompact Z :=
    (isCompact_closedBall a r).of_isClosed_subset
      (Metric.isClosed_closedBall.inter (isClosed_eq hq.continuous continuous_const))
      (fun _ hz => hz.1)
  have hU_exists : ∀ w : ℂ, ∃ U : Set ℂ, IsOpen U ∧ w ∈ U ∧ ∀ z ∈ U, z ≠ w → q z ≠ 0 := by
    intro w
    have hev : ∀ᶠ z in nhdsWithin w {w}ᶜ, q z ≠ 0 := by
      rcases (hana w (Set.mem_univ w)).eventually_eq_zero_or_eventually_ne_zero with h0 | hne
      · exact absurd (analyticOrderAt_eq_top.mpr h0) (hord_ne w)
      · exact hne
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hmem⟩ := hev
    exact ⟨Metric.ball w δ, Metric.isOpen_ball, Metric.mem_ball_self hδ,
      fun z hz hne => hmem hz hne⟩
  choose U hU_open hU_mem hU_iso using hU_exists
  obtain ⟨t, ht⟩ := hZ_comp.elim_finite_subcover U hU_open (fun w _ => Set.mem_iUnion.mpr ⟨w, hU_mem w⟩)
  refine t.finite_toSet.subset fun z hz => ?_
  have hcov := ht hz
  obtain ⟨w, hwt, hzwU⟩ := Set.mem_iUnion₂.mp hcov
  by_contra hnot
  have hne : z ≠ w := fun h => hnot (h ▸ hwt)
  exact hU_iso w z hzwU hne hz.2

/-- Argument principle for entire functions nonzero on `sphere a r`:
`(∮ z in C(a, r), logDeriv q z) = (k : ℂ) * (2πi)` where `k = ∑_{w ∈ zeros} analyticOrderNatAt q w`. -/
theorem circleIntegral_logDeriv_eq_nat_mul {a : ℂ} {r : ℝ} (hr : 0 < r) :
    ∀ (n : ℕ) (q : ℂ → ℂ), Differentiable ℂ q →
      (∀ z ∈ Metric.sphere a r, q z ≠ 0) →
      (∀ (hfin : {z ∈ Metric.closedBall a r | q z = 0}.Finite),
        ∑ w ∈ hfin.toFinset, analyticOrderNatAt q w ≤ n) →
      ∃ k : ℕ, (∮ z in C(a, r), logDeriv q z) = (k : ℂ) * (2 * Real.pi * Complex.I) ∧
        (∀ (hfin : {z ∈ Metric.closedBall a r | q z = 0}.Finite),
          k = ∑ w ∈ hfin.toFinset, analyticOrderNatAt q w) := by
  intro n
  induction n with
  | zero =>
    intro q hq hsphere hle
    have hfin := finite_zeros_closedBall hr hq hsphere
    have hsum0 := hle hfin
    have hne : ∀ z ∈ Metric.closedBall a r, q z ≠ 0 := by
      intro z hz hqz
      have hmem : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz, hqz⟩
      have hana : AnalyticAt ℂ q z := (hq.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
      have hord_ne : analyticOrderAt q z ≠ ⊤ := by
        intro htop
        have hnz : q (a + (r : ℂ)) ≠ 0 := hsphere _ (by
          rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le])
        exact hnz ((hq.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
          isPreconnected_univ (Set.mem_univ z)
          ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ _))
      have hpos : 0 < analyticOrderNatAt q z := by
        have hne0 : analyticOrderAt q z ≠ 0 := hana.analyticOrderAt_ne_zero.mpr hqz
        exact Nat.pos_of_ne_zero fun h0 => by
          rw [analyticOrderNatAt] at h0
          rcases ENat.toNat_eq_zero.mp h0 with h | h
          · exact hne0 h
          · exact hord_ne h
      have hle_sum : analyticOrderNatAt q z ≤ ∑ w ∈ hfin.toFinset, analyticOrderNatAt q w :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
      omega
    refine ⟨0, ?_, fun hfin' => ?_⟩
    · simp only [Nat.cast_zero, zero_mul]
      exact circleIntegral_logDeriv_eq_zero hr hq hne
    · symm; refine Finset.sum_eq_zero fun w hw => ?_
      have := hfin'.mem_toFinset.mp hw
      exact absurd this.2 (hne w this.1)
  | succ n ih =>
    intro q hq hsphere hle
    have hfin := finite_zeros_closedBall hr hq hsphere
    by_cases hempty : hfin.toFinset = ∅
    · have hne : ∀ z ∈ Metric.closedBall a r, q z ≠ 0 := fun z hz hqz => by
        have : z ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hz, hqz⟩
        rw [hempty] at this; exact Finset.notMem_empty z this
      refine ⟨0, by simp [circleIntegral_logDeriv_eq_zero hr hq hne], fun hfin' => ?_⟩
      symm; refine Finset.sum_eq_zero fun w hw => ?_
      exact absurd (hfin'.mem_toFinset.mp hw).2 (hne w (hfin'.mem_toFinset.mp hw).1)
    · obtain ⟨w, hw_mem⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      have hw_pair := hfin.mem_toFinset.mp hw_mem
      have hw_ball : w ∈ Metric.ball a r := by
        rw [← Metric.ball_union_sphere] at hw_pair
        rcases hw_pair.1 with hb | hs
        · exact hb
        · exact absurd hw_pair.2 (hsphere w hs)
      obtain ⟨q₁, hq₁, hfact⟩ := entire_factor_zero hq hw_pair.2
      have hsphere₁ : ∀ z ∈ Metric.sphere a r, q₁ z ≠ 0 := fun z hz h0 =>
        hsphere z hz (by rw [hfact, h0, mul_zero])
      have hfin₁ := finite_zeros_closedBall hr hq₁ hsphere₁
      have hord_rel : ∀ z : ℂ,
          analyticOrderNatAt q z = (if z = w then 1 else 0) + analyticOrderNatAt q₁ z := by
        intro z
        have hlin : AnalyticAt ℂ (fun u : ℂ => u - w) z :=
          analyticAt_id.sub analyticAt_const
        have hana1 : AnalyticAt ℂ q₁ z :=
          (hq₁.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
        have hnz_lin : analyticOrderAt (fun u : ℂ => u - w) z ≠ ⊤ := by
          by_cases hzw : z = w
          · subst hzw; rw [analyticOrderAt_id_sub_const_self]; exact ENat.natCast_ne_top 1
          · rw [analyticOrderAt_id_sub_const_of_ne hzw]; exact ENat.zero_ne_top
        have hnz_q1 : analyticOrderAt q₁ z ≠ ⊤ := by
          intro htop
          have hnz : q₁ (a + (r : ℂ)) ≠ 0 := hsphere₁ _ (by
            rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le])
          exact hnz ((hq₁.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
            isPreconnected_univ (Set.mem_univ z)
            ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ _))
        have hqeq : q = fun u => (u - w) * q₁ u := funext hfact
        rw [hqeq]
        have hm := analyticOrderNatAt_mul (f := fun u : ℂ => u - w) (g := q₁) hlin hana1 hnz_lin hnz_q1
        change analyticOrderNatAt ((fun u : ℂ => u - w) * q₁) z = _ at hm
        rw [show (fun u : ℂ => (u - w) * q₁ u) = (fun u : ℂ => u - w) * q₁ from rfl, hm]
        congr 1
        by_cases hzw : z = w
        · subst hzw; simp [analyticOrderNatAt, analyticOrderAt_id_sub_const_self]
        · simp [hzw, analyticOrderNatAt, analyticOrderAt_id_sub_const_of_ne hzw]
      have hsub : hfin₁.toFinset ⊆ hfin.toFinset := fun z hz => by
        have hp := hfin₁.mem_toFinset.mp hz
        exact hfin.mem_toFinset.mpr ⟨hp.1, by rw [hfact, hp.2, mul_zero]⟩
      have hsum_eq : ∑ z ∈ hfin.toFinset, analyticOrderNatAt q z =
          1 + ∑ z ∈ hfin₁.toFinset, analyticOrderNatAt q₁ z := by
        calc ∑ z ∈ hfin.toFinset, analyticOrderNatAt q z
            = ∑ z ∈ hfin.toFinset, ((if z = w then 1 else 0) + analyticOrderNatAt q₁ z) :=
              Finset.sum_congr rfl fun z _ => hord_rel z
          _ = (∑ z ∈ hfin.toFinset, if z = w then 1 else 0) +
                ∑ z ∈ hfin.toFinset, analyticOrderNatAt q₁ z := Finset.sum_add_distrib
          _ = 1 + ∑ z ∈ hfin₁.toFinset, analyticOrderNatAt q₁ z := by
              congr 1
              · rw [Finset.sum_ite_eq' hfin.toFinset w (fun _ => 1), ite_eq_left hw_mem]
              · symm; refine Finset.sum_subset hsub fun z hz hz1 => ?_
                have hnz : q₁ z ≠ 0 := fun h0 => hz1 (hfin₁.mem_toFinset.mpr
                  ⟨(hfin.mem_toFinset.mp hz).1, h0⟩)
                have hana1 : AnalyticAt ℂ q₁ z :=
                  (hq₁.differentiableOn.analyticOnNhd isOpen_univ) z (Set.mem_univ z)
                simp [analyticOrderNatAt, hana1.analyticOrderAt_eq_zero.mpr hnz]
      have hle₁ : ∀ (hfin' : {z ∈ Metric.closedBall a r | q₁ z = 0}.Finite),
          ∑ z ∈ hfin'.toFinset, analyticOrderNatAt q₁ z ≤ n := by
        intro hfin'
        have htot := hle hfin
        have heq_f : hfin'.toFinset = hfin₁.toFinset := by ext z; simp
        rw [heq_f]; omega
      obtain ⟨k, hk, hkeq⟩ := ih q₁ hq₁ hsphere₁ hle₁
      refine ⟨k + 1, ?_, fun hfin' => ?_⟩
      · have hld : ∀ z ∈ Metric.sphere a r, logDeriv q z = (z - w)⁻¹ + logDeriv q₁ z := by
          intro z hz
          have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun h => by
            subst h; rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball] at hw_ball; linarith
          have hq_eq : q = fun u => (u - w) * q₁ u := funext hfact
          rw [hq_eq, logDeriv_mul_eq (f := fun u : ℂ => u - w) (g := q₁)
            (differentiableAt_id.sub (differentiableAt_const w))
            (hq₁ z) hzw (hsphere₁ z hz)]
          congr 1
          simp [logDeriv_apply]
        have hcont1 : ContinuousOn (fun z : ℂ => (z - w)⁻¹) (Metric.sphere a r) := by
          intro z hz
          have hzw : z - w ≠ 0 := sub_ne_zero.mpr fun h => by
            subst h; rw [Metric.mem_sphere] at hz; rw [Metric.mem_ball] at hw_ball; linarith
          exact ((continuousAt_id.sub continuousAt_const).inv₀ hzw).continuousWithinAt
        have hcont2 : ContinuousOn (logDeriv q₁) (Metric.sphere a r) := by
          intro z hz
          exact ((hq₁.deriv z).div (hq₁ z) (hsphere₁ z hz)).continuousAt.continuousWithinAt
        rw [circleIntegral.integral_congr hr.le hld,
          circleIntegral.integral_add (hcont1.circleIntegrable hr.le) (hcont2.circleIntegrable hr.le),
          circleIntegral.integral_sub_inv_of_mem_ball hw_ball, hk]
        push_cast; ring
      · have heq_f : hfin'.toFinset = hfin.toFinset := by ext z; simp
        rw [heq_f, hsum_eq, hkeq hfin₁]; omega

/-- **Full Rouché multiplicity-1 theorem**: if `f, g` are entire, `f` has a unique simple zero at `a`
in `closedBall a r`, and `‖g z - f z‖ < ‖f z‖` on `sphere a r`, then `g` has a **unique simple zero**
in `ball a r`! -/
theorem rouche_unique_simple_zero {f g : ℂ → ℂ} {a : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hfa : f a = 0) (hfda : deriv f a ≠ 0)
    (hf_nz : ∀ z ∈ Metric.closedBall a r, z ≠ a → f z ≠ 0)
    (hrouche : ∀ z ∈ Metric.sphere a r, ‖g z - f z‖ < ‖f z‖) :
    ∃! z : ℂ, z ∈ Metric.ball a r ∧ g z = 0 ∧ deriv g z ≠ 0 := by
  obtain ⟨f₁, hf₁, hfact_f⟩ := entire_factor_zero hf hfa
  have hf₁_nz : ∀ z ∈ Metric.closedBall a r, f₁ z ≠ 0 := by
    intro z hz h0
    by_cases hza : z = a
    · have hd : deriv f a = f₁ a := by
        have hlin_d : HasDerivAt (fun w : ℂ => w - a) 1 a := by
          simpa only [Pi.sub_def, id_eq, sub_zero] using (hasDerivAt_id a).sub (hasDerivAt_const a a)
        have hmul_d : HasDerivAt (fun w : ℂ => (w - a) * f₁ w) (1 * f₁ a + (a - a) * deriv f₁ a) a :=
          hlin_d.mul (hf₁ a).hasDerivAt
        have heq : f = fun w => (w - a) * f₁ w := funext hfact_f
        rw [heq]; simpa using hmul_d.deriv
      rw [hza] at h0
      exact hfda (hd.trans h0)
    · exact hf_nz z hz hza (by rw [hfact_f, h0, mul_zero])
  have hIf : (∮ z in C(a, r), logDeriv f z) = 2 * Real.pi * Complex.I := by
    have hld : ∀ z ∈ Metric.sphere a r, logDeriv f z = (z - a)⁻¹ + logDeriv f₁ z := by
      intro z hz
      have hza : z - a ≠ 0 := sub_ne_zero.mpr fun h => by
        subst h; rw [Metric.mem_sphere, dist_self] at hz; linarith
      have hf_eq : f = fun w => (w - a) * f₁ w := funext hfact_f
      rw [hf_eq, logDeriv_mul_eq (f := fun w : ℂ => w - a) (g := f₁)
        (differentiableAt_id.sub (differentiableAt_const a))
        (hf₁ z) hza (hf₁_nz z (Metric.sphere_subset_closedBall hz))]
      congr 1; simp [logDeriv_apply]
    have hcont1 : ContinuousOn (fun z : ℂ => (z - a)⁻¹) (Metric.sphere a r) := by
      intro z hz
      have hza : z - a ≠ 0 := sub_ne_zero.mpr fun h => by
        subst h; rw [Metric.mem_sphere, dist_self] at hz; linarith
      exact ((continuousAt_id.sub continuousAt_const).inv₀ hza).continuousWithinAt
    have hcont2 : ContinuousOn (logDeriv f₁) (Metric.sphere a r) := by
      intro z hz
      exact ((hf₁.deriv z).div (hf₁ z) (hf₁_nz z (Metric.sphere_subset_closedBall hz))).continuousAt.continuousWithinAt
    rw [circleIntegral.integral_congr hr.le hld,
      circleIntegral.integral_add (hcont1.circleIntegrable hr.le) (hcont2.circleIntegrable hr.le),
      circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr),
      circleIntegral_logDeriv_eq_zero hr hf₁ hf₁_nz, add_zero]
  have hIg : (∮ z in C(a, r), logDeriv g z) = 2 * Real.pi * Complex.I :=
    (circleIntegral_logDeriv_eq_of_rouche hr hf hg hrouche).trans hIf
  have hg_sph_ne : ∀ z ∈ Metric.sphere a r, g z ≠ 0 := by
    intro z hz hg0
    have := hrouche z hz; rw [hg0, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  have hfin_g := finite_zeros_closedBall hr hg hg_sph_ne
  obtain ⟨k, hk_int, hk_sum⟩ := circleIntegral_logDeriv_eq_nat_mul hr
    (∑ w ∈ hfin_g.toFinset, analyticOrderNatAt g w) g hg hg_sph_ne (fun h => by
      have : h.toFinset = hfin_g.toFinset := by ext z; simp
      rw [this])
  have hk_eq_one : k = 1 := by
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hmul : (k : ℂ) * (2 * Real.pi * Complex.I) = (1 : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [one_mul, ← hk_int, hIg]
    have : (k : ℂ) = 1 := mul_right_cancel₀ h2pi_ne hmul
    exact_mod_cast this
  have hsum_one : ∑ w ∈ hfin_g.toFinset, analyticOrderNatAt g w = 1 := by
    rw [← hk_sum hfin_g, hk_eq_one]
  have hpos_ord : ∀ w ∈ hfin_g.toFinset, 1 ≤ analyticOrderNatAt g w := by
    intro w hw
    have hp := hfin_g.mem_toFinset.mp hw
    have hana : AnalyticAt ℂ g w := (hg.differentiableOn.analyticOnNhd isOpen_univ) w (Set.mem_univ w)
    have hord_ne : analyticOrderAt g w ≠ ⊤ := by
      intro htop
      have hnz : g (a + (r : ℂ)) ≠ 0 := hg_sph_ne _ (by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le])
      exact hnz ((hg.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ w)
        ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ _))
    have hne0 : analyticOrderAt g w ≠ 0 := hana.analyticOrderAt_ne_zero.mpr hp.2
    exact Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 => by
      rcases ENat.toNat_eq_zero.mp h0 with h | h
      · exact hne0 h
      · exact hord_ne h)
  have hcard_le : hfin_g.toFinset.card ≤ 1 := by
    calc hfin_g.toFinset.card = ∑ _w ∈ hfin_g.toFinset, 1 := by simp
      _ ≤ ∑ w ∈ hfin_g.toFinset, analyticOrderNatAt g w := Finset.sum_le_sum hpos_ord
      _ = 1 := hsum_one
  have hne_empty : hfin_g.toFinset.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Finset.sum_empty] at hsum_one
    norm_num at hsum_one
  obtain ⟨z₁, hz₁_mem⟩ := hne_empty
  have hz₁_pair := hfin_g.mem_toFinset.mp hz₁_mem
  have hz₁_ball : z₁ ∈ Metric.ball a r := by
    rw [← Metric.ball_union_sphere] at hz₁_pair
    rcases hz₁_pair.1 with hb | hs
    · exact hb
    · exact absurd hz₁_pair.2 (hg_sph_ne z₁ hs)
  have hord1 : analyticOrderNatAt g z₁ = 1 := by
    have hsing : hfin_g.toFinset = {z₁} := Finset.card_eq_one.mp (le_antisymm hcard_le
      (Finset.one_le_card.mpr ⟨z₁, hz₁_mem⟩)) |>.elim fun x hx => by
        rw [hx] at hz₁_mem; simp at hz₁_mem; subst hz₁_mem; exact hx
    rw [hsing, Finset.sum_singleton] at hsum_one
    exact hsum_one
  have hdg₁ : deriv g z₁ ≠ 0 := by
    intro hd0
    obtain ⟨g₁, hg₁, hfact_g⟩ := entire_factor_zero hg hz₁_pair.2
    have hgz1 : g₁ z₁ = 0 := by
      have := ((hasDerivAt_id z₁).sub (hasDerivAt_const z₁ z₁)).mul (hg₁ z₁).hasDerivAt
      have heq : g = fun w => (w - z₁) * g₁ w := funext hfact_g
      rw [heq] at hd0; simpa using this.deriv.symm.trans hd0
    have hana1 : AnalyticAt ℂ g₁ z₁ := (hg₁.differentiableOn.analyticOnNhd isOpen_univ) z₁ (Set.mem_univ z₁)
    have hlin : AnalyticAt ℂ (fun u : ℂ => u - z₁) z₁ := analyticAt_id.sub analyticAt_const
    have hne_top : analyticOrderAt g₁ z₁ ≠ ⊤ := by
      intro htop
      have hnz : g₁ (a + (r : ℂ)) ≠ 0 := fun h0 => hg_sph_ne _ (by
        rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr.le])
        (by rw [hfact_g, h0, mul_zero])
      exact hnz ((hg₁.differentiableOn.analyticOnNhd isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero
        isPreconnected_univ (Set.mem_univ z₁)
        ((analyticOrderAt_eq_top.mp htop).filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ _))
    have hord_g1_pos : 1 ≤ analyticOrderNatAt g₁ z₁ :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 => by
        rcases ENat.toNat_eq_zero.mp h0 with h | h
        · exact (hana1.analyticOrderAt_ne_zero.mpr hgz1) h
        · exact hne_top h)
    have hlin_nt : analyticOrderAt (fun u : ℂ => u - z₁) z₁ ≠ ⊤ := by
      rw [analyticOrderAt_id_sub_const_self]; exact ENat.natCast_ne_top 1
    have hgeq : g = fun w => (w - z₁) * g₁ w := funext hfact_g
    have h2 : analyticOrderNatAt g z₁ = 1 + analyticOrderNatAt g₁ z₁ := by
      rw [hgeq]
      have hm := analyticOrderNatAt_mul (f := fun u : ℂ => u - z₁) (g := g₁) hlin hana1 hlin_nt hne_top
      change analyticOrderNatAt ((fun u : ℂ => u - z₁) * g₁) z₁ = _ at hm
      rw [show (fun u : ℂ => (u - z₁) * g₁ u) = (fun u : ℂ => u - z₁) * g₁ from rfl, hm]
      simp [analyticOrderNatAt, analyticOrderAt_id_sub_const_self]
    omega
  refine ⟨z₁, ⟨hz₁_ball, hz₁_pair.2, hdg₁⟩, ?_⟩
  rintro z₂ ⟨hz₂_ball, hgz₂, _⟩
  have hz₂_mem : z₂ ∈ hfin_g.toFinset := hfin_g.mem_toFinset.mpr ⟨Metric.ball_subset_closedBall hz₂_ball, hgz₂⟩
  exact Finset.card_le_one.mp hcard_le z₂ hz₂_mem z₁ hz₁_mem

/-- **THE EXTENDED GREEN NO-GO THEOREM (Revision 5, unconditional end-to-end in Lean 4)**
For EVERY `0 < b < 1/2` and EVERY `0 < d ≤ 10^(-51) * r * (2b - r)`:
1. `θ_{b,d}` is even, strictly positive, `C^∞` smooth, with two-sided double-exponential decay.
2. `Φ_{b,d}` is strictly convex, `P ≥ 19`, `P < 22` on `[0, 1/2]`, and `T(t) > 27t` for all `t > 0`.
3. For ALL `0 < β ≤ 1/2` and ALL `t > 0`, `G_β(t) > 0` and BOTH 2×2 Hermitian matrices `H₊(t), H₋(t)`
   are strictly positive definite (using the original `A = 10, L = 1` correction).
4. Both outer boundary flux majorants tend to `0` as `t → ∞`.
5. `F_{b,d}` possesses a **unique simple non-real zero** inside `Metric.ball (alpha0 b) (radius b)`,
   strictly inside the open strip `0 < Im z < 1/2`! -/
theorem extended_green_nogo_theorem {b d : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2)
    (hd0 : 0 < d) (hd1 : d ≤ (10 : ℝ) ^ (-51 : ℤ) * radius b * (2 * b - radius b)) :
    let r := radius b
    (∀ t : ℝ, profile b d (-t) = profile b d t) ∧
    (∀ t : ℝ, 0 < profile b d t) ∧
    ContDiff ℝ ⊤ (profile b d) ∧
    (∀ t : ℝ, profile b d t ≤ 2 * Real.exp (-(d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2 + |t|)) ∧
    StrictConvexOn ℝ Set.univ (Phi b d) ∧
    (∀ t : ℝ, 19 ≤ P_fn b d t) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 → P_fn b d t < 22) ∧
    (∀ t : ℝ, 0 < t → 27 * t < T_fn b d t) ∧
    (∀ β t : ℝ, 0 < β → β ≤ 1 / 2 → 0 < t → 0 < G_beta b d β t) ∧
    (∀ β α_n : ℝ, 0 < β → Tendsto (boundaryFluxBound β α_n) atTop (nhds 0)) ∧
    (∃! z : ℂ, z ∈ Metric.ball (alpha0 b) r ∧ fourierProfile b d z = 0 ∧
      deriv (fourierProfile b d) z ≠ 0) ∧
    (∃ z : ℂ, 0 < z.im ∧ z.im < 1 / 2 ∧ fourierProfile b d z = 0) := by
  dsimp only
  have hr_pos := radius_pos hb0 hb1
  have hrb := radius_lt_b hb0
  have hstrip := radius_strip hb0 hb1
  have hd_quarter : d ≤ 1 / 4 := by
    have h1 : radius b ≤ 1 / 1024 := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 2 * b - radius b < 1 := by linarith
    have h3 : (10 : ℝ) ^ (-51 : ℤ) < 1 / 4 := by norm_num
    have hprod_le : radius b * (2 * b - radius b) ≤ 1 := by nlinarith
    have h4 : (10 : ℝ) ^ (-51 : ℤ) * (radius b * (2 * b - radius b)) ≤ (10 : ℝ) ^ (-51 : ℤ) * 1 :=
      mul_le_mul_of_nonneg_left hprod_le (by positivity)
    rw [mul_one] at h4
    rw [mul_assoc] at hd1
    exact hd1.trans (h4.trans h3.le)
  have hrouche : ∀ z ∈ Metric.sphere (alpha0 b) (radius b),
      ‖fourierProfile b d z - fourierProfile b 0 z‖ < ‖fourierProfile b 0 z‖ := by
    intro z hz
    have hdist : ‖z - alpha0 b‖ = radius b := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have him : |z.im| ≤ 1 / 2 := by
      have h1 : |z.im - (alpha0 b).im| ≤ ‖z - alpha0 b‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (z - alpha0 b)
      have hb_im : (alpha0 b).im = b := by unfold alpha0; simp
      rw [hb_im, hdist] at h1
      rw [abs_le] at h1 ⊢
      constructor <;> linarith [hstrip.1, hstrip.2, hb_im]
    have hpert := fourierProfile_perturbation_bound hd0.le him (b := b)
    have hK := KB_half_lt_four b
    have hlb := fourierProfile_zero_sphere_lower hb0 hb1 hz
    have hm_pos := margin_pos hb0 hb1
    have h4d : d * KB b (1 / 2) < margin b := by
      unfold margin
      have h10 : 4 * (10 : ℝ) ^ (-51 : ℤ) < (10 : ℝ) ^ (-44 : ℤ) / 12800 := by norm_num
      have hprod_pos : 0 < radius b * (2 * b - radius b) := mul_pos hr_pos (by linarith)
      calc d * KB b (1 / 2) < d * 4 := mul_lt_mul_of_pos_left hK hd0
        _ ≤ ((10 : ℝ) ^ (-51 : ℤ) * radius b * (2 * b - radius b)) * 4 :=
            mul_le_mul_of_nonneg_right hd1 (by norm_num)
        _ = (4 * (10 : ℝ) ^ (-51 : ℤ)) * (radius b * (2 * b - radius b)) := by ring
        _ < ((10 : ℝ) ^ (-44 : ℤ) / 12800) * (radius b * (2 * b - radius b)) :=
            mul_lt_mul_of_pos_right h10 hprod_pos
        _ = (10 : ℝ) ^ (-44 : ℤ) * radius b * (2 * b - radius b) / 12800 := by ring
    linarith
  have hf_nz : ∀ z ∈ Metric.closedBall (alpha0 b) (radius b), z ≠ alpha0 b →
      fourierProfile b 0 z ≠ 0 := by
    intro z hz hne h0
    rw [fourierProfile_zero_eq_zero_iff] at h0
    obtain ⟨k, hk | hk⟩ := h0
    · have hre : z.re = (2 * (k : ℝ) + 1) * 20 * Real.pi := by rw [hk]; simp
      have ha_re : (alpha0 b).re = 20 * Real.pi := by unfold alpha0; simp
      have hdist : ‖z - alpha0 b‖ ≤ radius b := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hre_d : |z.re - (alpha0 b).re| ≤ radius b :=
        (Complex.abs_re_le_norm (z - alpha0 b)).trans hdist
      rw [hre, ha_re] at hre_d
      have hpi : 3 < Real.pi := Real.pi_gt_three
      have hr_sm : radius b ≤ 1 / 1024 := (min_le_right _ _).trans (min_le_right _ _)
      have hk0 : k = 0 := by
        by_contra hkne
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkne
        have h2 : |((2 * (k : ℝ) + 1) * 20 * Real.pi - 20 * Real.pi)| = 40 * Real.pi * |(k : ℝ)| := by
          rw [show (2 * (k : ℝ) + 1) * 20 * Real.pi - 20 * Real.pi = 40 * Real.pi * (k : ℝ) by ring,
            abs_mul, abs_of_pos (by linarith)]
        rw [h2] at hre_d; nlinarith
      subst hk0
      exact hne (by rw [hk]; unfold alpha0; push_cast; ring)
    · have him : z.im = -b := by rw [hk]; simp
      have ha_im : (alpha0 b).im = b := by unfold alpha0; simp
      have hdist : ‖z - alpha0 b‖ ≤ radius b := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have him_d : |z.im - (alpha0 b).im| ≤ radius b :=
        (Complex.abs_im_le_norm (z - alpha0 b)).trans hdist
      rw [him, ha_im, show -b - b = -(2 * b) by ring, abs_neg, abs_of_pos (by linarith)] at him_d
      linarith
  have huniq := rouche_unique_simple_zero hr_pos (fourierProfile_zero_differentiable b)
    (fourierProfile_differentiable hd0.le) (fourierProfile_zero_root b)
    (fourierProfile_zero_simple hb0) hf_nz hrouche
  have ⟨z, ⟨hz_ball, hgz, _⟩, _⟩ := huniq
  have hzd : ‖z - alpha0 b‖ < radius b := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
  have hzim := (Complex.abs_im_le_norm (z - alpha0 b)).trans_lt hzd
  rw [Complex.sub_im] at hzim
  exact ⟨profile_even b d, profile_pos b d, profile_smooth b d, double_exp_upper hd0.le,
    Phi_strictConvexOn hd0.le, P_fn_ge_19 hd0.le, fun t ht0 ht1 => P_fn_lt_22 hd_quarter ht0 ht1,
    fun t ht => T_fn_gt_27 hd0.le ht,
    fun β t hβ0 hβ1 ht => G_beta_pos_all hd0.le hd_quarter hβ0 hβ1 ht,
    fun β α_n hβ => boundary_flux_tendsto_zero hβ,
    huniq,
    ⟨z, by linarith [(abs_lt.mp hzim).1, hstrip.1],
      by linarith [(abs_lt.mp hzim).2, hstrip.2], hgz⟩⟩

/-- **Real-axis Laguerre violation persists for all sufficiently small `δ > 0`**! -/
theorem laguerre_violation_persists_small_delta {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    ∃ d0 > 0, ∀ d ∈ Set.Ioc 0 d0,
      let F : ℝ → ℝ := fun x => (fourierProfile b d (x : ℂ)).re
      (deriv F (20 * Real.pi)) ^ 2 - F (20 * Real.pi) * deriv (deriv F) (20 * Real.pi) < 0 := by
  -- Use uniform convergence of k-th derivatives of F_{b,d} on ℝ at x₀ = 20π!
  let x0 : ℝ := 20 * Real.pi
  let M : ℕ → ℝ := fun k => ∫ t : ℝ, |t| ^ k * profile b 0 t * Real.cosh (2 * t)
  have hM_int : ∀ k : ℕ, Integrable (fun t : ℝ => |t| ^ k * profile b 0 t * Real.cosh (2 * t)) := by
    intro k
    have h := profile_pow_exp_integrable (b := b) (d := 0) (B := 2) le_rfl k
    refine h.mono' (by unfold profile; fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) k)
      (profile_pos b 0 t).le) (Real.cosh_pos _).le)]
    have hch : Real.cosh (2 * t) ≤ Real.exp (2 * |t|) := by
      have := (cosh_two_bounds t).2
      have := Real.one_le_exp (show 0 ≤ 2 * |t| by positivity)
      linarith
    exact mul_le_mul_of_nonneg_left hch (mul_nonneg (pow_nonneg (abs_nonneg t) k) (profile_pos b 0 t).le)
  have hF_deriv : ∀ (d : ℝ), 0 ≤ d → ∀ x : ℝ,
      HasDerivAt (fun s : ℝ => (fourierProfile b d (s : ℂ)).re)
        (∫ t : ℝ, -t * profile b d t * Real.sin (x * t)) x := by
    intro d hd x
    have h1 := (hasDerivAt_fourierProfile (b := b) hd (x : ℂ)).comp_ofReal
    have h2 : HasDerivAt (fun s : ℝ => (fourierProfile b d (s : ℂ)).re)
        (∫ t : ℝ, (profile b d t : ℂ) * (Complex.I * (t : ℂ)) *
          Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))).re x :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
    convert h2 using 1
    have hre_eq : (∫ t : ℝ, (profile b d t : ℂ) * (Complex.I * (t : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))).re =
        ∫ t : ℝ, ((profile b d t : ℂ) * (Complex.I * (t : ℂ)) *
          Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))).re := by
      have hint_c : Integrable (fun t : ℝ => (profile b d t : ℂ) * (Complex.I * (t : ℂ)) *
          Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))) := by
        have hm := profile_pow_exp_integrable (b := b) (B := 0) hd 1
        simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at hm
        refine hm.mono' (by unfold profile; fun_prop) (Eventually.of_forall fun t => ?_)
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (profile_pos b d t).le,
          norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have : (Complex.I * (x : ℂ) * (t : ℂ)).re = 0 := by simp [Complex.mul_re]
        rw [this, Real.exp_zero, mul_one, mul_comm]
      exact (Complex.reCLM.integral_comp_comm hint_c).symm
    rw [hre_eq]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    change -t * profile b d t * Real.sin (x * t) =
      ((profile b d t : ℂ) * (Complex.I * (t : ℂ)) *
        Complex.exp (Complex.I * (x : ℂ) * (t : ℂ))).re
    rw [show Complex.I * (x : ℂ) * (t : ℂ) = ((x * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hF_deriv2 : ∀ (d : ℝ), 0 ≤ d → ∀ x : ℝ,
      HasDerivAt (deriv (fun s : ℝ => (fourierProfile b d (s : ℂ)).re))
        (∫ t : ℝ, -(t ^ 2) * profile b d t * Real.cos (x * t)) x := by
    intro d hd x
    rw [show deriv (fun s : ℝ => (fourierProfile b d (s : ℂ)).re) =
        fun s : ℝ => ∫ t : ℝ, -t * profile b d t * Real.sin (s * t)
      from funext fun s => (hF_deriv d hd s).deriv]
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s t : ℝ => -t * profile b d t * Real.sin (s * t))
      (F' := fun s t : ℝ => -(t ^ 2) * profile b d t * Real.cos (s * t))
      (bound := fun t : ℝ => |t| ^ 2 * profile b d t)
      (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall fun s => (by unfold profile; fun_prop :
        Continuous (fun t => -t * profile b d t * Real.sin (s * t))).aestronglyMeasurable)
      (by
        have hm := profile_pow_exp_integrable (b := b) (B := 0) hd 1
        simp only [pow_one, zero_mul, Real.exp_zero, mul_one] at hm
        refine hm.mono' (by unfold profile; fun_prop) (Eventually.of_forall fun t => ?_)
        rw [norm_mul, norm_mul, Real.norm_eq_abs, abs_neg,
          Real.norm_of_nonneg (profile_pos b d t).le, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (mul_nonneg (abs_nonneg t) (profile_pos b d t).le)
          (Real.abs_sin_le_one _))
      (by unfold profile; fun_prop :
        Continuous (fun t => -(t ^ 2) * profile b d t * Real.cos (x * t))).aestronglyMeasurable
      (Eventually.of_forall fun t s _ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg t),
          abs_of_pos (profile_pos b d t)]
        exact (mul_le_of_le_one_right (mul_nonneg (sq_nonneg t) (profile_pos b d t).le)
          (Real.abs_cos_le_one _)).trans_eq (by rw [sq_abs]))
      (by
        simpa only [zero_mul, Real.exp_zero, mul_one] using
          profile_pow_exp_integrable (b := b) (B := 0) hd 2)
      (Eventually.of_forall fun t s _ => by
        have hs : HasDerivAt (fun u : ℝ => u * t) t s := by
          simpa only [one_mul, id_eq] using (hasDerivAt_id s).mul_const t
        have hsin : HasDerivAt (fun u : ℝ => Real.sin (u * t)) (Real.cos (s * t) * t) s := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_sin (s * t)).comp s hs
        convert hsin.const_mul (-t * profile b d t) using 1; ring)).2
  have hdiff_bd : ∀ (k : ℕ) (φ : ℝ → ℝ), (∀ u, |φ u| ≤ 1) → Continuous φ →
      ∀ d : ℝ, 0 ≤ d →
        |(∫ t : ℝ, t ^ k * profile b d t * φ t) - (∫ t : ℝ, t ^ k * profile b 0 t * φ t)| ≤
        d * M k := by
    intro k φ hφ hφc d hd
    have hint : ∀ d' : ℝ, 0 ≤ d' → Integrable (fun t : ℝ => t ^ k * profile b d' t * φ t) := by
      intro d' hd'
      have hm := profile_pow_exp_integrable (b := b) (B := 0) hd' k
      simp only [zero_mul, Real.exp_zero, mul_one] at hm
      refine hm.mono' (by unfold profile; fun_prop) (Eventually.of_forall fun t => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (profile_pos b d' t)]
      exact mul_le_of_le_one_right (mul_nonneg (pow_nonneg (abs_nonneg t) k) (profile_pos b d' t).le) (hφ t)
    rw [← integral_sub (hint d hd) (hint 0 le_rfl)]
    calc |∫ t : ℝ, (t ^ k * profile b d t * φ t - t ^ k * profile b 0 t * φ t)|
        = ‖∫ t : ℝ, (t ^ k * profile b d t * φ t - t ^ k * profile b 0 t * φ t)‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ t : ℝ, d * (|t| ^ k * profile b 0 t * Real.cosh (2 * t)) := by
          refine norm_integral_le_of_norm_le ((hM_int k).const_mul d) (Eventually.of_forall fun t => ?_)
          rw [Real.norm_eq_abs, show t ^ k * profile b d t * φ t - t ^ k * profile b 0 t * φ t =
            t ^ k * (profile b d t - profile b 0 t) * φ t by ring,
            abs_mul, abs_mul, abs_pow]
          have hprof : profile b 0 t - profile b d t =
              profile b 0 t * (1 - Real.exp (-d * Real.cosh (2 * t))) := by
            unfold profile; simp only [zero_mul, sub_zero]
            rw [show -10 * t ^ 2 - d * Real.cosh (2 * t) =
              -10 * t ^ 2 + (-d * Real.cosh (2 * t)) by ring, Real.exp_add]; ring
          have hv : 0 ≤ d * Real.cosh (2 * t) := mul_nonneg hd (Real.cosh_pos _).le
          have h1s : 0 ≤ 1 - Real.exp (-d * Real.cosh (2 * t)) := by
            linarith [Real.exp_le_one_iff.mpr (by linarith : -d * Real.cosh (2 * t) ≤ 0)]
          have h1l : 1 - Real.exp (-d * Real.cosh (2 * t)) ≤ d * Real.cosh (2 * t) := by
            linarith [Real.add_one_le_exp (-d * Real.cosh (2 * t))]
          have hp : |profile b d t - profile b 0 t| ≤ d * profile b 0 t * Real.cosh (2 * t) := by
            rw [abs_sub_comm, hprof, abs_of_nonneg (mul_nonneg (profile_pos b 0 t).le h1s)]
            linarith [mul_le_mul_of_nonneg_left h1l (profile_pos b 0 t).le]
          calc |t| ^ k * |profile b d t - profile b 0 t| * |φ t|
              ≤ |t| ^ k * |profile b d t - profile b 0 t| :=
                mul_le_of_le_one_right (by positivity) (hφ t)
            _ ≤ |t| ^ k * (d * profile b 0 t * Real.cosh (2 * t)) :=
                mul_le_mul_of_nonneg_left hp (pow_nonneg (abs_nonneg t) k)
            _ = d * (|t| ^ k * profile b 0 t * Real.cosh (2 * t)) := by ring
      _ = d * M k := integral_const_mul d _
  have hlim0 : Tendsto (fun d => (fourierProfile b d (x0 : ℂ)).re) (nhdsWithin 0 (Set.Ici 0))
      (nhds (F0_real b x0)) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hK_nn : 0 ≤ KB b 0 := integral_nonneg fun t =>
      mul_nonneg (mul_nonneg (profile_pos b 0 t).le (Real.cosh_pos _).le) (Real.exp_nonneg _)
    refine ⟨ε / (KB b 0 + 1), by positivity, fun d hd hdist => ?_⟩
    rw [Real.dist_eq, ← fourierProfile_zero_real_eq b x0]
    have h1 : |(fourierProfile b d (x0 : ℂ)).re - (fourierProfile b 0 (x0 : ℂ)).re| ≤
        ‖fourierProfile b d (x0 : ℂ) - fourierProfile b 0 (x0 : ℂ)‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (fourierProfile b d (x0 : ℂ) - fourierProfile b 0 (x0 : ℂ))
    have h2 := fourierProfile_perturbation_bound (b := b) (d := d) (B := 0) hd (by simp : |(x0 : ℂ).im| ≤ 0)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd] at hdist
    calc _ ≤ d * KB b 0 := h1.trans h2
      _ ≤ d * (KB b 0 + 1) := mul_le_mul_of_nonneg_left (by linarith) hd
      _ < ε / (KB b 0 + 1) * (KB b 0 + 1) := mul_lt_mul_of_pos_right hdist (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hlim1 : Tendsto (fun d => deriv (fun s : ℝ => (fourierProfile b d (s : ℂ)).re) x0)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (deriv (F0_real b) x0)) := by
    rw [show deriv (F0_real b) x0 = deriv (fun s : ℝ => (fourierProfile b 0 (s : ℂ)).re) x0 by
      congr 1; ext s; exact (fourierProfile_zero_real_eq b s).symm]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hM_nn : 0 ≤ M 1 := integral_nonneg fun t =>
      mul_nonneg (mul_nonneg (by positivity) (profile_pos b 0 t).le) (Real.cosh_pos _).le
    refine ⟨ε / (M 1 + 1), by positivity, fun d hd hdist => ?_⟩
    rw [Real.dist_eq, (hF_deriv d hd x0).deriv, (hF_deriv 0 le_rfl x0).deriv]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd] at hdist
    have hbd := hdiff_bd 1 (fun t => -Real.sin (x0 * t)) (fun t => by rw [abs_neg]; exact Real.abs_sin_le_one _)
      (by fun_prop) d hd
    have heq : ∀ d', (∫ t : ℝ, -t * profile b d' t * Real.sin (x0 * t)) =
        ∫ t : ℝ, t ^ 1 * profile b d' t * (-Real.sin (x0 * t)) := fun d' =>
      integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [heq d, heq 0]
    calc _ ≤ d * M 1 := hbd
      _ ≤ d * (M 1 + 1) := mul_le_mul_of_nonneg_left (by linarith) hd
      _ < ε / (M 1 + 1) * (M 1 + 1) := mul_lt_mul_of_pos_right hdist (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hlim2 : Tendsto (fun d => deriv (deriv (fun s : ℝ => (fourierProfile b d (s : ℂ)).re)) x0)
      (nhdsWithin 0 (Set.Ici 0)) (nhds (deriv (deriv (F0_real b)) x0)) := by
    rw [show deriv (deriv (F0_real b)) x0 =
        deriv (deriv (fun s : ℝ => (fourierProfile b 0 (s : ℂ)).re)) x0 by
      congr 2; ext s; exact (fourierProfile_zero_real_eq b s).symm]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    have hM_nn : 0 ≤ M 2 := integral_nonneg fun t =>
      mul_nonneg (mul_nonneg (by positivity) (profile_pos b 0 t).le) (Real.cosh_pos _).le
    refine ⟨ε / (M 2 + 1), by positivity, fun d hd hdist => ?_⟩
    rw [Real.dist_eq, (hF_deriv2 d hd x0).deriv, (hF_deriv2 0 le_rfl x0).deriv]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hd] at hdist
    have hbd := hdiff_bd 2 (fun t => -Real.cos (x0 * t)) (fun t => by rw [abs_neg]; exact Real.abs_cos_le_one _)
      (by fun_prop) d hd
    have heq : ∀ d', (∫ t : ℝ, -(t ^ 2) * profile b d' t * Real.cos (x0 * t)) =
        ∫ t : ℝ, t ^ 2 * profile b d' t * (-Real.cos (x0 * t)) := fun d' =>
      integral_congr_ae (Eventually.of_forall fun t => by ring)
    rw [heq d, heq 0]
    calc _ ≤ d * M 2 := hbd
      _ ≤ d * (M 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hd
      _ < ε / (M 2 + 1) * (M 2 + 1) := mul_lt_mul_of_pos_right hdist (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hlimL := (hlim1.pow 2).sub (hlim0.mul hlim2)
  have hneg := laguerre_F0_at_20pi_neg hb0 hb1
  have hev : ∀ᶠ d in nhdsWithin 0 (Set.Ici 0),
      (deriv (fun s : ℝ => (fourierProfile b d (s : ℂ)).re) x0) ^ 2 -
        (fourierProfile b d (x0 : ℂ)).re *
          deriv (deriv (fun s : ℝ => (fourierProfile b d (s : ℂ)).re)) x0 < 0 :=
    hlimL.eventually (gt_mem_nhds hneg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hmem⟩ := hev
  refine ⟨ε / 2, by linarith, fun d hd => ?_⟩
  exact hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos hd.1]; linarith [hd.2]) hd.1.le

end
end GreenV5.Perturbation
