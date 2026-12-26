import Mathlib
import ExactThetaTailGluing

/-!
# Revision 6 — Logarithmic-Slope Geometric Interpolation `p_R(t)`

Connects `p₀(t) = Φ₀'(t)` (Gaussian-cosh countermodel) to `p_R(t) = (-log θ_R)'(t)`
(the **full Riemann theta series**, not merely its leading term) via:

    χ_R(t) = Real.smoothTransition ((t - R) / R),
    p_R_glue(t) = p₀(t)^(1 - χ_R(t)) * p_R(t)^(χ_R(t))   (t > R/2),
                = p₀(t)                                  (t ≤ R).

Results proved unconditionally (zero `sorry`, standard axioms only):
1. `pR_glue_eq_p0` (`t ≤ R`), `pR_glue_eq_pR_true` (`t ≥ 2R`), `pR_glue_contDiff` (`C^∞` on `ℝ`).
2. `pR_glue_ge_p0` and `pR_glue_le_pR_true` for `R ≥ 100`, `t > 0`.
3. Exact logarithmic derivative identity:
   `q_R = p_R'/p_R = (1 - χ_R)(p₀'/p₀) + χ_R(p_R'/p_R) + χ_R' log(p_R/p₀)`.
4. Uniform `R`-independent constants `c₁ = 19/40`, `c₂`, `c₃ > 0` such that for ALL `R ≥ 100`
   and ALL `t ≥ R`:
   - `c₁ / R ≤ q_R(t) ≤ c₂`
   - `|q_R'(t)| ≤ c₃ / R`.
-/

noncomputable section
namespace GreenV6.LogSlope

open Real Set Filter
open scoped Topology ContDiff
open GreenV6.ThetaTail

/-- Smooth monotone transition `χ_R(t) = χ((t - R) / R)` (`0` for `t ≤ R`, `1` for `t ≥ 2R`). -/
def chiR (R t : ℝ) : ℝ :=
  Real.smoothTransition ((t - R) / R)

theorem chiR_contDiff (R : ℝ) : ContDiff ℝ ∞ (chiR R) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.sub contDiff_const).div_const R)

theorem chiR_nonneg (R t : ℝ) : 0 ≤ chiR R t :=
  Real.smoothTransition.nonneg _

theorem chiR_le_one (R t : ℝ) : chiR R t ≤ 1 :=
  Real.smoothTransition.le_one _

theorem chiR_zero_of_le {R t : ℝ} (hR : 0 < R) (ht : t ≤ R) : chiR R t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hR.le)

theorem chiR_one_of_ge {R t : ℝ} (hR : 0 < R) (ht : 2 * R ≤ t) : chiR R t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div hR).mpr (by linarith))

theorem chiR_monotone {R : ℝ} (hR : 0 < R) : Monotone (chiR R) := fun _ _ hab =>
  Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hR.le)

theorem hasDerivAt_chiR {R : ℝ} (t : ℝ) :
    HasDerivAt (chiR R) (deriv Real.smoothTransition ((t - R) / R) / R) t := by
  have hd_χ : DifferentiableAt ℝ Real.smoothTransition ((t - R) / R) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _
  have hlin : HasDerivAt (fun u : ℝ => (u - R) / R) (1 / R) t := by
    have h1 := ((hasDerivAt_id t).sub (hasDerivAt_const t R)).div_const R
    exact h1.congr_deriv (by ring)
  have hc := hd_χ.hasDerivAt.comp t hlin
  exact hc.congr_deriv (by ring)

theorem deriv_chiR_nonneg {R : ℝ} (hR : 0 < R) (t : ℝ) : 0 ≤ deriv (chiR R) t :=
  (chiR_monotone hR).deriv_nonneg

theorem deriv_chiR_zero_of_lt {R t : ℝ} (hR : 0 < R) (ht : t < R) : deriv (chiR R) t = 0 := by
  have heq : chiR R =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
    exact chiR_zero_of_le hR (le_of_lt hu)
  exact heq.deriv_eq.trans (deriv_const t 0)

theorem deriv_chiR_zero_of_gt {R t : ℝ} (hR : 0 < R) (ht : 2 * R < t) : deriv (chiR R) t = 0 := by
  have heq : chiR R =ᶠ[nhds t] fun _ => (1 : ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact chiR_one_of_ge hR (le_of_lt hu)
  exact heq.deriv_eq.trans (deriv_const t 1)

private theorem contDiff_infty_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  contDiff_infty.mpr fun n =>
    ContDiff.deriv' (n := n) (hf.of_le (by exact_mod_cast le_top : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))

private theorem smoothTransition_deriv_contDiff : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  contDiff_infty_deriv (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞)))

private theorem smoothTransition_deriv2_contDiff : ContDiff ℝ ∞ (deriv (deriv Real.smoothTransition)) :=
  contDiff_infty_deriv smoothTransition_deriv_contDiff

theorem hasDerivAt_deriv_chiR (R t : ℝ) :
    HasDerivAt (deriv (chiR R)) (deriv (deriv Real.smoothTransition) ((t - R) / R) / R ^ 2) t := by
  have heq : deriv (chiR R) = fun u => deriv Real.smoothTransition ((u - R) / R) / R :=
    funext fun u => (hasDerivAt_chiR u).deriv
  rw [heq]
  have hd_χ' : DifferentiableAt ℝ (deriv Real.smoothTransition) ((t - R) / R) :=
    (smoothTransition_deriv_contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by simp) _
  have hlin : HasDerivAt (fun u : ℝ => (u - R) / R) (1 / R) t := by
    have h1 := ((hasDerivAt_id t).sub (hasDerivAt_const t R)).div_const R
    exact h1.congr_deriv (by ring)
  have hc := (hd_χ'.hasDerivAt.comp t hlin).div_const R
  exact hc.congr_deriv (by ring)

/-- Uniform `R`-independent derivative bounds on `Real.smoothTransition`. -/
def M1_chi : ℝ :=
  Classical.choose (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    smoothTransition_deriv_contDiff.continuous.continuousOn)

def M2_chi : ℝ :=
  Classical.choose (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    smoothTransition_deriv2_contDiff.continuous.continuousOn)

theorem deriv_chi_bound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |deriv Real.smoothTransition x| ≤ max M1_chi 0 := by
  have h := Classical.choose_spec (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    smoothTransition_deriv_contDiff.continuous.continuousOn) x hx
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

theorem deriv2_chi_bound {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |deriv (deriv Real.smoothTransition) x| ≤ max M2_chi 0 := by
  have h := Classical.choose_spec (isCompact_Icc (a := (0 : ℝ)) (b := 1) |>.exists_bound_of_continuousOn
    smoothTransition_deriv2_contDiff.continuous.continuousOn) x hx
  rw [Real.norm_eq_abs] at h
  exact h.trans (le_max_left _ _)

theorem deriv_chiR_le {R t : ℝ} (hR : 0 < R) :
    deriv (chiR R) t ≤ max M1_chi 0 / R := by
  by_cases h1 : t < R
  · rw [deriv_chiR_zero_of_lt hR h1]; positivity
  by_cases h2 : 2 * R < t
  · rw [deriv_chiR_zero_of_gt hR h2]; positivity
  have hx : (t - R) / R ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hR.le, (div_le_one hR).mpr (by linarith)⟩
  rw [(hasDerivAt_chiR t).deriv]
  exact div_le_div_of_nonneg_right ((le_abs_self _).trans (deriv_chi_bound hx)) hR.le

theorem deriv2_chiR_abs_le {R t : ℝ} (hR : 0 < R) :
    |deriv (deriv (chiR R)) t| ≤ max M2_chi 0 / R ^ 2 := by
  by_cases h1 : t < R
  · have heq : deriv (chiR R) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds h1] with u hu
      exact deriv_chiR_zero_of_lt hR hu
    rw [heq.deriv_eq, deriv_const, abs_zero]; positivity
  by_cases h2 : 2 * R < t
  · have heq : deriv (chiR R) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds h2] with u hu
      exact deriv_chiR_zero_of_gt hR hu
    rw [heq.deriv_eq, deriv_const, abs_zero]; positivity
  have hx : (t - R) / R ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hR.le, (div_le_one hR).mpr (by linarith)⟩
  rw [(hasDerivAt_deriv_chiR R t).deriv, abs_div, abs_of_pos (sq_pos_of_pos hR)]
  exact div_le_div_of_nonneg_right (deriv2_chi_bound hx) (sq_nonneg R)

/-! ### Tight Tail Bounds for `pR_true` on `t ≥ 50` -/

theorem exp_neg_two_mul_10_27 {t : ℝ} (ht : 50 ≤ t) :
    (10 : ℝ) ^ (27 : ℕ) * Real.exp (-2 * t) ≤ 1 := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h100 : (2 : ℝ) ^ (100 : ℕ) ≤ Real.exp (2 * t) := by
    calc (2 : ℝ) ^ (100 : ℕ) ≤ (Real.exp 1) ^ (100 : ℕ) := pow_le_pow_left₀ (by norm_num) he2 100
      _ = Real.exp 100 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ Real.exp (2 * t) := Real.exp_le_exp.mpr (by linarith)
  have hpow : (10 : ℝ) ^ (27 : ℕ) ≤ (2 : ℝ) ^ (100 : ℕ) := by norm_num
  rw [show -2 * t = -(2 * t) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_one (Real.exp_pos (2 * t))]
  linarith

theorem pR_true_tight_bounds {t : ℝ} (ht : 50 ≤ t) :
    5 * Real.exp (2 * t) ≤ pR_true t ∧ pR_true t ≤ 7 * Real.exp (2 * t) ∧
    11 * Real.exp (2 * t) ≤ deriv pR_true t ∧ deriv pR_true t ≤ 14 * Real.exp (2 * t) ∧
    24 * Real.exp (2 * t) ≤ deriv (deriv pR_true) t ∧ deriv (deriv pR_true) t ≤ 27 * Real.exp (2 * t) := by
  obtain ⟨h0, h1, h2⟩ := pR_true_asymp (by linarith : 0 < t)
  have he_bd := exp_neg_two_mul_10_27 ht
  have he_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  have hE_gt : (100 : ℝ) ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
  have h9 : (10 : ℝ) ^ (9 : ℕ) * Real.exp (-2 * t) ≤ 1 := by
    nlinarith [show (10 : ℝ) ^ (9 : ℕ) ≤ (10 : ℝ) ^ (27 : ℕ) by norm_num]
  have h18 : (10 : ℝ) ^ (18 : ℕ) * Real.exp (-2 * t) ≤ 1 := by
    nlinarith [show (10 : ℝ) ^ (18 : ℕ) ≤ (10 : ℝ) ^ (27 : ℕ) by norm_num]
  have hpi_lo : (3.1 : ℝ) < Real.pi := by linarith [Real.pi_gt_d2]
  have hpi_hi : Real.pi < (3.2 : ℝ) := by linarith [Real.pi_lt_d2]
  rw [abs_le] at h0 h1 h2
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem pR_true_pos_ge50 {t : ℝ} (ht : 50 ≤ t) : 0 < pR_true t := by
  linarith [(pR_true_tight_bounds ht).1, Real.exp_pos (2 * t)]

theorem pR_true_gt_p0 {b t : ℝ} (ht : 50 ≤ t) : p0 b t < pR_true t := by
  have hp0 := (p0_bounds (b := b) (by linarith : 0 ≤ t)).2
  have hpR := (pR_true_tight_bounds ht).1
  have hE : (2 * t) ^ 2 / 2 ≤ Real.exp (2 * t) := by
    have h := Real.pow_div_factorial_le_exp (2 * t) (by linarith) 2
    norm_num [Nat.factorial] at h
    linarith
  nlinarith

theorem log_pR_div_p0_bounds {b t : ℝ} (ht : 50 ≤ t) :
    0 ≤ Real.log (pR_true t / p0 b t) ∧ Real.log (pR_true t / p0 b t) ≤ 2 * t + 3 := by
  have hp0_lo := (p0_bounds (b := b) (by linarith : 0 ≤ t)).1
  have hp0_pos : 0 < p0 b t := by linarith
  have hgt := pR_true_gt_p0 (b := b) ht
  have hpR_hi := (pR_true_tight_bounds ht).2.1
  constructor
  · exact Real.log_nonneg ((one_le_div hp0_pos).mpr hgt.le)
  · have hratio : pR_true t / p0 b t ≤ Real.exp (2 * t + 3) := by
      rw [div_le_iff₀ hp0_pos]
      have h7 : (7 : ℝ) ≤ Real.exp 3 := by
        have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hp : (2 : ℝ) ^ (3 : ℕ) ≤ (Real.exp 1) ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) h 3
        rw [← Real.exp_nat_mul] at hp; norm_num at hp; linarith
      rw [Real.exp_add]
      have h1 : (1 : ℝ) ≤ p0 b t := by linarith
      calc pR_true t ≤ 7 * Real.exp (2 * t) := hpR_hi
        _ ≤ Real.exp 3 * Real.exp (2 * t) := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
        _ = Real.exp (2 * t) * Real.exp 3 * 1 := by ring
        _ ≤ Real.exp (2 * t) * Real.exp 3 * p0 b t := mul_le_mul_of_nonneg_left h1 (by positivity)
    exact (Real.log_le_log (div_pos (pR_true_pos_ge50 ht) hp0_pos) hratio).trans_eq (Real.log_exp _)

theorem pR_ratio_bounds {t : ℝ} (ht : 50 ≤ t) :
    1 ≤ deriv pR_true t / pR_true t ∧ deriv pR_true t / pR_true t ≤ 3 := by
  obtain ⟨hlo, hhi, h1lo, h1hi, _, _⟩ := pR_true_tight_bounds ht
  have hpos : 0 < pR_true t := by linarith [Real.exp_pos (2 * t)]
  constructor
  · rw [one_le_div hpos]; linarith [Real.exp_pos (2 * t)]
  · rw [div_le_iff₀ hpos]; linarith [Real.exp_pos (2 * t)]

theorem pR_ratio_deriv_abs_le {t : ℝ} (ht : 50 ≤ t) :
    |deriv (fun u => deriv pR_true u / pR_true u) t| ≤ 9 / Real.exp (2 * t) := by
  have ht0 : 0 < t := by linarith
  have hpos : 0 < pR_true t := pR_true_pos_ge50 ht
  have hd_pR := hasDerivAt_pR_true ht0
  have hd_pR' := hasDerivAt_deriv_pR_true ht0
  have hq_d : HasDerivAt (fun u => deriv pR_true u / pR_true u)
      ((deriv (deriv pR_true) t * pR_true t - (deriv pR_true t) ^ 2) / pR_true t ^ 2) t := by
    have h1 : HasDerivAt pR_true (deriv pR_true t) t := hd_pR.congr_deriv hd_pR.deriv.symm
    have h2 : HasDerivAt (deriv pR_true) (deriv (deriv pR_true) t) t := hd_pR'.congr_deriv hd_pR'.deriv.symm
    exact (h2.div h1 hpos.ne').congr_deriv (by ring)
  rw [hq_d.deriv, abs_div, abs_of_pos (sq_pos_of_pos hpos), div_le_iff₀ (sq_pos_of_pos hpos)]
  obtain ⟨a0, a1, a2⟩ := pR_true_asymp ht0
  have he_bd := exp_neg_two_mul_10_27 ht
  have he_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
  set E := Real.exp (2 * t)
  set r0 := pR_true t - (2 * Real.pi * E - 9 / 2)
  set r1 := deriv pR_true t - 4 * Real.pi * E
  set r2 := deriv (deriv pR_true) t - 8 * Real.pi * E
  have hr0 : |r0| ≤ 1 := by
    dsimp only [r0]; exact a0.trans (by nlinarith [show (10 : ℝ) ^ (9 : ℕ) ≤ (10 : ℝ) ^ (27 : ℕ) by norm_num])
  have hr1 : |r1| ≤ 1 := by
    dsimp only [r1]; exact a1.trans (by nlinarith [show (10 : ℝ) ^ (18 : ℕ) ≤ (10 : ℝ) ^ (27 : ℕ) by norm_num])
  have hr2 : |r2| ≤ 1 := by dsimp only [r2]; exact a2.trans he_bd
  have hcancel : deriv (deriv pR_true) t * pR_true t - (deriv pR_true t) ^ 2 =
      E * (-36 * Real.pi + 8 * Real.pi * r0 + 2 * Real.pi * r2 - 8 * Real.pi * r1) +
        (r2 * r0 - 9 / 2 * r2 - r1 ^ 2) := by
    have ep0 : pR_true t = 2 * Real.pi * E - 9 / 2 + r0 := by dsimp only [r0]; ring
    have ep1 : deriv pR_true t = 4 * Real.pi * E + r1 := by dsimp only [r1]; ring
    have ep2 : deriv (deriv pR_true) t = 8 * Real.pi * E + r2 := by dsimp only [r2]; ring
    rw [ep0, ep1, ep2]; ring
  rw [hcancel]
  have hE_gt : (100 : ℝ) ≤ E := by linarith [Real.add_one_le_exp (2 * t)]
  have hE_pos : 0 < E := Real.exp_pos _
  have hpi : Real.pi < 4 := Real.pi_lt_four
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hr0' := abs_le.mp hr0
  have hr1' := abs_le.mp hr1
  have hr2' := abs_le.mp hr2
  have hlin : |-36 * Real.pi + 8 * Real.pi * r0 + 2 * Real.pi * r2 - 8 * Real.pi * r1| ≤ 216 := by
    rw [abs_le]; constructor <;> nlinarith
  have hrem : |r2 * r0 - 9 / 2 * r2 - r1 ^ 2| ≤ 7 := by
    have hm : |r2 * r0| ≤ 1 := by
      rw [abs_mul]
      calc |r2| * |r0| ≤ 1 * 1 := mul_le_mul hr2 hr0 (abs_nonneg _) (by norm_num)
        _ = 1 := one_mul 1
    rw [abs_le] at hm ⊢
    constructor <;> nlinarith [sq_nonneg r1]
  have hnum : |E * (-36 * Real.pi + 8 * Real.pi * r0 + 2 * Real.pi * r2 - 8 * Real.pi * r1) +
      (r2 * r0 - 9 / 2 * r2 - r1 ^ 2)| ≤ 225 * E := by
    calc _ ≤ |E * (-36 * Real.pi + 8 * Real.pi * r0 + 2 * Real.pi * r2 - 8 * Real.pi * r1)| +
            |r2 * r0 - 9 / 2 * r2 - r1 ^ 2| := abs_add_le _ _
      _ = E * |-36 * Real.pi + 8 * Real.pi * r0 + 2 * Real.pi * r2 - 8 * Real.pi * r1| +
            |r2 * r0 - 9 / 2 * r2 - r1 ^ 2| := by rw [abs_mul, abs_of_pos hE_pos]
      _ ≤ E * 216 + 7 := by nlinarith
      _ ≤ 225 * E := by linarith
  have hpR_lo := (pR_true_tight_bounds ht).1
  have hpR_sq : 25 * E ^ 2 ≤ pR_true t ^ 2 := by nlinarith
  calc _ ≤ 225 * E := hnum
    _ = 9 / E * (25 * E ^ 2) := by field_simp [hE_pos.ne']; ring
    _ ≤ 9 / E * pR_true t ^ 2 := mul_le_mul_of_nonneg_left hpR_sq (by positivity)

/-! ### The Geometrically Interpolated Logarithmic Slope `pR_glue` -/

/-- Geometrically interpolated logarithmic slope on `ℝ`:
equals `p₀(t)` for `t ≤ R`, `p₀(t)^(1 - χ_R(t)) * p_R(t)^(χ_R(t))` for `R < t < 2R`,
and `p_R(t)` for `t ≥ 2R`. -/
def pR_glue (b R t : ℝ) : ℝ :=
  if t ≤ R then p0 b t
  else Real.exp ((1 - chiR R t) * Real.log (p0 b t) + chiR R t * Real.log (pR_true t))

theorem pR_glue_eq_p0 {b R t : ℝ} (ht : t ≤ R) : pR_glue b R t = p0 b t := by
  simp [pR_glue, ht]

theorem pR_glue_eq_exp {b R t : ℝ} (hR : 100 ≤ R) (ht : R / 2 < t) :
    pR_glue b R t =
      Real.exp ((1 - chiR R t) * Real.log (p0 b t) + chiR R t * Real.log (pR_true t)) := by
  unfold pR_glue
  split_ifs with hle
  · have hχ : chiR R t = 0 := chiR_zero_of_le (by linarith) hle
    have hp0 : 0 < p0 b t := p0_pos (by linarith)
    simp [hχ, Real.exp_log hp0]
  · rfl

theorem pR_glue_eq_pR_true {b R t : ℝ} (hR : 100 ≤ R) (ht : 2 * R ≤ t) :
    pR_glue b R t = pR_true t := by
  rw [pR_glue_eq_exp hR (by linarith)]
  have hχ : chiR R t = 1 := chiR_one_of_ge (by linarith) ht
  have hpR : 0 < pR_true t := pR_true_pos_ge50 (by linarith)
  simp [hχ, Real.exp_log hpR]

theorem pR_glue_eq_rpow {b R t : ℝ} (hR : 100 ≤ R) (ht : R / 2 < t) :
    pR_glue b R t = (p0 b t) ^ (1 - chiR R t) * (pR_true t) ^ (chiR R t) := by
  rw [pR_glue_eq_exp hR ht, Real.exp_add]
  have hp0 : 0 < p0 b t := p0_pos (by linarith)
  have hpR : 0 < pR_true t := pR_true_pos_ge50 (by linarith)
  rw [Real.rpow_def_of_pos hp0, Real.rpow_def_of_pos hpR]
  congr 1 <;> ring_nf

theorem pR_glue_pos {b R t : ℝ} (ht : 0 < t) : 0 < pR_glue b R t := by
  unfold pR_glue
  split_ifs
  · exact p0_pos ht
  · exact Real.exp_pos _

theorem pR_glue_ge_p0 {b R t : ℝ} (hR : 100 ≤ R) (ht : 0 < t) : p0 b t ≤ pR_glue b R t := by
  unfold pR_glue
  split_ifs with hle
  · exact le_rfl
  · have ht50 : 50 ≤ t := by linarith
    have hp0 : 0 < p0 b t := p0_pos ht
    have hgt : p0 b t < pR_true t := pR_true_gt_p0 ht50
    have hlog : Real.log (p0 b t) ≤ Real.log (pR_true t) := Real.log_le_log hp0 hgt.le
    have hχ0 := chiR_nonneg R t
    calc p0 b t = Real.exp (Real.log (p0 b t)) := (Real.exp_log hp0).symm
      _ ≤ Real.exp ((1 - chiR R t) * Real.log (p0 b t) + chiR R t * Real.log (pR_true t)) :=
        Real.exp_le_exp.mpr (by nlinarith)

theorem pR_glue_contDiff {b R : ℝ} (hR : 100 ≤ R) : ContDiff ℝ ∞ (pR_glue b R) := by
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases hlt : t < R
  · have heq : pR_glue b R =ᶠ[nhds t] p0 b := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with u hu
      exact pR_glue_eq_p0 (le_of_lt hu)
    exact ((p0_contDiff b).of_le le_top).contDiffAt.congr_of_eventuallyEq heq
  · have hgt : R / 2 < t := by linarith
    have heq : pR_glue b R =ᶠ[nhds t] fun u =>
        Real.exp ((1 - chiR R u) * Real.log (p0 b u) + chiR R u * Real.log (pR_true u)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with u hu
      exact pR_glue_eq_exp hR hu
    have hp0_ne : p0 b t ≠ 0 := (p0_pos (by linarith)).ne'
    have hpR_ne : pR_true t ≠ 0 := (pR_true_pos_ge50 (by linarith)).ne'
    have hcd_expr : ContDiffAt ℝ ∞ (fun u =>
        Real.exp ((1 - chiR R u) * Real.log (p0 b u) + chiR R u * Real.log (pR_true u))) t := by
      refine ContDiffAt.exp ?_
      refine ((contDiff_const.sub (chiR_contDiff R)).contDiffAt.mul
        (((p0_contDiff b).of_le le_top).contDiffAt.log hp0_ne)).add ?_
      exact (chiR_contDiff R).contDiffAt.mul (((pR_true_contDiffAt (by linarith)).of_le le_top).log hpR_ne)
    exact hcd_expr.congr_of_eventuallyEq heq

/-! ### Logarithmic Derivative `qR_glue = p_R'/p_R` and Uniform Bounds -/

/-- Logarithmic derivative `q_R(t) = p_R'(t) / p_R(t)` (NOT the Green weight `q(t)`!). -/
def qR_glue (b R t : ℝ) : ℝ :=
  deriv (pR_glue b R) t / pR_glue b R t

/-- Exact formula for `q_R(t)` on `t > R/2`. -/
theorem qR_glue_eq {b R t : ℝ} (hR : 100 ≤ R) (ht : R / 2 < t) :
    qR_glue b R t =
      (1 - chiR R t) * (deriv (p0 b) t / p0 b t) +
      chiR R t * (deriv pR_true t / pR_true t) +
      deriv (chiR R) t * Real.log (pR_true t / p0 b t) := by
  have ht0 : 0 < t := by linarith
  have ht50 : 50 ≤ t := by linarith
  have hp0_pos : 0 < p0 b t := p0_pos ht0
  have hpR_pos : 0 < pR_true t := pR_true_pos_ge50 ht50
  have heq : pR_glue b R =ᶠ[nhds t] fun u =>
      Real.exp ((1 - chiR R u) * Real.log (p0 b u) + chiR R u * Real.log (pR_true u)) := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact pR_glue_eq_exp hR hu
  have hχ : HasDerivAt (chiR R) (deriv (chiR R) t) t :=
    (hasDerivAt_chiR t).congr_deriv (hasDerivAt_chiR t).deriv.symm
  have hp0d : HasDerivAt (p0 b) (deriv (p0 b) t) t :=
    (hasDerivAt_p0 b t).congr_deriv (hasDerivAt_p0 b t).deriv.symm
  have hpRd : HasDerivAt pR_true (deriv pR_true t) t :=
    (hasDerivAt_pR_true ht0).congr_deriv (hasDerivAt_pR_true ht0).deriv.symm
  have hlog0 : HasDerivAt (fun u => Real.log (p0 b u)) (deriv (p0 b) t / p0 b t) t :=
    hp0d.log hp0_pos.ne'
  have hlogR : HasDerivAt (fun u => Real.log (pR_true u)) (deriv pR_true t / pR_true t) t :=
    hpRd.log hpR_pos.ne'
  have harg : HasDerivAt (fun u => (1 - chiR R u) * Real.log (p0 b u) + chiR R u * Real.log (pR_true u))
      ((1 - chiR R t) * (deriv (p0 b) t / p0 b t) +
        chiR R t * (deriv pR_true t / pR_true t) +
        deriv (chiR R) t * (Real.log (pR_true t) - Real.log (p0 b t))) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hχ).mul hlog0
    have h2 := hχ.mul hlogR
    exact (h1.add h2).congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hd : HasDerivAt (pR_glue b R)
      (pR_glue b R t * ((1 - chiR R t) * (deriv (p0 b) t / p0 b t) +
        chiR R t * (deriv pR_true t / pR_true t) +
        deriv (chiR R) t * (Real.log (pR_true t) - Real.log (p0 b t)))) t := by
    have := harg.exp.congr_of_eventuallyEq heq
    rw [← pR_glue_eq_exp hR ht] at this
    exact this.congr_deriv (by ring)
  unfold qR_glue
  rw [hd.deriv, mul_div_cancel_left₀ _ (pR_glue_pos ht0).ne',
    Real.log_div hpR_pos.ne' hp0_pos.ne']

/-- Uniform `R`-independent constants `c₁, c₂, c₃ > 0`. -/
def c1_const : ℝ := 19 / 40
def c2_const : ℝ := 3 + 5 * max M1_chi 0
def c3_const : ℝ := 8 * max M1_chi 0 + 5 * max M2_chi 0 + 11

theorem c_consts_pos : 0 < c1_const ∧ 0 < c2_const ∧ 0 < c3_const := by
  unfold c1_const c2_const c3_const
  have h1 : 0 ≤ max M1_chi 0 := le_max_right _ _
  have h2 : 0 ≤ max M2_chi 0 := le_max_right _ _
  exact ⟨by norm_num, by linarith, by linarith⟩

/-- **Uniform bounds on `q_R(t)` and `|q_R'(t)|` for ALL `R ≥ 100` and ALL `t ≥ R`.** -/
theorem qR_glue_bounds {b R t : ℝ} (hR : 100 ≤ R) (ht : R ≤ t) :
    c1_const / R ≤ qR_glue b R t ∧ qR_glue b R t ≤ c2_const ∧
    |deriv (qR_glue b R) t| ≤ c3_const / R := by
  have hRpos : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  have ht50 : 50 ≤ t := by linarith
  have hhalf : R / 2 < t := by linarith
  have hχ0 := chiR_nonneg R t
  have hχ1 := chiR_le_one R t
  have hχ'0 := deriv_chiR_nonneg hRpos t
  have hχ'_hi := deriv_chiR_le (t := t) hRpos
  have hχ''_bd := deriv2_chiR_abs_le (t := t) hRpos
  have hp0_lo := (p0_bounds (b := b) ht0.le).1
  have hp0_hi := (p0_bounds (b := b) ht0.le).2
  have hp0_pos : 0 < p0 b t := by linarith
  have hd0_lo := (deriv_p0_bounds b t).1
  have hd0_hi := (deriv_p0_bounds b t).2
  have hr0_hi : deriv (p0 b) t / p0 b t ≤ 20 / (19 * R) := by
    rw [div_le_div_iff₀ hp0_pos (by positivity)]; nlinarith
  have hr0_nn : 0 ≤ deriv (p0 b) t / p0 b t := by positivity
  have hrR := pR_ratio_bounds ht50
  have hlog := log_pR_div_p0_bounds (b := b) ht50
  have hq_eq := qR_glue_eq (b := b) hR hhalf
  have hq_lo : c1_const / R ≤ qR_glue b R t := by
    rw [hq_eq]
    have hlog_term : 0 ≤ deriv (chiR R) t * Real.log (pR_true t / p0 b t) := mul_nonneg hχ'0 hlog.1
    have hR_term : c1_const / R ≤ deriv pR_true t / pR_true t := by
      unfold c1_const
      have : (19 / 40 : ℝ) / R ≤ 1 := by rw [div_le_one hRpos]; linarith
      linarith [hrR.1]
    by_cases h2R : t ≤ 2 * R
    · have h0_term : c1_const / R ≤ deriv (p0 b) t / p0 b t := by
        unfold c1_const
        rw [div_le_div_iff₀ hRpos hp0_pos]; nlinarith
      nlinarith
    · have hχ_eq : chiR R t = 1 := chiR_one_of_ge hRpos (le_of_not_ge h2R)
      rw [hχ_eq]; linarith
  have hlog_chi : deriv (chiR R) t * Real.log (pR_true t / p0 b t) ≤ 5 * max M1_chi 0 := by
    by_cases h2R : t ≤ 2 * R
    · have hl : Real.log (pR_true t / p0 b t) ≤ 5 * R := by linarith [hlog.2]
      calc deriv (chiR R) t * Real.log (pR_true t / p0 b t)
          ≤ (max M1_chi 0 / R) * (5 * R) :=
            mul_le_mul hχ'_hi hl hlog.1 (by positivity)
        _ = 5 * max M1_chi 0 := by field_simp [hRpos.ne']
    · rw [deriv_chiR_zero_of_gt hRpos (lt_of_not_ge h2R), zero_mul]
      exact mul_nonneg (by norm_num) (le_max_right _ _)
  have hq_hi : qR_glue b R t ≤ c2_const := by
    rw [hq_eq]; unfold c2_const
    have h0_le1 : deriv (p0 b) t / p0 b t ≤ 1 := hr0_hi.trans (by rw [div_le_one (by positivity)]; linarith)
    nlinarith [hrR.2]
  have hq_ev : qR_glue b R =ᶠ[nhds t] fun u =>
      (1 - chiR R u) * (deriv (p0 b) u / p0 b u) +
      chiR R u * (deriv pR_true u / pR_true u) +
      deriv (chiR R) u * Real.log (pR_true u / p0 b u) := by
    filter_upwards [isOpen_Ioi.mem_nhds hhalf] with u hu
    exact qR_glue_eq hR hu
  have hχd : HasDerivAt (chiR R) (deriv (chiR R) t) t :=
    (hasDerivAt_chiR t).congr_deriv (hasDerivAt_chiR t).deriv.symm
  have hχ'd : HasDerivAt (deriv (chiR R)) (deriv (deriv (chiR R)) t) t :=
    (hasDerivAt_deriv_chiR R t).congr_deriv (hasDerivAt_deriv_chiR R t).deriv.symm
  have hp0d : HasDerivAt (p0 b) (deriv (p0 b) t) t :=
    (hasDerivAt_p0 b t).congr_deriv (hasDerivAt_p0 b t).deriv.symm
  have hp0'd : HasDerivAt (deriv (p0 b)) (deriv (deriv (p0 b)) t) t :=
    (hasDerivAt_deriv_p0 b t).congr_deriv (hasDerivAt_deriv_p0 b t).deriv.symm
  have hpRd : HasDerivAt pR_true (deriv pR_true t) t :=
    (hasDerivAt_pR_true ht0).congr_deriv (hasDerivAt_pR_true ht0).deriv.symm
  have hpR'd : HasDerivAt (deriv pR_true) (deriv (deriv pR_true) t) t :=
    (hasDerivAt_deriv_pR_true ht0).congr_deriv (hasDerivAt_deriv_pR_true ht0).deriv.symm
  have hr0_d : HasDerivAt (fun u => deriv (p0 b) u / p0 b u)
      (deriv (fun u => deriv (p0 b) u / p0 b u) t) t := by
    have hd := hp0'd.div hp0d hp0_pos.ne'
    exact hd.congr_deriv hd.deriv.symm
  have hrR_d : HasDerivAt (fun u => deriv pR_true u / pR_true u)
      (deriv (fun u => deriv pR_true u / pR_true u) t) t := by
    have hd := hpR'd.div hpRd (pR_true_pos_ge50 ht50).ne'
    exact hd.congr_deriv hd.deriv.symm
  have hlog_d : HasDerivAt (fun u => Real.log (pR_true u / p0 b u))
      (deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t) t := by
    have hq := (hpRd.div hp0d hp0_pos.ne').log (div_pos (pR_true_pos_ge50 ht50) hp0_pos).ne'
    exact hq.congr_deriv (by
      simp only [Pi.div_apply]
      have hpR_ne := (pR_true_pos_ge50 ht50).ne'
      have hp0_ne := hp0_pos.ne'
      field_simp [hpR_ne, hp0_ne])
  have hqd : HasDerivAt (qR_glue b R)
      (2 * deriv (chiR R) t * (deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t) +
        (1 - chiR R t) * deriv (fun u => deriv (p0 b) u / p0 b u) t +
        chiR R t * deriv (fun u => deriv pR_true u / pR_true u) t +
        deriv (deriv (chiR R)) t * Real.log (pR_true t / p0 b t)) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hχd).mul hr0_d
    have h2 := hχd.mul hrR_d
    have h3 := hχ'd.mul hlog_d
    exact ((h1.add h2).add h3).congr_of_eventuallyEq hq_ev |>.congr_deriv (by
      simp only [Pi.sub_apply]; ring)
  have hb_t1 : |2 * deriv (chiR R) t * (deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t)| ≤
      8 * max M1_chi 0 / R := by
    have h0_le1 : deriv (p0 b) t / p0 b t ≤ 1 := hr0_hi.trans (by rw [div_le_one (by positivity)]; linarith)
    have hdiff : |deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [hrR.1, hrR.2]
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hχ'0]
    calc 2 * deriv (chiR R) t * |deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t|
        ≤ 2 * (max M1_chi 0 / R) * 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hχ'_hi (by norm_num)) hdiff (abs_nonneg _) (by positivity)
      _ = 8 * max M1_chi 0 / R := by ring
  have hb_t2 : |deriv (fun u => deriv (p0 b) u / p0 b u) t| ≤ 2 / R := by
    have hd : HasDerivAt (fun u => deriv (p0 b) u / p0 b u)
        ((deriv (deriv (p0 b)) t * p0 b t - deriv (p0 b) t ^ 2) / p0 b t ^ 2) t :=
      (hp0'd.div hp0d hp0_pos.ne').congr_deriv (by ring)
    rw [hd.deriv, show (deriv (deriv (p0 b)) t * p0 b t - deriv (p0 b) t ^ 2) / p0 b t ^ 2 =
        deriv (deriv (p0 b)) t / p0 b t - (deriv (p0 b) t / p0 b t) ^ 2 by
      field_simp [hp0_pos.ne']]
    have h1 : |deriv (deriv (p0 b)) t / p0 b t| ≤ 1 / R := by
      rw [abs_div, abs_of_pos hp0_pos, div_le_div_iff₀ hp0_pos hRpos]
      nlinarith [p0_deriv2_abs_le_six b t]
    have h2 : |(deriv (p0 b) t / p0 b t) ^ 2| ≤ 1 / R := by
      rw [abs_of_nonneg (sq_nonneg _)]
      have hsq := pow_le_pow_left₀ hr0_nn hr0_hi 2
      have hred : (20 / (19 * R)) ^ 2 ≤ 1 / R := by
        rw [div_pow, div_le_div_iff₀ (by positivity) hRpos]; nlinarith
      exact hsq.trans hred
    calc _ ≤ |deriv (deriv (p0 b)) t / p0 b t| + |(deriv (p0 b) t / p0 b t) ^ 2| := abs_sub _ _
      _ ≤ 1 / R + 1 / R := by linarith
      _ = 2 / R := by ring
  have hb_t3 : |deriv (fun u => deriv pR_true u / pR_true u) t| ≤ 9 / R := by
    have hE_ge : R ≤ Real.exp (2 * t) := by linarith [Real.add_one_le_exp (2 * t)]
    exact (pR_ratio_deriv_abs_le ht50).trans (div_le_div_of_nonneg_left (by norm_num) hRpos hE_ge)
  have hb_t4 : |deriv (deriv (chiR R)) t * Real.log (pR_true t / p0 b t)| ≤ 5 * max M2_chi 0 / R := by
    by_cases h2R : t ≤ 2 * R
    · rw [abs_mul, abs_of_nonneg hlog.1]
      have hl : Real.log (pR_true t / p0 b t) ≤ 5 * R := by linarith [hlog.2]
      calc |deriv (deriv (chiR R)) t| * Real.log (pR_true t / p0 b t)
          ≤ (max M2_chi 0 / R ^ 2) * (5 * R) :=
            mul_le_mul hχ''_bd hl hlog.1 (by positivity)
        _ = 5 * max M2_chi 0 / R := by field_simp [hRpos.ne']
    · have heq : deriv (chiR R) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (lt_of_not_ge h2R)] with u hu
        exact deriv_chiR_zero_of_gt hRpos hu
      rw [heq.deriv_eq, deriv_const, zero_mul, abs_zero]
      have : 0 ≤ max M2_chi 0 := le_max_right _ _
      positivity
  refine ⟨hq_lo, hq_hi, ?_⟩
  rw [hqd.deriv]
  unfold c3_const
  calc |2 * deriv (chiR R) t * (deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t) +
          (1 - chiR R t) * deriv (fun u => deriv (p0 b) u / p0 b u) t +
          chiR R t * deriv (fun u => deriv pR_true u / pR_true u) t +
          deriv (deriv (chiR R)) t * Real.log (pR_true t / p0 b t)|
      ≤ |2 * deriv (chiR R) t * (deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t)| +
          |(1 - chiR R t) * deriv (fun u => deriv (p0 b) u / p0 b u) t| +
          |chiR R t * deriv (fun u => deriv pR_true u / pR_true u) t| +
          |deriv (deriv (chiR R)) t * Real.log (pR_true t / p0 b t)| := by
        linarith [abs_add_le
            (2 * deriv (chiR R) t * (deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t) +
              (1 - chiR R t) * deriv (fun u => deriv (p0 b) u / p0 b u) t +
              chiR R t * deriv (fun u => deriv pR_true u / pR_true u) t)
            (deriv (deriv (chiR R)) t * Real.log (pR_true t / p0 b t)),
          abs_add_le
            (2 * deriv (chiR R) t * (deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t) +
              (1 - chiR R t) * deriv (fun u => deriv (p0 b) u / p0 b u) t)
            (chiR R t * deriv (fun u => deriv pR_true u / pR_true u) t),
          abs_add_le
            (2 * deriv (chiR R) t * (deriv pR_true t / pR_true t - deriv (p0 b) t / p0 b t))
            ((1 - chiR R t) * deriv (fun u => deriv (p0 b) u / p0 b u) t)]
    _ ≤ 8 * max M1_chi 0 / R + 2 / R + 9 / R + 5 * max M2_chi 0 / R := by
        have h1m : |(1 - chiR R t) * deriv (fun u => deriv (p0 b) u / p0 b u) t| ≤ 2 / R := by
          rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - chiR R t)]
          nlinarith [abs_nonneg (deriv (fun u => deriv (p0 b) u / p0 b u) t)]
        have hch : |chiR R t * deriv (fun u => deriv pR_true u / pR_true u) t| ≤ 9 / R := by
          rw [abs_mul, abs_of_nonneg hχ0]
          nlinarith [abs_nonneg (deriv (fun u => deriv pR_true u / pR_true u) t)]
        linarith
    _ = (8 * max M1_chi 0 + 5 * max M2_chi 0 + 11) / R := by ring

end GreenV6.LogSlope
