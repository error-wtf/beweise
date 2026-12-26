import Mathlib
import LogSlopeInterpolation
import CountermodelSchurPositivity
import GreenOrientationNoGo

/-!
# Revision 6 — Local Green Positivity for the Glued Profile `pR_glue`

Proves unconditionally (zero `sorry`, standard axioms only) that for ALL `R ≥ R0_green`
(an explicit `R`-independent threshold built from `c₁, c₂, c₃`), ALL `b : ℝ`,
ALL `0 < β ≤ 1/2`, and ALL `t > 0`:
- `P_glue b R t = pR_glue b R t * qR_glue b R t > 0` (and `≥ 19` on `[0, R]`),
- `P_glue b R t < 22` on `[0, 1/2]`,
- `T_glue b R t ≥ 38 * t - c₂ - c₃ / c₁` for `t ≥ R`,
- `T_glue b R t > 27 * t` for ALL `t > 0`,
- `G_beta_glue b R β t > 0` using the **original** Revision 3/4/5 correction `A = 10, L = 1`,
- Both 2×2 Hermitian local Green matrices `H₊(t)` and `H₋(t)` are **strictly positive definite**
  for ALL `t > 0`, and remain strictly positive definite under any global positive rescaling
  `θ ↦ exp(C) * θ` (which shifts `Φ ↦ Φ - C` without changing `p, P, T, G_β`).
-/

noncomputable section
namespace GreenV6.GluedPos

open Real Set Filter
open scoped Topology ContDiff
open GreenV5.DoubleExp GreenV5.Orientation GreenV5.Schur
open GreenV6.ThetaTail GreenV6.LogSlope

/-- `P_R(t) = p_R'(t) = Φ_R''(t)` for the glued logarithmic slope. -/
def P_glue (b R t : ℝ) : ℝ :=
  deriv (pR_glue b R) t

/-- `T_R(t) = 2 p_R(t) - P_R'(t) / P_R(t)` for the glued logarithmic slope. -/
def T_glue (b R t : ℝ) : ℝ :=
  2 * pR_glue b R t - deriv (P_glue b R) t / P_glue b R t

/-- Explicit `R`-independent threshold ensuring `38 t - c₂ - c₃ / c₁ > 27 t` for all `t ≥ R`. -/
def R0_green : ℝ :=
  max 100 (c2_const + c3_const / c1_const + 1)

theorem R0_green_ge_100 : 100 ≤ R0_green := le_max_left _ _

theorem R0_green_gt_margin : c2_const + c3_const / c1_const < R0_green := by
  unfold R0_green
  exact lt_of_lt_of_le (by linarith) (le_max_right _ _)

/-- Exact agreement `P_glue = P_fn b 0` on `(-∞, R)`. -/
theorem P_glue_eq_P0 {b R t : ℝ} (ht : t < R) : P_glue b R t = P_fn b 0 t := by
  have heq : pR_glue b R =ᶠ[nhds t] deriv (Phi b 0) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
    exact pR_glue_eq_p0 (le_of_lt hu)
  unfold P_glue P_fn
  exact heq.deriv_eq

/-- Exact agreement `T_glue = T_fn b 0` on `(-∞, R)`. -/
theorem T_glue_eq_T0 {b R t : ℝ} (ht : t < R) : T_glue b R t = T_fn b 0 t := by
  have hp : pR_glue b R t = deriv (Phi b 0) t := pR_glue_eq_p0 ht.le
  have hP_ev : P_glue b R =ᶠ[nhds t] P_fn b 0 := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with u hu
    exact P_glue_eq_P0 hu
  unfold T_glue T_fn
  rw [hp, hP_ev.self_of_nhds, hP_ev.deriv_eq]

/-- Exact identity `P_R(t) = p_R(t) * q_R(t)` for all `t > 0`. -/
theorem P_glue_eq_p_mul_q {b R t : ℝ} (ht : 0 < t) :
    P_glue b R t = pR_glue b R t * qR_glue b R t := by
  unfold P_glue qR_glue
  exact (mul_div_cancel₀ _ (pR_glue_pos ht).ne').symm

/-- Strict positivity `P_glue b R t > 0` for ALL `R ≥ 100` and ALL `t > 0`. -/
theorem P_glue_pos {b R t : ℝ} (hR : 100 ≤ R) (ht : 0 < t) : 0 < P_glue b R t := by
  by_cases hlt : t < R
  · rw [P_glue_eq_P0 hlt]
    exact lt_of_lt_of_le (by norm_num) (P_fn_ge_19 (le_refl 0) t)
  · rw [P_glue_eq_p_mul_q ht]
    have hq_lo := (qR_glue_bounds (b := b) hR (le_of_not_gt hlt)).1
    have hc1 := c_consts_pos.1
    have hq_pos : 0 < qR_glue b R t := lt_of_lt_of_le (div_pos hc1 (by linarith)) hq_lo
    exact mul_pos (pR_glue_pos ht) hq_pos

/-- Exact bound `P_glue b R t < 22` on `[0, 1/2]` for all `R ≥ 100`. -/
theorem P_glue_lt_22 {b R t : ℝ} (hR : 100 ≤ R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    P_glue b R t < 22 := by
  rw [P_glue_eq_P0 (by linarith : t < R)]
  exact P_fn_lt_22 (by norm_num : (0 : ℝ) ≤ 1 / 4) ht0 ht1

/-- Exact identity `T_R(t) = 2 p_R(t) - q_R(t) - q_R'(t) / q_R(t)` for `R ≥ 100`, `t ≥ R`. -/
theorem T_glue_eq {b R t : ℝ} (hR : 100 ≤ R) (ht : R ≤ t) :
    T_glue b R t = 2 * pR_glue b R t - qR_glue b R t - deriv (qR_glue b R) t / qR_glue b R t := by
  have ht0 : 0 < t := by linarith
  have hp_pos : 0 < pR_glue b R t := pR_glue_pos ht0
  have hq_lo := (qR_glue_bounds (b := b) hR ht).1
  have hq_pos : 0 < qR_glue b R t := lt_of_lt_of_le (div_pos c_consts_pos.1 (by linarith)) hq_lo
  have hP_ev : P_glue b R =ᶠ[nhds t] fun u => pR_glue b R u * qR_glue b R u := by
    filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
    exact P_glue_eq_p_mul_q hu
  have hp_cd : DifferentiableAt ℝ (pR_glue b R) t :=
    ((pR_glue_contDiff (b := b) hR).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by simp) t
  have hq_cd : DifferentiableAt ℝ (qR_glue b R) t := by
    have hp'_cd_all : ContDiff ℝ ∞ (deriv (pR_glue b R)) :=
      contDiff_infty.mpr fun n =>
        ContDiff.deriv' (n := n)
          ((pR_glue_contDiff (b := b) hR).of_le (by exact_mod_cast le_top : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))
    have hp'_cd : DifferentiableAt ℝ (deriv (pR_glue b R)) t :=
      (hp'_cd_all.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by simp) t
    exact hp'_cd.div hp_cd hp_pos.ne'
  have hPd : HasDerivAt (P_glue b R)
      (deriv (pR_glue b R) t * qR_glue b R t + pR_glue b R t * deriv (qR_glue b R) t) t :=
    (hp_cd.hasDerivAt.mul hq_cd.hasDerivAt).congr_of_eventuallyEq hP_ev
  unfold T_glue
  rw [hPd.deriv, P_glue_eq_p_mul_q ht0]
  have hp' : deriv (pR_glue b R) t = pR_glue b R t * qR_glue b R t := by
    unfold qR_glue; exact (mul_div_cancel₀ _ hp_pos.ne').symm
  rw [hp']
  field_simp [hp_pos.ne', hq_pos.ne']
  ring

/-- Key lower bound `T_R(t) ≥ 38 t - c₂ - c₃ / c₁` for ALL `R ≥ 100` and ALL `t ≥ R`. -/
theorem T_glue_ge_38t {b R t : ℝ} (hR : 100 ≤ R) (ht : R ≤ t) :
    38 * t - c2_const - c3_const / c1_const ≤ T_glue b R t := by
  have hRpos : 0 < R := by linarith
  have ht0 : 0 < t := by linarith
  have hp_ge : 19 * t ≤ pR_glue b R t :=
    (p0_bounds (b := b) ht0.le).1.trans (pR_glue_ge_p0 hR ht0)
  obtain ⟨hq_lo, hq_hi, hq'_bd⟩ := qR_glue_bounds (b := b) hR ht
  have hc1 := c_consts_pos.1
  have hq_pos : 0 < qR_glue b R t := lt_of_lt_of_le (div_pos hc1 hRpos) hq_lo
  have hratio : deriv (qR_glue b R) t / qR_glue b R t ≤ c3_const / c1_const := by
    calc deriv (qR_glue b R) t / qR_glue b R t
        ≤ |deriv (qR_glue b R) t| / qR_glue b R t :=
          div_le_div_of_nonneg_right (le_abs_self _) hq_pos.le
      _ ≤ (c3_const / R) / (c1_const / R) :=
          div_le_div₀ (div_nonneg c_consts_pos.2.2.le hRpos.le) hq'_bd (div_pos hc1 hRpos) hq_lo
      _ = c3_const / c1_const := by field_simp [hRpos.ne', hc1.ne']
  rw [T_glue_eq hR ht]
  linarith

/-- **Global `T_R(t) > 27 t` for ALL `R ≥ R0_green` and ALL `t > 0`.** -/
theorem T_glue_gt_27t {b R t : ℝ} (hR : R0_green ≤ R) (ht : 0 < t) :
    27 * t < T_glue b R t := by
  by_cases hlt : t < R
  · rw [T_glue_eq_T0 hlt]
    exact T_fn_gt_27 (le_refl 0) ht
  · have hge : R ≤ t := le_of_not_gt hlt
    have h38 := T_glue_ge_38t (b := b) (R0_green_ge_100.trans hR) hge
    have hm := R0_green_gt_margin
    linarith

/-- Schur complement `G_β(t)` evaluated on the glued profile with original `A = 10, L = 1`. -/
def G_beta_glue (b R β t : ℝ) : ℝ :=
  (1 + corrK β t) * (T_glue b R t - 4 * β) + corrK' β t -
    P_glue b R t * (corrK β t) ^ 2 / (2 * β)

/-- **Unconditional Schur positivity `G_β(t) > 0` for ALL `R ≥ R0_green`, `0 < β ≤ 1/2`, `t > 0`.** -/
theorem G_beta_glue_pos_all {b R β t : ℝ}
    (hR : R0_green ≤ R) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (ht : 0 < t) :
    0 < G_beta_glue b R β t := by
  have hR100 : 100 ≤ R := R0_green_ge_100.trans hR
  by_cases hle : t ≤ β
  · have hltR : t < R := by linarith
    unfold G_beta_glue
    rw [T_glue_eq_T0 hltR, P_glue_eq_P0 hltR]
    exact G_beta_pos_all (le_refl 0) (by norm_num) hβ0 hβ1 ht
  · have hlt : β < t := not_le.mp hle
    have hk0 : corrK β t = 0 := by simp [corrK, hle]
    have hk'0 : corrK' β t = 0 := by simp [corrK', not_lt.mpr hlt.le]
    have hT := T_glue_gt_27t (b := b) hR ht
    unfold G_beta_glue
    rw [hk0, hk'0]
    simp only [add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, sub_zero]
    linarith

/-- **Both 2×2 Hermitian local Green matrices `H₊(t)` and `H₋(t)` are strictly positive definite**
for ALL `R ≥ R0_green`, ALL `b : ℝ`, ALL `0 < β ≤ 1/2`, ALL `t > 0`, and ANY constant shift `C : ℝ`
(corresponding to global positive rescaling `θ ↦ exp(-C) * θ`)! -/
theorem H_plus_and_H_minus_glue_posDef {b R β t C : ℝ} (Phi_val : ℝ)
    (hR : R0_green ≤ R) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (ht : 0 < t) :
    let q := Real.exp (2 * (Phi_val + C) - 2 * β * t)
    let P := P_glue b R t
    let T := T_glue b R t
    let k := corrK β t
    let k' := corrK' β t
    (∀ v₁ v₂ : ℂ, (v₁ ≠ 0 ∨ v₂ ≠ 0) →
      0 < hermForm (q * (2 * β)) (q * (T / P)) 0 v₁ v₂) ∧
    (∀ v₁ v₂ : ℂ, (v₁ ≠ 0 ∨ v₂ ≠ 0) →
      0 < hermForm (q * (2 * β)) (q * (((1 + k) * (T - 4 * β) + k') / P))
        (Complex.I * ((q * k : ℝ) : ℂ)) v₁ v₂) := by
  dsimp only
  have hq : 0 < Real.exp (2 * (Phi_val + C) - 2 * β * t) := Real.exp_pos _
  have hP : 0 < P_glue b R t := P_glue_pos (R0_green_ge_100.trans hR) ht
  have hT : 0 < T_glue b R t := lt_trans (by positivity) (T_glue_gt_27t hR ht)
  have hG : 0 < G_beta_glue b R β t := G_beta_glue_pos_all hR hβ0 hβ1 ht
  exact ⟨right_matrix_posDef hq hβ0 hT hP, left_matrix_posDef hq hβ0 hP hG⟩

end GreenV6.GluedPos
