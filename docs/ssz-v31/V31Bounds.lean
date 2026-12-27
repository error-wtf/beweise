import V31Field
open MeasureTheory Set
namespace SSZ.V31
noncomputable section

theorem outer_exact :
    (∫ t : ℝ in (0:ℝ)..1, t^4*Real.exp (-t)) = 24 - 65 / Real.exp 1 := by
  let f := fun t : ℝ => -(t^4+4*t^3+12*t^2+24*t+24)*Real.exp (-t)
  have he (t : ℝ) : HasDerivAt f (t^4*Real.exp (-t)) t := by
    unfold f
    convert (((((((hasDerivAt_pow 4 t).add ((hasDerivAt_pow 3 t).const_mul 4)).add
      ((hasDerivAt_pow 2 t).const_mul 12)).add ((hasDerivAt_id' t).const_mul 24)).add_const 24).neg).mul
      ((hasDerivAt_id' t).neg.exp)) using 1
    norm_num
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => he x)
    (by exact (by fun_prop : Continuous (fun t : ℝ => t^4*Real.exp (-t))).intervalIntegrable _ _)]
  unfold f
  rw [Real.exp_neg]
  norm_num
  ring

def trial := 16/(27*Real.exp 1)+(24-65/Real.exp 1)/16

theorem trial_bounds : 0 < trial ∧ trial < 16/(27*Real.exp 1)+1/80 := by
  have hp := Real.exp_pos 1
  unfold trial
  constructor <;> field_simp <;> linarith [Real.exp_one_lt_d9, Real.exp_one_gt_d9]

theorem trial_radius {A B : ℝ} (ha : 0 < A) (hb : 0 < B) :
    let r := Real.sqrt B/Real.sqrt A
    (A*r+B/r)/2 = Real.sqrt (A*B) := by
  dsimp
  have hp := Real.sqrt_pos.mpr ha
  have hq := Real.sqrt_pos.mpr hb
  rw [Real.sqrt_mul ha.le]
  field_simp
  nlinarith [congrArg (fun x => x*B) (Real.sq_sqrt ha.le),
    congrArg (fun x => x*A) (Real.sq_sqrt hb.le)]

theorem trial_upper {K : ℝ} (h : ∀ r : ℝ, 0 < r → K ≤ (25/36*r+trial/r)/2) :
    K ≤ Real.sqrt (25/36*trial) ∧ Real.sqrt (25/36*trial) <
      Real.sqrt (25/36*(16/(27*Real.exp 1)+1/80)) := by
  have ha : (0:ℝ)<25/36 := by norm_num
  have hb := trial_bounds.1
  exact ⟨(h _ (div_pos (Real.sqrt_pos.mpr hb) (Real.sqrt_pos.mpr ha))).trans_eq
    (trial_radius ha hb),Real.sqrt_lt_sqrt (by positivity)
    (mul_lt_mul_of_pos_left trial_bounds.2 ha)⟩

theorem crossing_lower {K R : ℝ} (hr : 0 < R)
    (h : R/2 + 8/(27*R*(Real.exp 1)^2) ≤ K) :
    4/(3*Real.sqrt 3*Real.exp 1) ≤ K := by
  apply le_trans _ h
  have hp := Real.exp_pos 1
  have ht := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<3)
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  rw [show 4/(3*Real.sqrt 3*Real.exp 1) = 4*Real.sqrt 3/(9*Real.exp 1) by field_simp; linarith]
  field_simp
  nlinarith only [sq_nonneg (9*R*Real.exp 1-4*Real.sqrt 3),hs]
end
end SSZ.V31
