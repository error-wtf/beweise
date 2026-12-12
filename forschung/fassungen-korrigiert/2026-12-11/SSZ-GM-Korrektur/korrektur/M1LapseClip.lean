import korrektur.M1Abschneiden

noncomputable section
open MeasureTheory Set Filter SSZPaper.Korrektur.Analytic
open scoped Topology NNReal
namespace SSZ.M1

def cappedHalfExp (b t : ℝ) : ℝ := Real.exp (min t b / 2) - 1
def cappedSlope (b t : ℝ) : ℝ := if t < b then Real.exp (t/2)/2 else 0

theorem integral_cappedSlope (b : ℝ) (hb : 0 ≤ b) (t : ℝ) :
    (∫ s in 0..t, cappedSlope b s) = cappedHalfExp b t := by
  let f := fun s : ℝ => Real.exp (s/2)/2
  have H (v : ℝ) : (∫ s in 0..v, f s) = Real.exp (v/2)-1 := by
    have hc : Continuous f := by unfold f; fun_prop
    simpa only [zero_div, Real.exp_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := v) (fun x _ => hasDerivAt_exp_half x) (hc.intervalIntegrable _ _)
  by_cases ht : t ≤ b
  · rw [cappedHalfExp, min_eq_left ht, ← H]
    apply intervalIntegral.integral_congr_uIoo
    intro x hx
    have h : x < b := hx.2.trans_le (max_le hb ht)
    simp [cappedSlope, h, f]
  · have hb' : b ≤ t := le_of_lt (lt_of_not_ge ht)
    rw [cappedHalfExp, min_eq_right hb', ← H]
    rw [← intervalIntegral.integral_indicator (μ := volume) (f := f) (show b ∈ Icc 0 t from ⟨hb,hb'⟩)]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [volume.ae_ne b] with x hx
    intro _
    by_cases h : x < b
    · simp [cappedSlope, h, Set.indicator_of_mem, h.le, f]
    · have h' : ¬ x ≤ b := fun he => h (lt_of_le_of_ne he hx)
      simp [cappedSlope, h, h', Set.indicator]

theorem cappedHalfExp_lipschitz (b : ℝ) :
    LipschitzWith ⟨Real.exp (b/2)/2, by positivity⟩ (cappedHalfExp b) := by
  let C : ℝ≥0 := ⟨Real.exp (b/2)/2, by positivity⟩
  have hl : LipschitzOnWith C (fun t : ℝ => Real.exp (t/2)-1) (Iic b) := by
    apply (convex_Iic b).lipschitzOnWith_of_nnnorm_deriv_le
      (fun x _ => ((hasDerivAt_exp_half x).sub_const 1).differentiableAt)
    intro x hx
    rw [((hasDerivAt_exp_half x).sub_const 1).deriv]
    change |Real.exp (x/2)/2| ≤ Real.exp (b/2)/2
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hx (by norm_num))) (by norm_num)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  exact (hl.dist_le_mul _ (min_le_right x b) _ (min_le_right y b)).trans
    (mul_le_mul_of_nonneg_left ((LipschitzWith.id.min_const b).dist_le_mul x y |>.trans_eq (one_mul _))
      C.coe_nonneg)

theorem cappedHalfExp_weakGradient (y : SegmentProfile) (b : ℝ) (hb : 0 ≤ b) :
    WeakGradient (fun x => cappedHalfExp b (y.y x))
      (fun i x => cappedSlope b (y.y x) * y.grad i x) := by
  let B (t : ℝ) := Real.exp (min t b / 2)/2
  let C : ℝ≥0 := ⟨Real.exp (b/2)/2, by positivity⟩
  have hB : LipschitzWith C B := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    have h := (cappedHalfExp_lipschitz b).dist_le_mul s t
    simp only [cappedHalfExp, Real.dist_eq, sub_sub_sub_cancel_right] at h
    change |Real.exp (min s b / 2)/2 - Real.exp (min t b / 2)/2| ≤ _
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (by linarith [abs_nonneg (Real.exp (min s b/2)-Real.exp (min t b/2))] :
      |Real.exp (min s b/2)-Real.exp (min t b/2)|/2 ≤ _).trans h
  have hC t : |B t| ≤ C := by
    change |Real.exp (min t b/2)/2| ≤ Real.exp (b/2)/2
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (min_le_right ..) (by norm_num))) (by norm_num)
  have he : (fun t => if t < b then B t else 0) = cappedSlope b := by
    funext t
    by_cases h : t < b
    · simp [B, cappedSlope, h, min_eq_left h.le]
    · simp [cappedSlope, h]
  have key := weak_gradient_cut_primitive y b hB hC
  simp_rw [he, integral_cappedSlope b hb] at key
  have hpt := congrFun he
  simpa only [hpt] using key

end SSZ.M1

#print axioms SSZ.M1.integral_cappedSlope
#print axioms SSZ.M1.cappedHalfExp_lipschitz
#print axioms SSZ.M1.cappedHalfExp_weakGradient
