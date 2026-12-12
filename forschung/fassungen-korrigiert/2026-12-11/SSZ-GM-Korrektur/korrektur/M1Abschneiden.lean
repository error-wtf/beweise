import korrektur.M1LapseKette

noncomputable section
open MeasureTheory Set Filter SSZPaper.Korrektur.Analytic
open scoped Topology NNReal
namespace SSZ.M1

/-- Linear transition of width 1/n below the cutoff. The value at the cutoff is zero. -/
def cutoffRamp (n : ℕ) (b t : ℝ) : ℝ := min 1 (max 0 ((n : ℝ)*(b-t)))

theorem cutoffRamp_bounds (n : ℕ) (b t : ℝ) : 0 ≤ cutoffRamp n b t ∧ cutoffRamp n b t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

theorem cutoffRamp_lip (n : ℕ) (b s t : ℝ) :
    |cutoffRamp n b s - cutoffRamp n b t| ≤ (n:ℝ)*|s-t| := by
  unfold cutoffRamp
  calc _ ≤ |max 0 ((n:ℝ)*(b-s)) - max 0 ((n:ℝ)*(b-t))| := by
          simpa using abs_min_sub_min_le_max 1 (max 0 ((n:ℝ)*(b-s))) 1 (max 0 ((n:ℝ)*(b-t)))
       _ ≤ |(n:ℝ)*(b-s) - (n:ℝ)*(b-t)| := by
          simpa using abs_max_sub_max_le_max 0 ((n:ℝ)*(b-s)) 0 ((n:ℝ)*(b-t))
       _ = _ := by rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
                   congr 1
                   rw [show b-s-(b-t) = -(s-t) by ring, abs_neg]

theorem cutoffRamp_tendsto (b t : ℝ) :
    Tendsto (fun n => cutoffRamp n b t) atTop (𝓝 (if t < b then 1 else 0)) := by
  by_cases h : t < b
  · rw [ite_eq_left h]
    obtain ⟨k,hk⟩ := exists_nat_gt (1/(b-t))
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop k] with n hn
    have h1 : 1 ≤ (n:ℝ)*(b-t) := ((div_le_iff₀ (sub_pos.mpr h)).mp (hk.le.trans (by exact_mod_cast hn)))
    simp [cutoffRamp, min_eq_left (h1.trans (le_max_right ..))]
  · rw [ite_eq_right h]
    apply tendsto_const_nhds.congr'
    exact Eventually.of_forall fun n => by
      simp [cutoffRamp, max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (le_of_not_gt h)))]

/-- A bounded Lipschitz scalar derivative can be switched off at a level,
including on the level set itself. The primitive is anchored at zero. -/
theorem weak_gradient_cut_primitive (y : SegmentProfile) (b : ℝ) {B : ℝ → ℝ} {C K : ℝ≥0}
    (hB : LipschitzWith K B) (hC : ∀ t, |B t| ≤ C) :
    WeakGradient (fun x => ∫ s in 0..y.y x, if s < b then B s else 0)
      (fun i x => (if y.y x < b then B (y.y x) else 0) * y.grad i x) := by
  let D (n : ℕ) (t : ℝ) := B t * cutoffRamp n b t
  let A (n : ℕ) (t : ℝ) := ∫ s in 0..t, D n s
  have hc n : Continuous (D n) := hB.continuous.mul (by unfold cutoffRamp; fun_prop)
  have hd n t : HasDerivAt (A n) (D n t) t :=
    intervalIntegral.integral_hasDerivAt_right ((hc n).intervalIntegrable _ _)
      (hc n).stronglyMeasurable.stronglyMeasurableAtFilter (hc n).continuousAt
  have hb n t : |D n t| ≤ C := by
    simp only [D, abs_mul, abs_of_nonneg (cutoffRamp_bounds n b t).1]
    exact (mul_le_mul_of_nonneg_left (cutoffRamp_bounds n b t).2 (abs_nonneg _)).trans (by simpa using hC t)
  have hL n : LipschitzWith C (A n) := lipschitzWith_of_nnnorm_deriv_le
    (fun t => (hd n t).differentiableAt) (fun t => by rw [(hd n t).deriv]; exact_mod_cast hb n t)
  have hDL n s t : |D n s - D n t| ≤ ((C:ℝ)*n + K)*|s-t| := by
    have q := hB.dist_le_mul s t
    rw [Real.dist_eq, Real.dist_eq] at q
    calc _ = |B s * (cutoffRamp n b s - cutoffRamp n b t) + (B s - B t)*cutoffRamp n b t| := by unfold D; ring_nf
         _ ≤ _ := abs_add_le _ _
         _ ≤ _ := by
           rw [abs_mul, abs_mul, abs_of_nonneg (cutoffRamp_bounds n b t).1]
           have h1 := mul_le_mul (hC s) (cutoffRamp_lip n b s t) (abs_nonneg _) C.coe_nonneg
           have h2 := mul_le_mul q (cutoffRamp_bounds n b t).2 (cutoffRamp_bounds n b t).1 (mul_nonneg K.coe_nonneg (abs_nonneg _))
           nlinarith
  have hlim t : Tendsto (fun n => D n t) atTop (𝓝 (if t < b then B t else 0)) := by
    simpa [D, mul_ite] using (cutoffRamp_tendsto b t).const_mul (B t)
  apply weak_gradient_of_approx y (a := fun t => ∫ s in 0..t, if s < b then B s else 0) (A := A) (D := D) (L := C) (C := C)
    (fun n => (hL n).continuous) hc _ hb _ hlim
  · intro n
    exact smooth_chain_rule (hL n).continuous (fun s t => (hL n).dist_le_mul s t) (hd n)
      (hc n) (hb n) (hDL n) y
  · intro n t
    simpa [A, Real.dist_eq] using (hL n).dist_le_mul t 0
  · intro t
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (C:ℝ))
    · exact Eventually.of_forall fun n => (hc n).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun s _ => hb n s
    · exact intervalIntegrable_const
    · exact Eventually.of_forall fun s _ => hlim s

end SSZ.M1

#print axioms SSZ.M1.cutoffRamp_bounds
#print axioms SSZ.M1.cutoffRamp_lip
#print axioms SSZ.M1.cutoffRamp_tendsto
#print axioms SSZ.M1.weak_gradient_cut_primitive
