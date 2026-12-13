import korrektur.M1Dichte
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

theorem small_field (p : Parameters) {a : ℝ} (ha : 0 < a) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : QuarticDomain p, W2 p u.1.2 + W4 p u.1.2 < δ →
    ∀ᵐ x ∂volume, |u.1.2.y x| < a := by
  let r := min (1-Real.exp (-a/2)) (Real.exp (a/2)-1)
  have hr : 0 < r := lt_min (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (by linarith)))
  have := directC_pos p
  refine ⟨r^3/(Real.exp (a/2)*directC p),by positivity,?_⟩
  intro u hu
  rw [lt_div_iff₀ (by positivity), mul_comm] at hu
  filter_upwards [cappedHalfExp_cube p u a ha.le] with x hx
  have hh : |cappedHalfExp a (u.1.2.y x)| < r := by
    by_contra! h
    exact (not_le.mpr (hx.trans_lt hu)) (pow_le_pow_left₀ hr.le h _)
  rw [cappedHalfExp, abs_lt] at hh
  have h1 := Real.exp_lt_exp.mp (show Real.exp (-a/2) < Real.exp (min (u.1.2.y x) a/2) by
    linarith [show r ≤ 1-Real.exp (-a/2) from min_le_left _ _])
  have h2 := Real.exp_lt_exp.mp (show Real.exp (min (u.1.2.y x) a/2) < Real.exp (a/2) by
    linarith [show r ≤ Real.exp (a/2)-1 from min_le_right _ _])
  have hm : min (u.1.2.y x) a < a := by linarith
  exact abs_lt.mpr ⟨by linarith [min_le_left (u.1.2.y x) a], (min_lt_iff.mp hm).resolve_right (lt_irrefl _)⟩

theorem small_lapse (p : Parameters) {d : ℝ} (hd : 1/4 ≤ d) (hd1 : d < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : QuarticDomain p, W2 p u.1.2 + W4 p u.1.2 < δ →
    ∀ᵐ x ∂volume, d ≤ Real.exp (u.1.2.y x) ∧ Real.exp (u.1.2.y x) ≤ 4 := by
  have h : 0 < d := by linarith
  obtain ⟨δ,hδ,k⟩ := small_field p (neg_pos.mpr (Real.log_neg h hd1))
  refine ⟨δ,hδ,fun u hu => ?_⟩
  filter_upwards [k u hu] with x hx
  rw [abs_lt, neg_neg] at hx
  exact ⟨(Real.log_le_iff_le_exp h).mp hx.1.le, (Real.exp_le_exp.mpr hx.2.le).trans (by
    rw [Real.exp_neg,Real.exp_log h,inv_eq_one_div,div_le_iff₀ h]; linarith)⟩

end SSZ.M1
#print axioms SSZ.M1.small_field
#print axioms SSZ.M1.small_lapse
