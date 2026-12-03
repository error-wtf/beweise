import HermiteBridgeExact

open Filter Set
open scoped Topology
namespace SSZCanonicalModel
open HermiteBridgeExact

noncomputable def phi : ℝ := (1+Real.sqrt 5)/2
noncomputable def x0 : ℝ := 9/5
noncomputable def x1 : ℝ := 11/5
noncomputable def width : ℝ := 2/5
noncomputable def strong (x : ℝ) := 1-Real.exp (-phi/x)
noncomputable def weak (x : ℝ) := 1/(2*x)
noncomputable def rationalGlobal (x : ℝ) := weak x
noncomputable def leftJet : Jet := ⟨strong x0, -phi*Real.exp (-phi/x0)/x0^2,
  Real.exp (-phi/x0)*(2*phi/x0^3-phi^2/x0^4)⟩
noncomputable def rightJet : Jet := ⟨weak x1, -1/(2*x1^2), 1/x1^3⟩
noncomputable def bridge (x : ℝ) := value width leftJet rightJet ((x-x0)/width)
noncomputable def xi (x : ℝ) := if x < x0 then strong x else if x1 < x then weak x else bridge x
noncomputable def impact (x : ℝ) := x*(1+xi x)
noncomputable def strongImpact (x : ℝ) := x*(2-Real.exp (-phi/x))

theorem branch_exhaustive (x : ℝ) : x < x0 ∨ (x0 ≤ x ∧ x ≤ x1) ∨ x1 < x := by
  by_cases h0 : x < x0
  · exact Or.inl h0
  · by_cases h1 : x ≤ x1
    · exact Or.inr (Or.inl ⟨le_of_not_gt h0,h1⟩)
    · exact Or.inr (Or.inr (lt_of_not_ge h1))

theorem strong_positive {x : ℝ} (hx : 0 < x) : 0 < strong x := by
  have hp : 0 < phi := by unfold phi; positivity
  unfold strong
  rw [sub_pos, ← Real.exp_zero]
  exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hp) hx)

theorem strong_factor_ge_one (y : ℝ) : 1 ≤ 2-(1+y)*Real.exp (-y) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp y) (Real.exp_nonneg (-y))
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h
  linarith

theorem strong_impact_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt strongImpact (2-(1+phi/x)*Real.exp (-phi/x)) x := by
  have hu := (hasDerivAt_const x (-phi)).div (hasDerivAt_id x) hx.ne'
  have hd := (hasDerivAt_id x).mul (hu.exp.const_sub 2)
  convert hd using 1
  · funext y
    simp [strongImpact]
  · simp only [Pi.div_apply, id_eq]
    field_simp [hx.ne']
    ring

theorem only_bridge {x : ℝ} (hx : 0 < x) (hstat : deriv impact x = 0) : x0 ≤ x ∧ x ≤ x1 := by
  rcases branch_exhaustive x with h | h | h
  · have he : impact =ᶠ[𝓝 x] strongImpact := by
      filter_upwards [gt_mem_nhds h] with y hy
      simp only [impact, xi, show y < x0 from hy, ite_true, strongImpact, strong]
      ring
    have hh := (strong_impact_derivative hx).congr_of_eventuallyEq he
    rw [hh.deriv] at hstat
    have hg := strong_factor_ge_one (phi/x)
    have hneg : -(phi/x) = -phi/x := by ring
    rw [hneg, hstat] at hg
    norm_num at hg
  · exact h
  · have he : impact =ᶠ[𝓝 x] (fun y : ℝ => y+1/2) := by
      filter_upwards [lt_mem_nhds h, lt_mem_nhds hx] with y hy hy0
      have hh : ¬y<x0 := by unfold x0 x1 at *; linarith
      simp only [impact,xi,hh,ite_false,show x1<y from hy,ite_true,weak]
      field_simp [ne_of_gt (show 0<y from hy0)]
    have hh := ((hasDerivAt_id x).add_const (1/2)).congr_of_eventuallyEq he
    rw [hh.deriv] at hstat
    norm_num at hstat

end SSZCanonicalModel
#print axioms SSZCanonicalModel.branch_exhaustive
#print axioms SSZCanonicalModel.strong_positive
#print axioms SSZCanonicalModel.strong_factor_ge_one
#print axioms SSZCanonicalModel.strong_impact_derivative
#print axioms SSZCanonicalModel.only_bridge
