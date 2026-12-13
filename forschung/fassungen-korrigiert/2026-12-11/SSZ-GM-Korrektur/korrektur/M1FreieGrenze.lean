import korrektur.M1Restschluss
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

theorem gain_quadratic (p : Parameters) {r : ℝ} (hr : 0 ≤ r) :
    p.m^2*r - potential p r ≤ p.lam*p.b*r^2 := by
  have hb := p.bPos
  have hl := p.lamPos
  have h : 0 < 1+p.b*r := by positivity
  have ha := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at ha
  have hh : p.b*r - Real.log (1+p.b*r) ≤ (p.b*r)^2 := by
    have hc : p.b*r-(p.b*r)^2 ≤ 1 - (1+p.b*r)⁻¹ := by
      rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ h]
      nlinarith only [pow_nonneg (mul_nonneg hb.le hr) 3]
    linarith
  unfold potential SSZPaper.saturatingPotential
  have hk := mul_le_mul_of_nonneg_left hh hl.le
  field_simp
  rw [mul_comm r p.b]
  linarith

theorem mixed_young {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (y : ℝ) :
    |y| *r ≤ a*(r+y^6) + (1/a^5)*r^2 := by
  have hy : 0 ≤ y^6 := by positivity
  by_cases h : |y| ≤ a
  · exact (mul_le_mul_of_nonneg_right h hr).trans
      (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hy) ha.le) (by positivity))
  have hk : a^2 ≤ y^2 := by simpa using pow_le_pow_left₀ ha.le (le_of_not_ge h) 2
  have hh : a^2*|y| ≤ |y|^3 := by nlinarith [mul_le_mul_of_nonneg_right hk (abs_nonneg y),sq_abs y]
  have h1 : |y| *r ≤ a*y^6 + (1/a^5)*r^2 := by
    have ht : a^2*|y| *r ≤ |y|^3*r := mul_le_mul_of_nonneg_right hh hr
    rw [one_div, inv_mul_eq_div,← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
    have h6 : |y|^6 = y^6 := by exact Even.pow_abs (by decide : Even 6) _
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ a^3 by positivity),
      sq_nonneg (a^3*|y|^3-r),mul_nonneg (show 0 ≤ a^6 by positivity) (show 0 ≤ |y|^6 by positivity),
      congrArg (fun z => a^6*z) h6,sq_nonneg r]
  linarith [mul_nonneg ha.le hr]

theorem exp_weight_errors {y : ℝ} (hy : 1/4 ≤ Real.exp y) :
    |Real.exp (-4*y)-1| ≤ 1024*|y| ∧ Real.exp (-4*y)-Real.exp (-2*y) ≤ 512*|y| ∧
    Real.exp (-2*y) ≤ 16 := by
  have h : Real.exp (-2*y) ≤ 16 := by
    rw [weight_two]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (1/4)^2)
      (pow_le_pow_left₀ (by norm_num) hy 2)).trans (by norm_num)
  have hk : Real.exp (-4*y) ≤ 256 := by
    rw [show -4*y=(-2*y)+(-2*y) by ring,Real.exp_add]
    nlinarith [Real.exp_pos (-2*y)]
  have he (a : ℝ) : Real.exp (-4*y) - Real.exp (-4*y+a) ≤ Real.exp (-4*y)*(-a) := by
    rw [Real.exp_add]
    linarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp a) (Real.exp_pos (-4*y)).le]
  have hh (n : ℝ) (hn : 0 ≤ n) : Real.exp (-4*y)-Real.exp (-4*y+n*y) ≤ 256*n*|y| := by
    refine (he (n*y)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith [neg_le_abs y] : -(n*y) ≤ n*|y|)
      (Real.exp_pos _).le |>.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  have h4 := hh 4 (by norm_num)
  have h2 := hh 2 (by norm_num)
  rw [show -4*y+4*y=0 by ring,Real.exp_zero] at h4
  rw [show -4*y+2*y= -2*y by ring] at h2
  exact ⟨abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-4*y),le_abs_self y,abs_nonneg y],
    by linarith⟩,by linarith,h⟩

end SSZ.M1
#print axioms SSZ.M1.gain_quadratic
#print axioms SSZ.M1.mixed_young
#print axioms SSZ.M1.exp_weight_errors
