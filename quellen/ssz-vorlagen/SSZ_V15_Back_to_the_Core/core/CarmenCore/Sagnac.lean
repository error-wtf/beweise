import CarmenCore.Traversal

set_option autoImplicit false

open scoped BigOperators

namespace CarmenCore

noncomputable section

/- Sagnac.pdf pp. 1–5, constant closing speeds, fixed axle circumference. -/
def plusTime (T b : ℝ) : ℝ := T/(1-b)
def minusTime (T b : ℝ) : ℝ := T/(1+b)

theorem sagnac_sum (T b : ℝ) (hm : 1-b≠0) (hp : 1+b≠0) :
    plusTime T b+minusTime T b=2*T/(1-b^2) := by
  have h : 1-b^2≠0 := by
    rw [show 1-b^2=(1-b)*(1+b) by ring]
    exact mul_ne_zero hm hp
  unfold plusTime minusTime
  field_simp [hm,hp,h] <;> ring

theorem sagnac_difference (T b : ℝ) (hm : 1-b≠0) (hp : 1+b≠0) :
    plusTime T b-minusTime T b=2*T*b/(1-b^2) := by
  have h : 1-b^2≠0 := by
    rw [show 1-b^2=(1-b)*(1+b) by ring]
    exact mul_ne_zero hm hp
  unfold plusTime minusTime
  field_simp [hm,hp,h] <;> ring

theorem sagnac_normalized (T b : ℝ) (hT : T≠0) (hm : 1-b≠0) (hp : 1+b≠0) :
    (plusTime T b-minusTime T b)/(plusTime T b+minusTime T b)=b := by
  have h : 1-b^2≠0 := by
    rw [show 1-b^2=(1-b)*(1+b) by ring]
    exact mul_ne_zero hm hp
  rw [sagnac_sum T b hm hp,sagnac_difference T b hm hp]
  field_simp [h,hT] <;> ring

theorem sagnac_direction_reversal (T b : ℝ) : plusTime T (-b)=minusTime T b := by
  unfold plusTime minusTime
  congr 1 <;> ring

theorem sagnac_detector_ratio (p m D : ℝ) (hD : D≠0) (h : p+m≠0) :
    (D*p-D*m)/(D*p+D*m)=(p-m)/(p+m) := by
  rw [show D*p-D*m=D*(p-m) by ring, show D*p+D*m=D*(p+m) by ring]
  field_simp [hD,h] <;> ring

/- Finite correction series with explicit remainder, no convergence assumed. -/
theorem geometric_remainder (b : ℝ) (n : ℕ) :
    (1-b)*(∑ j ∈ Finset.range n, b^j)=1-b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
    ring

theorem geometric_series_limit_error (T b : ℝ) (n : ℕ) (h : 1-b≠0) :
    T/(1-b)-T*(∑ j ∈ Finset.range n,b^j)=T*b^n/(1-b) := by
  field_simp [h] <;> linear_combination -T * (geometric_remainder b n)

theorem circle_area_relation (R w c : ℝ) (hc : c^2-(w*R)^2≠0) :
    2*(2*Real.pi*R)*(w*R)/(c^2-(w*R)^2)=
      4*(Real.pi*R^2)*w/(c^2-(w*R)^2) := by
  field_simp [hc] <;> ring

end

end CarmenCore
