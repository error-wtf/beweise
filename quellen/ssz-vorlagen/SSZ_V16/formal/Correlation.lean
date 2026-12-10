import Mathlib

/- V16 algebraic proof drafts. Kernel replay required. -/
namespace CarmenCore.V16

def denom (b q u : ℝ) : ℝ := 1-b^2+2*b^2*(1-q)*u*(1-u)

theorem denom_difference (b q r u : ℝ) :
    denom b q u - denom b r u = 2*b^2*(r-q)*u*(1-u) := by
  unfold denom
  ring

theorem denom_lower (b q u : ℝ) (hq : q ≤ 1) (hu : 0 ≤ u) (hv : u ≤ 1) :
    1-b^2 ≤ denom b q u := by
  have h : 0 ≤ 2*b^2*(1-q)*u*(1-u) := by positivity
  unfold denom
  linarith

theorem denom_positive (b q u : ℝ) (hb : b^2 < 1) (hq : q ≤ 1)
    (hu : 0 ≤ u) (hv : u ≤ 1) : 0 < denom b q u := by
  have h := denom_lower b q u hq hu hv
  linarith

theorem denom_strict (b q r u : ℝ) (hb : b ≠ 0) (hqr : q < r)
    (hu : 0 < u) (hv : u < 1) : denom b r u < denom b q u := by
  have h : 0 < 2*b^2*(r-q)*u*(1-u) := by positivity
  have he := denom_difference b q r u
  linarith

theorem reciprocal_difference (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    1/b - 1/a = (a-b)/(a*b) := by
  field_simp [ha,hb] <;> ring

theorem kernel_pair_difference (b q r u : ℝ)
    (h1 : denom b q u ≠ 0) (h2 : denom b r u ≠ 0) :
    1/denom b r u - 1/denom b q u =
      (2*b^2*(r-q)*u*(1-u))/(denom b q u * denom b r u) := by
  rw [reciprocal_difference _ _ h1 h2, denom_difference]

theorem second_covariance (q : ℝ) : (2+q)/3 - 2/3 = q/3 := by ring

theorem fourth_covariance (q : ℝ) :
    (7+6*q+2*q^2)/15 - (2/5+1/9) = (-2+18*q+6*q^2)/45 := by ring

theorem tetra_second : (-1/3 : ℝ)/3 = -1/9 := by norm_num

theorem tetra_variance_sixth : (2 / Real.sqrt 3)^2 / 105 = (4/315 : ℝ) := by
  have h : (Real.sqrt 3)^2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
  field_simp [hn] <;> nlinarith

theorem tetra_gram_row : (1 : ℝ) + 3*(-1/3) = 0 := by norm_num

theorem tetra_gram_action (a b c d : ℝ) (h : a+b+c+d=0) :
    a-(b+c+d)/3 = 4*a/3 := by linarith

theorem fourth_orthogonal : (-2+18*(0:ℝ)+6*0^2)/45 = -2/45 := by norm_num

end CarmenCore.V16
