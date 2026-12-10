import Mathlib
namespace SSZ.V17
-- Algebraic drafts only; no kernel replay in the current environment.
theorem variance_quarter : (1:ℚ)/4 - (1/4)^2 = 3/16 := by norm_num
theorem covariance_distinct : -(1:ℚ)/4 * (1/4) = -1/16 := by norm_num
theorem normalized_distinct : ((-1:ℚ)/16)/(3/16) = -1/3 := by norm_num
theorem centered_row_sum : (1:ℚ) + 3*(-1/3) = 0 := by norm_num
theorem simplex_eigenvalue (x y z w : ℝ) (h : x+y+z+w=0) :
    x-y/3-z/3-w/3 = 4*x/3 := by linarith
theorem equal_offdiag (q : ℝ) (h : 1+3*q=0) : q = -1/3 := by linarith
theorem cyclic_centering (p q : ℝ) (h : 1+2*p+q=0) : q = -1-2*p := by linarith
theorem generic_simplex (m q : ℝ) (hm : m>1) (h : 1+(m-1)*q=0) :
    q = -1/(m-1) := by
  apply (eq_div_iff (by linarith : m-1 ≠ 0)).2
  nlinarith
end SSZ.V17
