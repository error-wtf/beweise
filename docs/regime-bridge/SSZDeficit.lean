import Mathlib

/-! Scalar part of the two-thirds core comparison. No Sobolev hypotheses are discharged here. -/
namespace SSZ.Deficit

-- y(s) = y(r) + p log(s/r) gives coefficients p²/2 and p⁴/(2(2p-1)).
theorem best_quartic (p : ℝ) (hp : 1/2 < p) :
    8/27 ≤ p^4/(2*(2*p-1)) := by
  rw [le_div_iff₀ (by linarith : 0 < 2*(2*p-1))]
  have h : 0 ≤ (3*p-2)^2 * ((3*p+2)^2+8) := by positivity
  linarith

-- x = G d, w = ell² Z(r)⁴.
theorem inner (x r w : ℝ) (hr : 0 < r) (hx : r ≤ x)
    (bound : x ≤ 2*r/9 + 8*w/(27*r)) :
    21/8*x*r ≤ w := by
  have h := (le_div_iff₀ (by positivity : 0 < 27*r)).mp
    (show x-2*r/9 ≤ 8*w/(27*r) by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hx hr.le]

theorem outer (x w v : ℝ) (hx : 0 < x)
    (bound : x ≤ 2*x/9 + 8*w/(27*x)) (mono : w ≤ v) :
    21/8*x^2 ≤ v := by
  nlinarith [inner x x w hx le_rfl bound]

end SSZ.Deficit
