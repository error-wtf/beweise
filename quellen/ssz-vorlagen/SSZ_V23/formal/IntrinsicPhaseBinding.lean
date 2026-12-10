import Mathlib

/- Algebraic fragments only. No PDE or existence theorem is certified here. -/
namespace SSZ.V23

theorem potential_square (s m l g : ℝ) (hg : g ≠ 0) :
    m^2*s - l*s^2 + g*s^3 =
      s*(g*(s-l/(2*g))^2 + (m^2-l^2/(4*g))) := by
  field_simp
  <;> ring

theorem potential_lower (s g a b : ℝ) (hs : 0 ≤ s) (hg : 0 ≤ g) :
    s*b ≤ s*(g*(s-a)^2+b) := by
  nlinarith [mul_nonneg hs (mul_nonneg hg (sq_nonneg (s-a)))]

theorem charge_lower_identity (q n w : ℝ) (hn : n ≠ 0) :
    q^2/(4*n)+w^2*n-w*q = (q-2*w*n)^2/(4*n) := by
  field_simp
  <;> ring

theorem fixed_charge_lower (q n w : ℝ) (hn : 0 < n) :
    w*q ≤ q^2/(4*n)+w^2*n := by
  have h := charge_lower_identity q n w (ne_of_gt hn)
  have hp : 0 ≤ (q-2*w*n)^2/(4*n) := by positivity
  linarith

theorem virial_pressure (a b c : ℝ) (h : -3*a+b+3*c=0) :
    a-c-b/3=0 := by linarith

theorem dilation_curvature (a c : ℝ) (ha : 0 < a) (hc : 0 ≤ c) :
    0 < 12*a+6*c := by linarith

theorem stress_difference (a b c : ℝ) :
    (a+b-c)-(a-b-c)=2*b := by ring

end SSZ.V23
