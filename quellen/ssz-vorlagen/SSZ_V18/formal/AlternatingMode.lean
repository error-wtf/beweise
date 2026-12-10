import Mathlib

namespace SSZ.V18

theorem detector_inverse (m a b c : ℝ) :
    ((m+a+c)-(m+b-c)+(m-a+c)-(m-b-c))/4 = c := by ring

theorem first_quadrature (m a c : ℝ) : ((m+a+c)-(m-a+c))/2 = a := by ring

theorem second_quadrature (m b c : ℝ) : ((m+b-c)-(m-b-c))/2 = b := by ring

theorem mean_inverse (m a b c : ℝ) :
    ((m+a+c)+(m+b-c)+(m-a+c)+(m-b-c))/4 = m := by ring

theorem nonlinear_detector (m a b : ℝ) :
    ((m+a)^2-(m+b)^2+(m-a)^2-(m-b)^2)/4 = (a^2-b^2)/2 := by ring

theorem latency_sum (m c : ℝ) : (m+c)+(m-c)+(m+c)+(m-c) = 4*m := by ring

theorem alternating_cancel (a b : ℝ) : (a+b)+(a-b) = 2*a := by ring

theorem quadrature_identity (x y : ℝ) (hx : x^2+y^2=1) :
    (x^2-y^2)^2 + (2*x*y)^2 = 1 := by
  calc
    _ = (x^2+y^2)^2 := by ring
    _ = 1 := by rw [hx]; norm_num

end SSZ.V18
