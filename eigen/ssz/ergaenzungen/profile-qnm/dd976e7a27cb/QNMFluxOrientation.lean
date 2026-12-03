import Mathlib

namespace QNMFluxOrientation
open Complex

noncomputable def wave (k : ℂ) (x : ℝ) : ℂ := exp (I*k*(x:ℂ))

theorem derivative (k : ℂ) (x : ℝ) : HasDerivAt (wave k) (I*k*wave k x) x := by
  have h : HasDerivAt (fun y : ℝ => I*k*(y:ℂ)) (I*k) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (I*k)
  change HasDerivAt (fun y : ℝ => exp (I*k*(y:ℂ))) (I*k*exp (I*k*(x:ℂ))) x
  simpa only [mul_comm (exp (I*k*(x:ℂ))) (I*k)] using h.cexp

theorem right_robin (k : ℂ) (x : ℝ) : deriv (wave k) x - I*k*wave k x = 0 := by
  rw [(derivative k x).deriv, sub_self]

theorem left_robin (k : ℂ) (x : ℝ) : deriv (wave (-k)) x + I*k*wave (-k) x = 0 := by
  rw [(derivative (-k) x).deriv]
  ring

theorem both_ingoing_rejects_right (k : ℂ) (x : ℝ) (hk : k ≠ 0) :
    deriv (wave k) x + I*k*wave k x ≠ 0 := by
  rw [(derivative k x).deriv, ← two_mul]
  exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero I_ne_zero hk) (exp_ne_zero _))

theorem time_sign (k : ℂ) (t : ℝ) : (-I*k*(t:ℂ)).re = k.im*t := by
  simp [Complex.mul_re, Complex.mul_im]

end QNMFluxOrientation
