import Mathlib

/-! Algebraic identities for radial calibration. The global analysis is in the note.
Research: Carmen Casu and Lino Casu. AI-assisted formalization. ACSL v1.4. -/
namespace SSZ.Calibration

-- B = b², q = q(t), v = dq/dt, x = t - log q.
-- s = q(1+2B) - q²(1+3B)/2.
theorem slope (q B v : ℝ)
    (ode : v * (2-q+B*(4-3*q)) = q*(1+B*(3*q-2))) :
    (1+2*B-q*(1+3*B))*v + (2*q-3*q^2/2)*(2*B) =
      (q-v)*(1+2*B) := by
  linarith only [ode]

theorem coordinate (q B v : ℝ)
    (ode : v * (2-q+B*(4-3*q)) = q*(1+B*(3*q-2))) :
    (q-v)*(2-q+B*(4-3*q)) = q*(1-q)*(1+6*B) := by
  linarith only [ode]

-- u = r y', a = (ell exp y / r)², B = a q².
theorem gap (u q a : ℝ) :
    (u^2 + a*u^4)/2 -
      (u*q*(1+2*a*q^2) - q^2*(1+3*a*q^2)/2) =
    (u-q)^2*(1 + a*((u+q)^2+2*q^2))/2 := by ring

theorem sharp (u q a : ℝ) (ha : 0 ≤ a) :
    (u-q)^2/2 ≤ (u^2 + a*u^4)/2 -
      (u*q*(1+2*a*q^2) - q^2*(1+3*a*q^2)/2) := by
  rw [gap]
  have h : 0 ≤ (u-q)^2 * (a*((u+q)^2+2*q^2)) := by positivity
  linarith

end SSZ.Calibration
