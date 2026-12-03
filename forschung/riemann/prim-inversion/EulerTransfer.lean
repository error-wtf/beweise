import Mathlib
namespace EulerTransfer
/-- The extra xy restores the paired prime. The inverse of 1-x-y
    has nonnegative Taylor coefficients. -/
theorem localFactor {x y : ℝ} (h : 1-x-y ≠ 0) :
  (1-x)*(1-y)/(1-x-y) = 1+x*y/(1-x-y) := by field_simp; ring
/-- Endpoint excess after stripping off the harmonic prime factor. -/
theorem endpoint {t : ℝ} (ht : 1-2*t ≠ 0) :
  (1+t^2/(1-2*t))*(1-t^2)-1 = t^3*(2-t)/(1-2*t) := by
  generalize he : 1-2*t = d at *
  field_simp [ht]; rw [← he]; ring
end EulerTransfer
#print axioms EulerTransfer.localFactor
#print axioms EulerTransfer.endpoint
