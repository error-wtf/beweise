import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Algebraic consequences of the SSZ state conversion. No microscopic
    interpretation or physical clock law is asserted. -/
def segmentFactor (xi : ℝ) : ℝ := 1 + xi
def clockRate (s : ℝ) : ℝ := 1 / s
def effectiveCount (s : ℝ) : ℝ := 4 * s

theorem state_conversion (s : ℝ) (hs : s ≠ 0) :
    4 / effectiveCount s = clockRate s := by
  unfold effectiveCount clockRate
  field_simp <;> ring

theorem composition_cross_term (x y : ℝ) :
    segmentFactor x * segmentFactor y - 1 = x + y + x*y := by
  unfold segmentFactor
  ring

theorem reciprocal_clock_product (s t : ℝ) :
    clockRate (s*t) = clockRate s * clockRate t := by
  by_cases hs : s=0
  · simp [clockRate,hs]
  by_cases ht : t=0
  · simp [clockRate,ht]
  unfold clockRate
  field_simp [hs,ht] <;> ring

theorem effective_length_clock (L s : ℝ) (hs : s ≠ 0) :
    (L*s) * clockRate s = L := by
  unfold clockRate
  field_simp <;> ring

theorem scalar_composition_no_go (S : ℝ → ℝ)
    (hp : ∀ x, 0 < S x)
    (hm : ∀ x y, S (x+y) = S x * S y)
    (he : ∀ x, S (-x) = S x) :
    ∀ x, S x = 1 := by
  have hz : S 0 = S 0 * S 0 := by simpa using hm 0 0
  have hz' : S 0 = 1 := by
    have hh : S 0 * (S 0 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with h | h
    · exact False.elim ((ne_of_gt (hp 0)) h)
    · linarith
  intro x
  have h := hm x (-x)
  rw [add_neg_cancel, hz', he x] at h
  have hh : (S x-1)*(S x+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hh with h1 | h2
  · linarith
  · linarith [hp x]

theorem speed_bound_from_transfer (S J : ℝ)
    (hS : 0 < S) (h : S^2-J^2=1) :
    (J/S)^2 < 1 := by
  have hs : 0 < S^2 := by positivity
  have hh : J^2 / S^2 < 1 := (div_lt_iff₀ hs).2 (by nlinarith)
  simpa [div_pow] using hh

theorem longitudinal_force (m S c v ap : ℝ)
    (hc : c ≠ 0) (h : S^2 * (c^2-v^2)=c^2) :
    m*S*ap + m*S^3*(v*ap)*v/c^2 = m*S^3*ap := by
  field_simp [hc]
  linear_combination -m*S*ap*h

end SSZPaper

#print axioms SSZPaper.state_conversion
#print axioms SSZPaper.composition_cross_term
#print axioms SSZPaper.reciprocal_clock_product
#print axioms SSZPaper.effective_length_clock
#print axioms SSZPaper.scalar_composition_no_go
#print axioms SSZPaper.speed_bound_from_transfer
#print axioms SSZPaper.longitudinal_force
