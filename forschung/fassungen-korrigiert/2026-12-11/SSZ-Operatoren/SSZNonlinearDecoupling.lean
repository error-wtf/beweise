import Mathlib

/-! Local derivatives of the V8 model's coupling function, not stability of the full action. -/
namespace SSZNonlinearDecoupling

noncomputable def coupling (b x : ℝ) := Real.exp (b*x^2)

theorem hasDerivAt_coupling (b x : ℝ) : HasDerivAt (coupling b) (2*b*x*coupling b x) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul b).exp
  simp only [show ((2 : ℕ) - 1 = 1) from rfl, pow_one] at h
  convert h using 1
  · rfl
  · simp only [coupling]
    ring

theorem first_zero (b : ℝ) : deriv (coupling b) 0 = 0 := by
  rw [(hasDerivAt_coupling b 0).deriv]
  ring

theorem second_at_zero (b : ℝ) : deriv (deriv (coupling b)) 0 = 2*b := by
  have hfun : deriv (coupling b) = (fun x => (2*b*x)*coupling b x) :=
    funext (fun x => (hasDerivAt_coupling b x).deriv)
  rw [hfun]
  have hlin : HasDerivAt (fun x : ℝ => (2*b)*x) (2*b) 0 := hasDerivAt_const_mul (2*b)
  have h := (hlin.mul (hasDerivAt_coupling b 0)).deriv
  change deriv (fun x => (2*b*x)*coupling b x) 0 = _ at h
  simpa [coupling] using h

theorem extrema_by_sign (b x : ℝ) (hx : x ≠ 0) :
    (0 < b → coupling b 0 < coupling b x) ∧
    (b < 0 → coupling b x < coupling b 0) := by
  have hp : 0 < x^2 := sq_pos_of_ne_zero hx
  unfold coupling
  simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), Real.exp_lt_exp]
  exact ⟨fun h => mul_pos h hp, fun h => mul_neg_of_neg_of_pos h hp⟩

/-- Exact constancy on any neighborhood of 0 forces b=0 for this family. -/
theorem zero_neighborhood_iff (b ε : ℝ) (hε : 0 < ε) :
    (∀ x : ℝ, |x| < ε → coupling b x = coupling b 0) ↔ b = 0 := by
  constructor
  · intro h
    have he : 0 < ε/2 := by linarith
    have hx : |ε/2| < ε := by rw [abs_of_pos he]; linarith
    have hv := Real.exp_injective (h (ε/2) hx)
    have hv' : b * (ε/2)^2 = 0 := by simpa using hv
    exact (mul_eq_zero.mp hv').resolve_right (pow_ne_zero 2 (ne_of_gt he))
  · rintro rfl x _
    simp [coupling]

theorem first_order_not_exact : deriv (coupling 1) 0 = 0 ∧ coupling 1 1 ≠ coupling 1 0 :=
  ⟨first_zero 1, ne_of_gt ((extrema_by_sign 1 1 one_ne_zero).1 zero_lt_one)⟩

end SSZNonlinearDecoupling
