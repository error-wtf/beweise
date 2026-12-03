import RHXiSeam

open Complex RiemannXiKernel

namespace VolterraComparison

/-- This is an equivalence, not an unconditional source of nonvanishing. -/
theorem rh_iff_upper_jump_ne_zero : RiemannHypothesis ↔
    ∀ α : ℂ, 0 < α.im → α.im < 1/2 →
      volterraUminus kernel α 0 - volterraUplus kernel α 0 ≠ 0 := by
  constructor
  · intro h α hpos hhalf hjump
    have hr : (param α).re = 1/2 - α.im := by
      simp [param, mul_re, sub_eq_add_neg]
    have h0 : 0 < (param α).re := by linarith
    have h1 : (param α).re < 1 := by linarith
    rw [RHXiSeam.origin_jump] at hjump
    have hz := (xi_fourier_zero_iff_zeta α h0 h1).mp hjump
    have htr : ¬ ∃ n : ℕ, param α = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n,hn⟩
      have e := congrArg Complex.re hn
      simp [mul_re] at e
      have hnonneg : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hne : param α ≠ 1 := by
      intro he
      rw [he] at h1
      norm_num at h1
    have hem := h (param α) hz htr hne
    linarith
  · intro h
    apply rh_from_trace_separation
    intro α hpos hhalf _
    exact ⟨0, sub_ne_zero.mp (h α hpos hhalf)⟩

#print axioms rh_iff_upper_jump_ne_zero
end VolterraComparison
