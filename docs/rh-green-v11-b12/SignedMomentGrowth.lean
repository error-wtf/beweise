import SignedLogarithmicMoments
namespace GreenV11.B12
theorem cauchy {M : ℂ → ℂ} {r K : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ M (Metric.ball 0 r))
    (hk : ∀ z ∈ Metric.sphere (0:ℂ) r, ‖M z‖ ≤ K) (j : ℕ) :
    ‖moment M j‖ ≤ j.factorial * K / r ^ j := by
  simpa [moment, norm_mul, norm_pow] using
    (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hf hk)
theorem disk_margin (z E : ℂ) (hz : ‖z‖ ≤ 4/5) (he : ‖E‖ ≤ 21/40) :
    9/50 ≤ ‖1 + z/2 + z*E‖ := by
  have h := norm_sub_le (1+z/2+z*E) (z/2+z*E)
  rw [show 1+z/2+z*E-(z/2+z*E) = 1 by ring, norm_one] at h
  have k := norm_add_le (z/2) (z*E)
  rw [norm_div, norm_mul] at k
  norm_num at k
  linarith [mul_le_mul hz he (norm_nonneg E) (by norm_num)]
end GreenV11.B12
