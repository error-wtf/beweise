import Mathlib
open scoped ComplexConjugate

/-!
# §4 right: the FULL hermitian Lyapunov matrix — kernel-verified

Doc §4 (RH_PROOF_CANDIDATE_COMPLETE.md) claims, with alpha = eta + i*beta,
q' = 2(Phi'−beta)q, P' = Phi''':

  J₊' + A*ᴴ·J₊ + J₊·A = q·diag(2·beta, T/P),  T = 2·Phi'·P − Phi'''.

`Hplus_full` proves this as a full 2×2 matrix identity with the GENUINE
adjoint (`conjTranspose`, `conj (−I·α) = β + I·η`), P ≠ 0.  This settles the
earlier entry-level "BEFUND" in LyapunovEntries.lean: `H22_cross` formalized
`conj(−i·alpha)` as `i·alpha`, which holds only for beta = 0 (a real-alpha
proxy).  With the genuine adjoint the alpha cross terms contribute +2·beta·q/P,
exactly cancelling the −2·beta inside q'/P — the doc formula is CORRECT; no
erratum is needed and no −2·beta/P term is missing.
-/

/-- The TRUE adjoint identification (replaces the vacuous
`H22_cross`: `conj(−I·α) = I·α` holds only at beta = 0). -/
theorem conj_neg_I_alpha_adds_two_beta (η β : ℝ) :
    conj (-(Complex.I * ((η : ℂ) + Complex.I * (β : ℂ)))) =
      Complex.I * ((η : ℂ) + Complex.I * (β : ℂ)) + 2 * (β : ℂ) := by
  refine Complex.ext ?_ ?_
  · simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]

/-- The concrete adjoint value used by the (2,2) entry. -/
theorem conj_neg_I_alpha (η β : ℝ) :
    conj (-(Complex.I * ((η : ℂ) + Complex.I * (β : ℂ)))) =
      (β : ℂ) + Complex.I * (η : ℂ) := by
  rw [conj_neg_I_alpha_adds_two_beta]
  ring_nf
  rw [pow_two, Complex.I_mul_I]
  ring

/-- **§4 right, full matrix**: `J₊' + A*ᴴ·J₊ + J₊·A = q·diag(2β, T/P)` with the
genuine hermitian adjoint; J₊' entries substituted via `q' = 2(Φ'−β)q`,
`P' = Φ'''`; `P = p₂ ≠ 0`. -/
theorem Hplus_full (p p₂ r q β η : ℝ) (hp₂ : p₂ ≠ 0) :
    Matrix.of ![![-((2 * (p - β) * q : ℝ) : ℂ), (0 : ℂ)], ![0,
        ((2 * (p - β) * q : ℝ) : ℂ) / (p₂ : ℂ) - (q : ℂ) * (r : ℂ) / (p₂ : ℂ) ^ 2]]
      + (Matrix.of ![![-(p : ℂ), Complex.I], ![-Complex.I * (p₂ : ℂ),
          -Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))]]).conjTranspose
        * Matrix.of ![![-(q : ℂ), 0], ![0, (q : ℂ) / (p₂ : ℂ)]]
      + Matrix.of ![![-(q : ℂ), 0], ![0, (q : ℂ) / (p₂ : ℂ)]]
        * Matrix.of ![![-(p : ℂ), Complex.I], ![-Complex.I * (p₂ : ℂ),
          -Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))]]
    = Matrix.of ![![((2 * β * q : ℝ) : ℂ), 0], ![0,
        (q : ℂ) * (((2 * (p : ℂ) * (p₂ : ℂ) - (r : ℂ)) : ℂ) / (p₂ : ℂ) ^ 2)]] := by
  have hc : (p₂ : ℂ) ≠ 0 := by
    simp [Complex.ofReal_eq_zero, hp₂]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    ring
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    field_simp
    ring
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    field_simp
    ring
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, pow_two]
    field_simp
    ring_nf
    rw [pow_two, Complex.I_mul_I]
    ring

#print axioms Hplus_full
#print axioms conj_neg_I_alpha
#print axioms conj_neg_I_alpha_adds_two_beta
