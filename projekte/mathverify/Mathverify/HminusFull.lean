import Mathlib
open scoped ComplexConjugate

-- §4 LEFT: J₋' + A₋ᴴJ₋ + J₋A₋ = q·[[2β, ik],[−ik, ((1+k)(T−4β)+k')/P]] (x-reading,
-- P = p₂ ≠ 0). Concrete: J₋' entries via q' = 2(Φ'−β)q, P' = Φ''', k' = kk'.
theorem Hminus_full (p p₂ r q β η kk kk' : ℝ) (hp₂ : p₂ ≠ 0) :
    Matrix.of ![![-((2 * (p - β) * q : ℝ) : ℂ), (0 : ℂ)], ![0,
        ((2 * (p - β) * q : ℝ) : ℂ) * ((1 + kk : ℝ) : ℂ) / (p₂ : ℂ)
          - (q : ℂ) * (r : ℂ) * ((1 + kk : ℝ) : ℂ) / (p₂ : ℂ) ^ 2
          + (q : ℂ) * (kk' : ℝ) / (p₂ : ℂ)]]
      + (Matrix.of ![![-(p : ℂ), Complex.I], ![-Complex.I * (p₂ : ℂ),
          Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))]]).conjTranspose
        * Matrix.of ![![-(q : ℂ), 0], ![0, (q : ℂ) * ((1 + kk : ℝ) : ℂ) / (p₂ : ℂ)]]
      + Matrix.of ![![-(q : ℂ), 0], ![0, (q : ℂ) * ((1 + kk : ℝ) : ℂ) / (p₂ : ℂ)]]
        * Matrix.of ![![-(p : ℂ), Complex.I], ![-Complex.I * (p₂ : ℂ),
          Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))]]
    = Matrix.of ![![((2 * β * q : ℝ) : ℂ), (q : ℂ) * Complex.I * (kk : ℝ)],
        ![(-(q : ℂ) * Complex.I * (kk : ℝ)),
          (q : ℂ) * (((((1 + kk : ℝ) : ℂ) * (((2 * (p : ℂ) * (p₂ : ℂ) - (r : ℂ)) : ℂ)
            / (p₂ : ℂ) - (4 * β : ℂ)) + (kk' : ℝ) : ℂ)) / (p₂ : ℂ))]] := by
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

-- Discriminating control (replaces the phantom assumption "cross terms cancel"):
-- conj(iα) + iα = −2β, NOT 0. The left cross terms contribute −2β·q(1+k)/P.
theorem conj_I_alpha_subtracts_two_beta (η β : ℝ) :
    conj (Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))) =
      -(Complex.I * ((η : ℂ) + Complex.I * (β : ℂ))) - 2 * (β : ℂ) := by
  refine Complex.ext ?_ ?_
  · simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]

#print axioms Hminus_full
#print axioms conj_I_alpha_subtracts_two_beta
