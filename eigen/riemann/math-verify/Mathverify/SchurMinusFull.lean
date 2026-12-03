import Mathlib
open scoped ComplexConjugate

-- §4 LEFT, Schur chain closure (companion to HminusFull.lean):
-- Ĥ = J₋' + A₋ᴴJ₋ + J₋A₋ over q. Entries (x-reading, P = p₂ ≠ 0):
-- Ĥ₁₁ = 2β, Ĥ₁₂ = i k, Ĥ₂₁ = −i k,
-- Ĥ₂₂ = ((1+k)(T−4β)+k')/P  with T = (2·Φ'·P − Φ''')/P.
-- Certificate form: Schur(Ĥ) = Ĥ₂₂ − Ĥ₁₂Ĥ₂₁/Ĥ₁₁ = g/P with
-- g = (1+k)(T−4β) + k' − P·k²/(2β).  (Positivity is certified numerically
-- elsewhere; this module proves the identity.)
theorem schur_cross_mul (q : ℝ) (kk : ℝ) :
    ((q : ℂ) * Complex.I * (kk : ℂ)) * (-(q : ℂ) * Complex.I * (kk : ℂ)) =
      (q : ℂ) * (q : ℂ) * (kk : ℂ) * (kk : ℂ) := by
  simp only [mul_neg, neg_mul]
  ring_nf
  simp only [pow_two, Complex.I_mul_I]
  ring

-- Purely real form (the complex entries reduce via HminusFull + schur_cross_mul):
theorem schur_hminus_g_form (p p₂ r β kk kk' : ℝ) (hβ : 0 < β) (hp₂ : p₂ ≠ 0) :
    (2 * β) * (((1 + kk) * ((2 * p * p₂ - r) / p₂ - 4 * β) + kk') / p₂)
      - kk * kk
    = (2 * β) * (((1 + kk) * ((2 * p * p₂ - r) / p₂ - 4 * β) + kk'
        - p₂ * kk * kk / (2 * β)) / p₂) := by
  have hβ0 : β ≠ 0 := ne_of_gt hβ
  field_simp [hβ0, hp₂]

-- Discriminating negative control: the phantom T−2β variant is NOT the
-- certificate form. Exactly: g(T−2β) − g(T−4β) = 2β(1+k) ≠ 0 for β>0, k>−1.
theorem schur_phantom_gap (x β kk : ℝ) :
    (1 + kk) * (x - 2 * β) - (1 + kk) * (x - 4 * β) = 2 * β * (1 + kk) := by
  ring

#print axioms schur_cross_mul
#print axioms schur_hminus_g_form
#print axioms schur_phantom_gap
