/-
VaughanIdentity.lean — the smooth Vaughan decomposition at the level of arithmetic functions (RH-03).
For every arithmetic function a (in particular a = μ·χ with any cutoff χ):
    μ = a + a − a∗a∗ζ + (μ − a)∗(μ − a)∗ζ,
a pure identity in the Dirichlet-convolution ring, using only μ∗ζ = 1. No smoothness or cutoff
property of a enters. Also: μ∗μ∗ζ = μ (the diagonal of the bilinear form is supported on squares),
and the parity bookkeeping μ(a)μ(b) = (−1)^(ω(a)+ω(b)) on squarefree a, b, so the diagonal a = b
lies entirely in the even parity class.
-/
import Mathlib

open ArithmeticFunction Finset BigOperators

variable {R : Type*} [CommRing R]

theorem vaughan_identity (a : ArithmeticFunction R)
    (h : (ArithmeticFunction.moebius : ArithmeticFunction R) * ArithmeticFunction.zeta = 1) :
    (ArithmeticFunction.moebius : ArithmeticFunction R)
      = a + a - a * a * ArithmeticFunction.zeta
        + ((ArithmeticFunction.moebius : ArithmeticFunction R) - a)
            * ((ArithmeticFunction.moebius : ArithmeticFunction R) - a) * ArithmeticFunction.zeta := by
  have expand : ((ArithmeticFunction.moebius : ArithmeticFunction R) - a)
        * ((ArithmeticFunction.moebius : ArithmeticFunction R) - a)
      = (ArithmeticFunction.moebius : ArithmeticFunction R) * (ArithmeticFunction.moebius : ArithmeticFunction R)
        - 2 * ((ArithmeticFunction.moebius : ArithmeticFunction R) * a) + a * a := by ring
  rw [expand]
  linear_combination (2 * a - (ArithmeticFunction.moebius : ArithmeticFunction R)) * h

theorem moebius_mul_moebius_mul_zeta [CommRing R]
    (h : (ArithmeticFunction.moebius : ArithmeticFunction R) * ArithmeticFunction.zeta = 1) :
    ((ArithmeticFunction.moebius : ArithmeticFunction R) * (ArithmeticFunction.moebius : ArithmeticFunction R))
        * ArithmeticFunction.zeta = (ArithmeticFunction.moebius : ArithmeticFunction R) := by
  rw [mul_assoc, h, mul_one]

theorem moebius_mul_zeta_int : (ArithmeticFunction.moebius : ArithmeticFunction ℤ) * ArithmeticFunction.zeta = 1 := by
  exact ArithmeticFunction.moebius_mul_coe_zeta

/-- Parity bookkeeping on squarefree arguments. -/
theorem moebius_mul_moebius_paritaet {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℤ) a * (ArithmeticFunction.moebius : ArithmeticFunction ℤ) b
      = (-1) ^ (cardFactors a + cardFactors b) := by
  rw [moebius_apply_of_squarefree ha, moebius_apply_of_squarefree hb, pow_add]

/-- The diagonal a = b belongs to the even parity class. -/
theorem paritaet_diagonal_gerade {m : ℕ} (hm : Squarefree m) :
    (ArithmeticFunction.moebius : ArithmeticFunction ℤ) m * (ArithmeticFunction.moebius : ArithmeticFunction ℤ) m
      = (-1) ^ (2 * cardFactors m) := by
  rw [moebius_mul_moebius_paritaet hm hm]; ring

#print axioms vaughan_identity
#print axioms moebius_mul_moebius_mul_zeta
#print axioms moebius_mul_zeta_int
#print axioms moebius_mul_moebius_paritaet
#print axioms paritaet_diagonal_gerade
