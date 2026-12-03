module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum

public section

namespace MasonFinite

open Matrix

theorem adjugate_two_sided {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    A * A.adjugate = A.det • (1 : Matrix n n R) ∧
      A.adjugate * A = A.det • (1 : Matrix n n R) :=
  ⟨A.mul_adjugate, A.adjugate_mul⟩

theorem nilpotent_two_sided {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (N : ℕ) (h : K ^ (N + 1) = 0) :
    (1 - K) * (∑ k ∈ Finset.range (N + 1), K ^ k) = 1 ∧
      (∑ k ∈ Finset.range (N + 1), K ^ k) * (1 - K) = 1 := by
  rw [mul_neg_geom_sum, geom_sum_mul_neg, h, sub_zero]
  exact ⟨rfl, rfl⟩

theorem quotient_example : (10 : ℝ) / 15 = 2 / 3 := by norm_num

end MasonFinite
