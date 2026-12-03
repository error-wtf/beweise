import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Nat

open Finset

namespace RHResearch.LocalArithmetic

/-- Integer-cell quotient classes, with the strict lower endpoint. -/
theorem quotient_cell {x n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    x / n = q ↔ x / (q+1) < n ∧ n ≤ x / q := by
  have hl : x / (q+1) < n ↔ x/n < q+1 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < q+1), Nat.div_lt_iff_lt_mul hn, Nat.mul_comm n]
  have hu : n ≤ x/q ↔ q ≤ x/n := by
    rw [Nat.le_div_iff_mul_le hq, Nat.le_div_iff_mul_le hn, Nat.mul_comm n]
  rw [hl, hu]
  omega

/-- The signed finite hyperbola identity on integer cells. No bound on weights is used. -/
theorem high_floor_hyperbola {A : Type*} [AddCommMonoid A] (a : ℕ → A) (x N : ℕ) :
    ∑ n ∈ Ioc N x, (x/n) • a n =
      ∑ q ∈ Icc 1 (x/(N+1)), ∑ n ∈ Ioc N (x/q), a n := by
  calc
    _ = ∑ n ∈ Ioc N x, ∑ q ∈ Icc 1 (x/(N+1)), if q*n ≤ x then a n else 0 := by
      apply sum_congr rfl
      intro n hn
      have hn' : 0 < n := by have := (mem_Ioc.mp hn).1; omega
      have hh : x/n ≤ x/(N+1) := Nat.div_le_div_left (by have := (mem_Ioc.mp hn).1; omega) (by omega)
      rw [← sum_filter]
      have he : (Icc 1 (x/(N+1))).filter (fun q => q*n ≤ x) = Icc 1 (x/n) := by
        ext q
        simp only [mem_filter, mem_Icc, ← Nat.le_div_iff_mul_le hn']
        omega
      rw [he, sum_const, Nat.card_Icc]
      simp
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro q hq
      have hq' : 0 < q := by have := (mem_Icc.mp hq).1; omega
      rw [← sum_filter]
      have he : (Ioc N x).filter (fun n => q*n ≤ x) = Ioc N (x/q) := by
        ext n
        have hx := Nat.div_le_self x q
        simp only [mem_filter, mem_Ioc, Nat.mul_comm q, ← Nat.le_div_iff_mul_le hq']
        omega
      rw [he]

#print axioms quotient_cell
#print axioms high_floor_hyperbola

end RHResearch.LocalArithmetic
