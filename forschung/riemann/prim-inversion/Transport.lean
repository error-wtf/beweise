import Mathlib
open Finset
namespace RectTransport
/-- A positive, real-linear two-shift budget on the invariant state domain.
    `cut` is local nilpotence at the point, not global nilpotence. -/
theorem transfer {S : Type*} (D : (S → ℝ) →ₗ[ℝ] (S → ℝ))
    (pos : Monotone D) (q x h : S → ℝ) (s : S) (n : ℕ) {l C : ℝ}
    (hl : 0 ≤ l) (hlt : l < 1) (hs : 0 ≤ h s) (hC : 0 ≤ C)
    (seed : q ≤ C • h) (rec : x = q + D x) (eig : D h = l • h)
    (cut : D^[n] x s = 0) : x s ≤ C/(1-l)*h s := by
  have eqn (k : ℕ) : x = (∑ j ∈ range k, D^[j] q) + D^[k] x := by
    induction k with
    | zero => simp
    | succ k ih =>
      have addit (i : ℕ) : D^[i] (q + D x) = D^[i] q + D^[i] (D x) := by
        induction i with
        | zero => rfl
        | succ i e => simp only [Function.iterate_succ_apply',e,map_add]
      calc x = _ := ih
           _ = _ := by
             have e := congrArg (D^[k]) rec
             rw [addit] at e
             rw [e, sum_range_succ, Function.iterate_succ_apply]; abel
  have each (k : ℕ) : D^[k] q ≤ (C*l^k) • h := by
    induction k with
    | zero => simpa using seed
    | succ k ih =>
      rw [Function.iterate_succ_apply']; apply le_trans (pos ih)
      rw [map_smul, eig, smul_smul, pow_succ, mul_assoc]
  have bound := sum_le_sum (s:=range n) (fun j _ => each j s)
  have val := congrFun (eqn n) s
  simp [Finset.sum_apply,cut] at val
  have main : x s ≤ (C*h s)*(∑ j ∈ range n, l^j) := by
    rw [val, Finset.mul_sum]; apply le_trans bound
    apply le_of_eq; apply sum_congr rfl; intro j _; simp; ring
  have t := geom_sum_mul l n
  have t' : (∑ j ∈ range n, l^j)*(1-l)=1-l^n := by linarith [t]
  apply le_trans main
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1-l), mul_assoc, t']
  nlinarith [mul_nonneg (mul_nonneg hC hs) (pow_nonneg hl n)]
end RectTransport
#print axioms RectTransport.transfer
