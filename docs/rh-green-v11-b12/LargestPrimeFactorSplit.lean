import PrimeDilationOperators
namespace GreenV11.B12
theorem split (A : Finset ℕ) (f : ℕ → ℝ) (y : ℝ) (P : ℕ → ℕ) :
    ∑ n ∈ A, f n = (∑ n ∈ A with P n ≤ y, f n) + ∑ n ∈ A with y < P n, f n := by
  simpa only [not_le] using (Finset.sum_filter_add_sum_filter_not A
    (fun n => (P n : ℝ) ≤ y) f).symm
theorem cofactor_small {n p m : ℕ} (h : n = p*m) {y : ℝ}
    (hn : (n : ℝ) ≤ y^2) (hy : 0 ≤ y) (hp : y < p) : (m : ℝ) ≤ y := by
  subst n
  push_cast at hn
  by_contra! h
  nlinarith [mul_lt_mul_of_pos_left h (lt_of_le_of_lt hy hp), mul_le_mul_of_nonneg_right hp.le hy]
theorem telescope (P : List ℕ) (f : ℝ → ℝ) (x : ℝ) :
    P.foldr step f x = f x - (P.tails.map (fun T => match T with
        | [] => (0 : ℝ)
        | p::Q => Q.foldr step f (x/p)/p)).sum := by
  induction P with
  | nil => simp
  | cons p P ih =>
    rw [List.foldr_cons, step, List.tails_cons, List.map_cons, List.sum_cons, ih]
    ring
noncomputable def term (f : ℝ → ℝ) (x : ℝ) (Q : List ℕ) :=
  (-1:ℝ)^Q.length * f (x/(Q.prod:ℝ)) / (Q.prod:ℝ)
theorem expansion (P : List ℕ) (f : ℝ → ℝ) (x : ℝ) :
    P.foldr step f x = (P.sublists.map (term f x)).sum := by
  induction P generalizing x with
  | nil => simp [term]
  | cons p P ih =>
    have h (A : List (List ℕ)) :
        ((A.map (List.cons p)).map (term f x)).sum =
        - (A.map (term f (x/p))).sum / p := by
      induction A with
      | nil => simp
      | cons q qs hq =>
        simp only [List.map_cons, List.sum_cons, hq]
        unfold term
        rw [List.prod_cons, List.length_cons, Nat.cast_mul, div_div]
        ring
    rw [List.foldr_cons, step, ih, ih,
      ((List.sublists_cons_perm_append p P).map (term f x)).sum_eq,
      List.map_append, List.sum_append, h]
    ring
end GreenV11.B12
