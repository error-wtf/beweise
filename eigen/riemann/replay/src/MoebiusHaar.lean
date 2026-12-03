import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped ArithmeticFunction.Moebius

namespace RHResearch.MoebiusHaar

noncomputable def blockSum (f : ℕ → ℝ) (a n : ℕ) : ℝ :=
  ∑ i ∈ range n, f (a + i)

noncomputable def blockMean (f : ℕ → ℝ) (a n : ℕ) : ℝ := blockSum f a n / n

noncomputable def haar (f : ℕ → ℝ) (a h : ℕ) : ℝ :=
  (blockSum f a h - blockSum f (a + h) h) / Real.sqrt (2 * (h : ℝ))

noncomputable def moebiusPrefix (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (μ (i + 1) : ℝ) / (i + 1 : ℕ)

lemma blockSum_add (f : ℕ → ℝ) (a n m : ℕ) :
    blockSum f a (n + m) = blockSum f a n + blockSum f (a + n) m := by
  simp [blockSum, sum_range_add, Nat.add_assoc]

lemma summation_by_parts (w f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (w (i + 1) - w i) * f i) =
      w n * f n - w 0 * f 0 - ∑ i ∈ range n, w (i + 1) * (f (i + 1) - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, ih]
    ring

abbrev tentWeight (h r : ℕ) : ℕ := min r (2*h-r)

lemma tentWeight_step (h i : ℕ) (hi : i < h+h) :
    (tentWeight h (i+1) : ℝ) - (tentWeight h i : ℝ) = if i < h then 1 else -1 := by
  by_cases hh : i < h
  · have l : i ≤ 2*h-i := by omega
    have r : i+1 ≤ 2*h-(i+1) := by omega
    simp [tentWeight, min_eq_left l, min_eq_left r, hh]
  · have l : 2*h-i ≤ i := by omega
    have r : 2*h-(i+1) ≤ i+1 := by omega
    have eq : 2*h-i = (2*h-(i+1))+1 := by omega
    rw [ite_eq_right hh]
    simp only [tentWeight, min_eq_right l, min_eq_right r]
    rw [eq, Nat.cast_add, Nat.cast_one]
    ring

/-- Discrete integration by parts; the last zero coefficient may be dropped. -/
theorem tent_identity (f : ℕ → ℝ) (a h : ℕ) :
    blockSum f a h - blockSum f (a+h) h =
      -(∑ i ∈ range (h+h), (tentWeight h (i+1) : ℝ) * (f (a+i+1) - f (a+i))) := by
  have t := summation_by_parts (fun i => (tentWeight h i : ℝ)) (fun i => f (a+i)) (h+h)
  have lhs : (∑ i ∈ range (h+h), ((tentWeight h (i+1) : ℝ) - (tentWeight h i : ℝ)) * f (a+i)) =
      blockSum f a h - blockSum f (a+h) h := by
    rw [sum_range_add]
    congr 1
    · unfold blockSum
      apply sum_congr rfl
      intro i hi
      rw [tentWeight_step h i (by have := mem_range.mp hi; omega), ite_eq_left (mem_range.mp hi), one_mul]
    · rw [show -blockSum f (a+h) h = ∑ i ∈ range h, -f (a+h+i) by
            simp [blockSum, sum_neg_distrib]]
      apply sum_congr rfl
      intro i hi
      have hm := mem_range.mp hi
      rw [tentWeight_step h (h+i) (by omega), ite_eq_right (by omega), neg_one_mul, Nat.add_assoc]
  rw [← lhs]
  simpa [tentWeight, show 2*h-(h+h) = 0 by omega, Nat.add_assoc] using t

/-- The actual weighted Möbius prefix, not an arbitrary sequence of signs. -/
theorem moebius_tent (a h : ℕ) (hh : 0 < h) :
    haar moebiusPrefix a h =
      -(∑ i ∈ range (2*h-1), (tentWeight h (i+1) : ℝ) *
        ((μ (a+i+1) : ℝ) / (a+i+1 : ℕ))) / Real.sqrt (2*(h : ℝ)) := by
  unfold haar
  rw [tent_identity]
  congr 2
  · have e : h+h = (2*h-1)+1 := by omega
    nth_rw 1 [e]
    rw [sum_range_succ]
    have endpoint : (2*h-1)+1 = 2*h := by omega
    simp [endpoint, tentWeight, moebiusPrefix, sum_range_succ]

lemma haar_sq (f : ℕ → ℝ) (a h : ℕ) :
    (haar f a h)^2 = (blockSum f a h - blockSum f (a+h) h)^2 / (2*(h : ℝ)) := by
  rw [haar, div_pow, Real.sq_sqrt (by positivity)]

/-- Sum of the squared normalized coefficients over all non-leaf nodes. -/
noncomputable def details (f : ℕ → ℝ) (a : ℕ) : ℕ → ℝ
  | 0 => 0
  | k+1 => (haar f a (2^k))^2 + details f a k + details f (a+2^k) k

/-- Complete dyadic Parseval, with the normalized DC component written as sum²/length. -/
theorem parseval (f : ℕ → ℝ) (a k : ℕ) :
    blockSum (fun n => (f n)^2) a (2^k) =
      (blockSum f a (2^k))^2 / (2^k : ℕ) + details f a k := by
  induction k generalizing a with
  | zero => simp [blockSum, details]
  | succ k ih =>
    have split : (2 : ℕ)^(k+1) = 2^k + 2^k := by rw [pow_succ]; omega
    rw [split, blockSum_add, blockSum_add, ih a, ih (a+2^k), details, haar_sq, Nat.cast_add]
    have hp : (0 : ℝ) < ((2^k : ℕ) : ℝ) := by positivity
    field_simp
    ring

lemma mean_sub_mean (f : ℕ → ℝ) (a h : ℕ) :
    blockMean f a h - blockMean f (a+h) h =
      Real.sqrt (2 * (h : ℝ)) / h * haar f a h := by
  by_cases hh : h = 0
  · simp [hh, blockMean]
  · have hn : (h : ℝ) ≠ 0 := by exact_mod_cast hh
    have hs : Real.sqrt (2 * (h : ℝ)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by positivity))
    unfold blockMean haar
    field_simp

/-- The unequal adjacent shell lengths cannot be represented by one balanced Haar coefficient. -/
theorem adjacent_means (f : ℕ → ℝ) (a h : ℕ) :
    blockMean f a h - blockMean f (a+h) (h+h) =
      (Real.sqrt (2 * (h : ℝ)) / h) * (haar f a h + haar f (a+h) h / 2) := by
  have avg : blockMean f (a+h) (h+h) =
      (blockMean f (a+h) h + blockMean f ((a+h)+h) h) / 2 := by
    by_cases hz : h = 0
    · simp [hz, blockMean]
    · have hp : (0 : ℝ) < (h : ℝ) := by positivity
      simp only [blockMean, blockSum_add, Nat.cast_add]
      field_simp
      ring
  rw [avg]
  calc
    _ = (blockMean f a h - blockMean f (a+h) h) +
          (blockMean f (a+h) h - blockMean f ((a+h)+h) h)/2 := by ring
    _ = _ := by rw [mean_sub_mean f a h, mean_sub_mean f (a+h) h]; ring

/-- Telescope before taking any limit. -/
theorem finite_telescope (A : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, (A j - A (j+1))) = A 0 - A n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; ring

/-- The sign for a prime strictly larger than its cofactor, even for nonsquarefree cofactors. -/
theorem large_prime_sign {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hlt : d < p) :
    μ (p*d) = -μ d := by
  have hc : p.Coprime d := (hp.coprime_iff_not_dvd).2 (fun n =>
    (not_le_of_gt hlt) (Nat.le_of_dvd hd n))
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
      ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]

/-- There is at most one representation with a prime larger than a common cofactor cutoff. -/
theorem unique_large_prime {y p q d e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hy : y < p) (hqd : d ≤ y) (hd : 0 < d) (he : 0 < e) (hye : e ≤ y)
    (hh : p*d = q*e) : p = q ∧ d = e := by
  have hv : p ∣ q*e := hh ▸ dvd_mul_right p d
  rcases hp.dvd_mul.mp hv with h | h
  · have eq : p = q := (Nat.dvd_prime hq).1 h |>.resolve_left hp.ne_one
    subst q
    exact ⟨rfl, by nlinarith [hp.pos]⟩
  · exact False.elim ((not_le_of_gt (lt_of_le_of_lt hye hy)) (Nat.le_of_dvd he h))

end RHResearch.MoebiusHaar

#print axioms RHResearch.MoebiusHaar.tent_identity
#print axioms RHResearch.MoebiusHaar.moebius_tent
#print axioms RHResearch.MoebiusHaar.parseval
#print axioms RHResearch.MoebiusHaar.adjacent_means
#print axioms RHResearch.MoebiusHaar.finite_telescope
#print axioms RHResearch.MoebiusHaar.large_prime_sign
#print axioms RHResearch.MoebiusHaar.unique_large_prime
