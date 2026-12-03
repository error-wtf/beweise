import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open Finset MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace RHResearch.PrimeCompensator

noncomputable def weightedMoebius (n : ℕ) : ℝ := (μ n : ℝ) / n
noncomputable def primesTo (N : ℕ) : Finset ℕ := (Icc 1 N).filter Nat.Prime
noncomputable def primeWeight (p : ℕ) : ℝ := Real.log p / p

/-- The actual prime/Möbius triangle, regrouped by the cofactor. N is the floor of x. -/
theorem centered_finite_convolution (x b : ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, weightedMoebius n * (Real.log (x / n) - b)) -
      (∑ p ∈ primesTo N, primeWeight p * (∑ n ∈ Icc 1 (N/p), weightedMoebius n)) =
    ∑ n ∈ Icc 1 N, weightedMoebius n *
      (Real.log (x / n) - (∑ p ∈ (primesTo N).filter (fun p => p*n ≤ N), primeWeight p) - b) := by
  classical
  have hp (p : ℕ) (h : p ∈ primesTo N) : 0 < p := by
    have h' := (mem_Icc.mp (mem_filter.mp h).1).1
    omega
  have hsum : (∑ p ∈ primesTo N, primeWeight p * (∑ n ∈ Icc 1 (N/p), weightedMoebius n)) =
      ∑ n ∈ Icc 1 N, weightedMoebius n *
        (∑ p ∈ (primesTo N).filter (fun p => p*n ≤ N), primeWeight p) := by
    calc
      _ = ∑ p ∈ primesTo N, ∑ n ∈ Icc 1 N,
          if p*n ≤ N then primeWeight p * weightedMoebius n else 0 := by
        apply sum_congr rfl
        intro p h
        rw [← sum_filter, mul_sum]
        congr 1
        ext n
        have hl := Nat.div_le_self N p
        simp only [mem_filter, mem_Icc, Nat.mul_comm p n, ← Nat.le_div_iff_mul_le (hp p h)]
        omega
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro n _
        rw [← sum_filter, mul_sum]
        apply sum_congr rfl
        intro p _
        ring
  rw [hsum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  ring

lemma interval_weighted_parts (w f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (w (i+1)-w i)*f i) =
      w n*f n - w 0*f 0 - (∑ i ∈ range n, w (i+1)*(f (i+1)-f i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_range_succ, ih]; ring

noncomputable def asymmetricWeight (h r : ℕ) : ℝ :=
  if r ≤ h then (r : ℝ) / h else (3*h-r : ℕ) / (2*(h : ℝ))

lemma asymmetric_step (h i : ℕ) (hh : 0 < h) (hi : i < h+(h+h)) :
    asymmetricWeight h (i+1) - asymmetricWeight h i =
      if i < h then (1:ℝ)/h else -(1/(2*(h : ℝ))) := by
  have hn : (h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hh)
  by_cases a : i < h
  · simp only [asymmetricWeight, ite_eq_left (show i+1 ≤ h by omega), ite_eq_left (show i ≤ h by omega),
      ite_eq_left a, Nat.cast_add, Nat.cast_one]
    ring
  · rw [ite_eq_right a]
    by_cases b : i = h
    · subst i
      simp only [asymmetricWeight, ite_eq_right (show ¬h+1 ≤ h by omega), ite_eq_left (le_refl h)]
      rw [Nat.cast_sub (show h+1 ≤ 3*h by omega), Nat.cast_mul, Nat.cast_add]
      push_cast
      field_simp
      ring
    · simp only [asymmetricWeight, ite_eq_right (show ¬i ≤ h by omega), ite_eq_right (show ¬i+1 ≤ h by omega)]
      rw [Nat.cast_sub (show i+1 ≤ 3*h by omega), Nat.cast_sub (show i ≤ 3*h by omega)]
      push_cast
      ring

noncomputable def shellMean (f : ℕ → ℝ) (a h : ℕ) : ℝ :=
  (∑ i ∈ range h, f (a+i)) / h

noncomputable def moebiusPrefix (n : ℕ) : ℝ := ∑ i ∈ range n, weightedMoebius (i+1)

/-- A first block of h points and a second block of 2h, without padding or overlap. -/
theorem asymmetric_contrast (f : ℕ → ℝ) (a h : ℕ) (hh : 0 < h) :
    shellMean f a h - shellMean f (a+h) (h+h) =
      -(∑ i ∈ range (h+(h+h)), asymmetricWeight h (i+1) * (f (a+i+1) - f (a+i))) := by
  have lhs : (∑ i ∈ range (h+(h+h)), (asymmetricWeight h (i+1)-asymmetricWeight h i)*f (a+i)) =
      shellMean f a h - shellMean f (a+h) (h+h) := by
    rw [sum_range_add]
    have hl : (∑ i ∈ range h, (asymmetricWeight h (i+1)-asymmetricWeight h i)*f (a+i)) =
        shellMean f a h := by
      rw [shellMean, div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro i hm
      have hb := mem_range.mp hm
      rw [asymmetric_step h i hh (by omega), ite_eq_left hb, one_div, mul_comm]
    have hr : (∑ i ∈ range (h+h), (asymmetricWeight h (h+i+1)-asymmetricWeight h (h+i))*f (a+(h+i))) =
        -shellMean f (a+h) (h+h) := by
      rw [shellMean, div_eq_mul_inv, sum_mul, ← sum_neg_distrib]
      apply sum_congr rfl
      intro i hm
      have hb := mem_range.mp hm
      rw [asymmetric_step h (h+i) hh (by omega), ite_eq_right (by omega), Nat.add_assoc a h i]
      rw [show ((h+h : ℕ) : ℝ) = 2*(h:ℝ) by push_cast; ring]
      ring
    rw [hl, hr, sub_eq_add_neg]
  rw [← lhs]
  have t := interval_weighted_parts (asymmetricWeight h) (fun i => f (a+i)) (h+(h+h))
  have hw : asymmetricWeight h (h+(h+h)) = 0 := by
    simp [asymmetricWeight, show ¬ h+(h+h) ≤ h by omega, show 3*h-(h+(h+h)) = 0 by omega]
  have hw0 : asymmetricWeight h 0 = 0 := by simp [asymmetricWeight]
  simpa only [hw, hw0, zero_mul, sub_zero, zero_sub, Nat.add_assoc] using t

/-- The requested weighted sum for the actual Möbius prefix; the far endpoint has weight zero. -/
theorem moebius_asymmetric_bridge (X : ℕ) (hX : 0 < X) :
    shellMean moebiusPrefix X X - shellMean moebiusPrefix (X+X) (X+X) =
      -(∑ i ∈ range (X+(X+X)), asymmetricWeight X (i+1)*weightedMoebius (X+i+1)) := by
  rw [asymmetric_contrast moebiusPrefix X X hX]
  congr 1
  apply sum_congr rfl
  intro i _
  simp [moebiusPrefix, sum_range_succ]

/-- The piecewise constant contrast has total mass zero and squared norm one. -/
theorem contrast_normalization (x : ℝ) (hx : 0 < x) :
    let c := Real.sqrt (2*x/3)
    x*(c/x) + (2*x)*(-c/(2*x)) = 0 ∧
      x*(c/x)^2 + (2*x)*(-c/(2*x))^2 = 1 := by
  dsimp
  have hs : (Real.sqrt (x*2/3))^2 = x*2/3 := Real.sq_sqrt (by positivity)
  constructor
  · field_simp; ring
  · field_simp; nlinarith

/-- The finite-interval L² shift contracts after causal extension by zero. F is the square. -/
theorem causal_shift_sq (F : ℝ → ℝ) (T d : ℝ) (hT : 0 ≤ T) (hd : 0 ≤ d)
    (hn : ∀ t, 0 ≤ F t) (hz : ∀ t ≤ 0, F t = 0)
    (hI : ∀ a b, IntervalIntegrable F volume a b) :
    (∫ t in (0:ℝ)..T, F (t-d)) ≤ ∫ t in (0:ℝ)..T, F t := by
  rw [intervalIntegral.integral_comp_sub_right, zero_sub]
  have van (a b : ℝ) (ha : a ≤ 0) (hb : b ≤ 0) : (∫ t in a..b, F t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) (fun z hz' => hz z (by
      rcases Set.mem_uIcc.mp hz' with h | h
      · exact h.2.trans hb
      · exact h.2.trans ha))]
    simp
  by_cases h : d ≤ T
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hI (-d) 0) (hI 0 (T-d)),
        van (-d) 0 (by linarith) le_rfl, zero_add]
    exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
      (Filter.Eventually.of_forall hn) (hI 0 T)
  · rw [van (-d) (T-d) (by linarith) (by linarith)]
    exact intervalIntegral.integral_nonneg hT (fun t _ => hn t)

/-- Positive shift weights sum in norm on a truncated normed-space model. -/
theorem finite_operator_bound {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (v : ι → E) (G : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, ‖v i‖ ≤ G) :
    ‖∑ i ∈ s, w i • v i‖ ≤ (∑ i ∈ s, w i) * G := by
  refine (norm_sum_le _ _).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  rw [norm_smul, Real.norm_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (hv i hi) (hw i hi)

/-- Close the scalar step while all norms are finite; L is the lower bound for t-b. -/
theorem finite_absorption (A C B L G : ℝ) (hG : 0 ≤ G) (hL : 0 < L) (hBL : 2*B ≤ L)
    (h : G ≤ A + C/L + (B/L)*G) : G ≤ 2*A + 2*C/L := by
  have hfrac : B/L ≤ 1/2 := (div_le_iff₀ hL).2 (by linarith)
  have hcoef := mul_le_mul_of_nonneg_right hfrac hG
  rw [mul_div_assoc]
  linarith only [h, hcoef]

end RHResearch.PrimeCompensator

#print axioms RHResearch.PrimeCompensator.centered_finite_convolution
#print axioms RHResearch.PrimeCompensator.moebius_asymmetric_bridge
#print axioms RHResearch.PrimeCompensator.contrast_normalization
#print axioms RHResearch.PrimeCompensator.causal_shift_sq
#print axioms RHResearch.PrimeCompensator.finite_operator_bound
#print axioms RHResearch.PrimeCompensator.finite_absorption
