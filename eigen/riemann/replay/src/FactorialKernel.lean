import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Algebra.Order.Floor.Semiring

open Finset Set Real

namespace RHResearch.FactorialKernel

noncomputable def cell (n : ℕ) (t : ℝ) : ℝ := n * (1 - t) + log (n.factorial : ℝ)
noncomputable def kernel (t : ℝ) : ℝ := cell ⌊exp t⌋₊ t

/-- The locally finite logarithmically translated ramp formula. -/
theorem cell_eq_sum (n : ℕ) (t : ℝ) :
    cell n t = ∑ j ∈ range n, (1 - (t - log ((j + 1 : ℕ) : ℝ))) := by
  simp_rw [show ∀ x : ℝ, 1 - (t - x) = (1 - t) + x by intro x; ring]
  simp_rw [Nat.cast_add, Nat.cast_one]
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_log_add_one_eq_log_factorial]
  rfl

/-- Finite divisor trace, the locally finite form of the prime bridge. -/
theorem log_factorial_eq_vonMangoldt (n : ℕ) :
    log (n.factorial : ℝ) =
      ∑ j ∈ range n, ∑ d ∈ (j + 1).divisors, ArithmeticFunction.vonMangoldt d := by
  simp_rw [ArithmeticFunction.vonMangoldt_sum]
  simpa only [Nat.cast_add, Nat.cast_one] using (sum_log_add_one_eq_log_factorial (N := n)).symm

theorem cell_succ (n : ℕ) (t : ℝ) :
    cell (n + 1) t - cell n t = 1 - (t - log ((n + 1 : ℕ) : ℝ)) := by
  rw [cell_eq_sum, cell_eq_sum, sum_range_succ]
  ring

theorem cell_jump (n : ℕ) :
    cell (n+1) (log ((n+1 : ℕ) : ℝ)) - cell n (log ((n+1 : ℕ) : ℝ)) = 1 := by
  rw [cell_succ]; ring

private theorem log_lower (x : ℝ) (hx : 0 ≤ x) : 2*x/(2+x) ≤ log (1+x) := by
  let g : ℝ → ℝ := fun y => log (1+y) - 2*y/(2+y)
  have hd (y : ℝ) (hy : 0 ≤ y) :
      HasDerivAt g ((1+y)⁻¹ - (2*(2+y) - 2*y)/(2+y)^2) y := by
    have H₁ : HasDerivAt (fun z : ℝ => 1+z) 1 y := (hasDerivAt_id y).const_add 1
    have H₂ : HasDerivAt (fun z : ℝ => 2+z) 1 y := (hasDerivAt_id y).const_add 2
    have h1n : 1+y ≠ 0 := by linarith
    have h2n : 2+y ≠ 0 := by linarith
    have H₃ : HasDerivAt (fun z : ℝ => 2*z) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
    have h := (H₁.log h1n).sub (H₃.fun_div H₂ h2n)
    convert h using 1
    simp [one_div]
  have m : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · apply ContinuousOn.sub
      · exact continuousOn_log.comp (by fun_prop : ContinuousOn (fun y : ℝ => 1+y) (Ici 0))
          (fun y hy => by simpa using (show 1+y ≠ 0 by have : 0 ≤ y := hy; linarith))
      · exact (by fun_prop : Continuous (fun y : ℝ => 2*y)).continuousOn.div
          (by fun_prop) (fun y hy => by have : 0 ≤ y := hy; linarith)
    · intro y hy
      rw [interior_Ici] at hy
      exact (hd y (show 0 < y from hy).le).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy' : 0 ≤ y := (show 0 < y from hy).le
      rw [(hd y hy').deriv]
      have h₁ : 0 < 1+y := by linarith
      have h₂ : 0 < 2+y := by linarith
      have h : (1+y)⁻¹ - (2*(2+y)-2*y)/(2+y)^2 = y^2/((1+y)*(2+y)^2) := by
        field_simp [h₁.ne', h₂.ne']; ring
      rw [h]; positivity
  have h := m (a := 0) (b := x) (show (0 : ℝ) ∈ Set.Ici 0 by simp)
    (show x ∈ Set.Ici 0 from hx) hx
  have hg : g 0 = 0 := by norm_num [g]
  rw [hg] at h
  exact sub_nonneg.mp h

private theorem baseline_step (n : ℕ) (hn : 0 < n) :
    cell (n+1) (log ((n+1 : ℕ) : ℝ)) - cell n (log (n : ℝ)) =
      1 - (n : ℝ) * log (1 + 1/(n : ℝ)) := by
  rw [← sub_add_cancel (cell (n+1) _) (cell n (log ((n+1 : ℕ) : ℝ))), cell_jump]
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  have he : (((n+1 : ℕ) : ℝ)) = (1 + 1/(n : ℝ)) * n := by
    push_cast; field_simp
  have hl := log_mul (x := 1 + 1/(n : ℝ)) (by positivity) hp.ne'
  unfold cell
  rw [show log (((n+1 : ℕ) : ℝ)) = log (1 + 1/(n : ℝ)) + log (n : ℝ) by rw [he, hl]]
  ring

/-- An arithmetic majorant; it uses both bounds for log(1+1/n), not Stirling asymptotics. -/
theorem baseline (n : ℕ) (hn : 0 < n) :
    1 ≤ cell n (log (n : ℝ)) ∧ cell n (log (n : ℝ)) ≤ 1 + log (n : ℝ)/2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; norm_num [cell]
    have hp : (0 : ℝ) < n := by exact_mod_cast (Nat.pos_of_ne_zero h)
    obtain ⟨hl, hu⟩ := ih (Nat.pos_of_ne_zero h)
    have hs := baseline_step n (Nat.pos_of_ne_zero h)
    have hi : 0 < 1/(n : ℝ) := by positivity
    have hupper := log_le_sub_one_of_pos (show 0 < 1+1/(n : ℝ) by positivity)
    have hmul := mul_le_mul_of_nonneg_left hupper hp.le
    have id₁ : (n : ℝ) * (1 + 1/(n : ℝ) - 1) = 1 := by field_simp; ring
    rw [id₁] at hmul
    have ht := log_lower (1/(n : ℝ)) hi.le
    have ht' := mul_le_mul_of_nonneg_left ht (show 0 ≤ (n : ℝ) + 1/2 by positivity)
    have id₂ : ((n : ℝ) + 1/2) * (2*(1/(n : ℝ))/(2+1/(n : ℝ))) = 1 := by
      have hden : 2+(1/(n : ℝ)) ≠ 0 := by positivity
      field_simp
    rw [id₂] at ht'
    have hnlog : log (((n+1 : ℕ) : ℝ)) = log (1+1/(n : ℝ)) + log (n : ℝ) := by
      rw [show (((n+1 : ℕ) : ℝ)) = (1+1/(n : ℝ)) * n by push_cast; field_simp,
        log_mul (by positivity) hp.ne']
    constructor
    · linarith
    · calc
        _ ≤ 1 + log (n : ℝ)/2 + log (1+1/(n : ℝ))/2 := by linarith
        _ = _ := by rw [hnlog]; ring

theorem kernel_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < kernel t ∧ kernel t ≤ 1+t/2 := by
  let n := ⌊exp t⌋₊
  have he : 1 ≤ exp t := by simpa using (Real.exp_le_exp.mpr ht)
  have hn : 0 < n := by exact (Nat.floor_pos).2 he
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hlo, hhi⟩ := (Nat.floor_eq_iff (exp_pos t).le).1 (show ⌊exp t⌋₊ = n from rfl)
  have hl : log (n : ℝ) ≤ t := by simpa using log_le_log hp hlo
  have hu : t < log ((n : ℝ)+1) := by simpa using log_lt_log (exp_pos t) hhi
  have hu' := log_le_sub_one_of_pos (show 0 < ((n : ℝ)+1)/n by positivity)
  rw [log_div (by positivity) hp.ne'] at hu'
  have hmul : (n : ℝ) * (((n : ℝ)+1)/n - 1) = 1 := by field_simp; ring
  have hm := mul_le_mul_of_nonneg_left hu' hp.le
  rw [hmul] at hm
  have hstrict : (n : ℝ) * (t - log (n : ℝ)) < 1 :=
    (mul_lt_mul_of_pos_left (sub_lt_sub_right hu _) hp).trans_le hm
  have eq : kernel t = cell n (log (n : ℝ)) - (n : ℝ) * (t - log (n : ℝ)) := by
    change cell n t = _
    unfold cell; ring
  rw [eq]
  obtain ⟨hb₁, hb₂⟩ := baseline n hn
  exact ⟨by linarith, by linarith [mul_nonneg hp.le (sub_nonneg.mpr hl)]⟩

#print axioms cell_eq_sum
#print axioms log_factorial_eq_vonMangoldt
#print axioms cell_jump
#print axioms baseline
#print axioms kernel_bounds

end RHResearch.FactorialKernel
