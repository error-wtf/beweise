import Mathlib

set_option autoImplicit false

open scoped BigOperators

namespace CarmenCore

noncomputable section

/- CC-01/02: event index is not physical time. No spatial assumption. -/
def phase (n : ℕ) : ℕ := n % 4
def angle (n : ℕ) : ℝ := (n : ℝ) * (Real.pi / 2)

theorem phase_lt_four (n : ℕ) : phase n < 4 := by
  exact Nat.mod_lt n (by decide)

theorem phase_period (n : ℕ) : phase (n + 4) = phase n := by
  unfold phase
  omega

theorem phase_first_return (n : ℕ) (hn : 0 < n) (h : phase n = 0) : 4 ≤ n := by
  unfold phase at h
  omega

theorem phase_not_injective : ¬ Function.Injective phase := by
  intro h
  have he : phase 0 = phase 4 := by decide
  have hh := h he
  omega

theorem quarter_angle (n : ℕ) : angle (n+1) - angle n = Real.pi / 2 := by
  simp only [angle, Nat.cast_add, Nat.cast_one]
  ring

theorem full_angle (n : ℕ) : angle (n+4) - angle n = 2*Real.pi := by
  unfold angle
  push_cast
  ring

theorem four_from_quarter (N : ℝ) (h : N*(Real.pi/2) = 2*Real.pi) : N = 4 := by
  have hp := Real.pi_pos
  have hh : (N-4)*Real.pi = 0 := by linarith [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (ne_of_gt hp))

/- The abstract cyclic rule exists for ANY number of phases. -/
theorem arbitrary_cycle (m n : ℕ) : (n+m)%m = n%m := by
  simp [Nat.add_mod]

theorem four_phase_does_not_fix_duration (a b : ℝ) (ha : 0<a) (hb : 0<b) (hab : a≠b) :
    0 < 4*a ∧ 0 < 4*b ∧ 4*a ≠ 4*b := by
  refine ⟨by linarith, by linarith, ?_⟩
  intro h
  apply hab
  linarith

/- The original θ and φ growth formula is kept separate from physical time. -/
noncomputable def golden : ℝ := (1 + Real.sqrt 5)/2
noncomputable def growth (R : ℝ) (n : ℕ) : ℝ := R * golden^n

theorem golden_sq : golden^2 = golden+1 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold golden
  nlinarith

theorem golden_gt_one : 1 < golden := by
  have hs := Real.sqrt_nonneg (5:ℝ)
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  unfold golden
  by_contra hn
  push_neg at hn
  have hh : 0 ≤ (1-Real.sqrt 5)*(1+Real.sqrt 5) := by
    apply mul_nonneg <;> linarith
  nlinarith

theorem golden_pos : 0 < golden := lt_trans (by norm_num) golden_gt_one

theorem golden_unique_positive (g : ℝ) (hg : 0<g) (h : g^2=g+1) : g=golden := by
  have hh : (g-golden)*(g+golden-1)=0 := by
    nlinarith [golden_sq]
  have hp : 0<g+golden-1 := by linarith [golden_gt_one]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right (ne_of_gt hp))

theorem growth_step (R : ℝ) (n : ℕ) : growth R (n+1) = golden*growth R n := by
  unfold growth
  rw [pow_succ]
  ring

theorem growth_cycle (R : ℝ) (n : ℕ) : growth R (n+4) = golden^4 * growth R n := by
  unfold growth
  rw [pow_add]
  ring

theorem growth_fibonacci (R : ℝ) (n : ℕ) :
    growth R (n+2) = growth R (n+1)+growth R n := by
  simp only [growth, pow_add, pow_one]
  rw [golden_sq]
  ring

theorem growth_positive (R : ℝ) (hR : 0<R) (n : ℕ) : 0<growth R n := by
  exact mul_pos hR (pow_pos golden_pos _)

theorem growth_strict_step (R : ℝ) (hR : 0<R) (n : ℕ) :
    growth R n < growth R (n+1) := by
  rw [growth_step]
  have h := mul_pos (sub_pos.mpr golden_gt_one) (growth_positive R hR n)
  nlinarith

theorem growth_state_not_periodic (R : ℝ) (hR : 0<R) (n : ℕ) :
    growth R n < growth R (n+4) := by
  have h0 := growth_strict_step R hR n
  have h1 := growth_strict_step R hR (n+1)
  have h2 := growth_strict_step R hR (n+2)
  have h3 := growth_strict_step R hR (n+3)
  exact lt_trans h0 (lt_trans h1 (lt_trans h2 h3))

theorem fibonacci_ratio_selects_golden (g : ℝ) (hg : 0<g) (R : ℝ) (hR : R≠0)
    (h : R*g^2=R*g+R) : g=golden := by
  apply golden_unique_positive g hg
  have he : R*(g^2-g-1)=0 := by nlinarith
  have hz := (mul_eq_zero.mp he).resolve_left hR
  linarith

end

end CarmenCore
