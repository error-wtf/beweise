import Mathlib

open Finset
open scoped BigOperators

namespace FrequencyLoopNoGo

noncomputable def loop (ν : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, Real.log (ν i / ν (i + 1))

theorem open_chain (ν : ℕ → ℝ) (h : ∀ i, 0 < ν i) (n : ℕ) :
    loop ν n = Real.log (ν 0) - Real.log (ν n) := by
  induction n with
  | zero => simp [loop]
  | succ n ih =>
    rw [loop, sum_range_succ]
    change loop ν n + Real.log (ν n / ν (n+1)) = _
    rw [ih, Real.log_div (h n).ne' (h (n+1)).ne']
    ring

theorem closed_chain (ν : ℕ → ℝ) (h : ∀ i, 0 < ν i) (n : ℕ) (hc : ν n = ν 0) :
    loop ν n = 0 := by rw [open_chain ν h n, hc, sub_self]

/-- Same closed observation on any two spacetimes, even when all vertex frequencies differ. -/
theorem indistinguishable (ν μ : ℕ → ℝ) (hν : ∀ i, 0 < ν i) (hμ : ∀ i, 0 < μ i)
    (n : ℕ) (hcν : ν n = ν 0) (hcμ : μ n = μ 0) : loop ν n = loop μ n := by
  rw [closed_chain ν hν n hcν, closed_chain μ hμ n hcμ]

#print axioms open_chain
#print axioms closed_chain
#print axioms indistinguishable
end FrequencyLoopNoGo
