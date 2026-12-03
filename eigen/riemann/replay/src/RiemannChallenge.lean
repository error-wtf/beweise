module

public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-! # Standalone specification of the bounded-band reduction

This module uses only Mathlib definitions. It states the goal, without
importing the producer, assuming RH, or proving the residual nonvanishing. -/

@[expose] public section

namespace RiemannChallenge

/-- Half of the entire Riemann xi function in the normalization of the challenge. -/
noncomputable def halfXi (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 4

/-- Only an equivalence is requested. The positive height is unbounded above. -/
def Statement : Prop := RiemannHypothesis ↔
  (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → (1 / 5 : ℝ) < s.im → halfXi s ≠ 0)

end RiemannChallenge
