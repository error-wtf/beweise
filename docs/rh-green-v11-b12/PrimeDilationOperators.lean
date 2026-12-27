import Mathlib
noncomputable section
namespace GreenV11.B12
def step (p : ℕ) (f : ℝ → ℝ) (x : ℝ) := f x - f (x/p)/p
theorem jump (p : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    step p f x - f x = -f (x/p)/p := by unfold step; ring
theorem commute (p q : ℕ) (f : ℝ → ℝ) : step p (step q f) = step q (step p f) := by
  funext x
  simp only [step, div_eq_mul_inv]
  rw [show x * (p : ℝ)⁻¹ * (q : ℝ)⁻¹ = x * (q : ℝ)⁻¹ * (p : ℝ)⁻¹ by ring]
  ring
theorem eigen (P : List ℕ) (f : ℝ → ℝ) (w : ℕ → ℝ)
    (h : ∀ (p : ℕ) (x : ℝ), f (x/p) = w p * f x) (x : ℝ) :
    P.foldr step f x = (P.map fun p => 1-w p/p).prod * f x := by
  induction P generalizing x with
  | nil => simp
  | cons p P ih =>
    simp only [List.foldr_cons, step, List.map_cons, List.prod_cons, ih, h]
    ring
end GreenV11.B12
