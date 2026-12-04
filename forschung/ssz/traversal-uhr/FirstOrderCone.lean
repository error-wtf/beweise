/-
FirstOrderCone.lean — N9 (SSZ theory line, D4): a first-order local Ξ-law with nonnegative
neighbour weights is diffusive: for every wave number k the one-step amplification factor has
squared modulus exactly A² + B² with A = 1 + Σ_j c_j (1 − cos kδ_j) ≥ 1 and B = Σ_j c_j sin kδ_j,
hence modulus ≥ 1. Modulus 1 (a real frequency, i.e. a light cone) is only possible when A = 1
and B = 0. Pure algebra on ℂ; the lattice law itself is the hypothesis (see README).
-/
import Mathlib

open Finset BigOperators Real

/-- Amplification factor of Ξ(t+1) − Ξ(t) = Σ_j c_j (Ξ(x+δ_j,t) − Ξ(x,t)) under e^{i(kx−ωt)}. -/
theorem firstOrderAmplifier (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ) :
    ((1 + ∑ j, c j * (1 - Real.cos (k * δ j)) : ℝ) : ℂ) - Complex.I * ((∑ j, c j * Real.sin (k * δ j) : ℝ) : ℂ)
      = 1 - ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1) := by
  have hterm (j : Fin n) : c j * (Complex.exp (Complex.I * (k * δ j)) - 1)
      = ((c j * (Real.cos (k * δ j) - 1) : ℝ) : ℂ) + Complex.I * ((c j * Real.sin (k * δ j) : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
  have hX : (∑ j, c j * (1 - Real.cos (k * δ j)) : ℝ) = -∑ j, c j * (Real.cos (k * δ j) - 1) := by
    rw [show (∑ j, c j * (1 - Real.cos (k * δ j)) : ℝ) = ∑ j, -(c j * (Real.cos (k * δ j) - 1)) from
      Finset.sum_congr rfl (fun j _ => by ring), Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, hX]
  push_cast
  ring

theorem firstOrder_sqNorm (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ) :
    (‖(1 : ℂ) - ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1)‖ : ℝ) ^ 2
      = (1 + ∑ j, c j * (1 - Real.cos (k * δ j))) ^ 2 + (∑ j, c j * Real.sin (k * δ j)) ^ 2 := by
  have hz := firstOrderAmplifier n c δ k
  rw [← hz, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_sub, one_mul]
  ring

theorem firstOrder_noCone (n : ℕ) (c δ : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) (k : ℝ) :
    (1 : ℝ) ≤ ‖(1 : ℂ) - ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1)‖ := by
  have hS : 0 ≤ ∑ j, c j * (1 - Real.cos (k * δ j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (by have := Real.cos_le_one (k * δ j); linarith)
  have h2 := firstOrder_sqNorm n c δ k
  have hB := sq_nonneg (∑ j, c j * Real.sin (k * δ j))
  have hpos := Complex.norm_nonneg ((1 : ℂ) - ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1))
  nlinarith

/-- Modulus one (real frequency) forces A = 1 and B = 0. -/
theorem firstOrder_modulusOne (n : ℕ) (c δ : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) (k : ℝ)
    (h : ‖(1 : ℂ) - ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1)‖ = 1) :
    ∑ j, c j * (1 - Real.cos (k * δ j)) = 0 ∧ ∑ j, c j * Real.sin (k * δ j) = 0 := by
  have h2 := firstOrder_sqNorm n c δ k
  have hS : 0 ≤ ∑ j, c j * (1 - Real.cos (k * δ j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (by have := Real.cos_le_one (k * δ j); linarith)
  have hB := sq_nonneg (∑ j, c j * Real.sin (k * δ j))
  rw [h] at h2
  norm_num at h2
  constructor <;> nlinarith

#print axioms firstOrderAmplifier
#print axioms firstOrder_sqNorm
#print axioms firstOrder_noCone
#print axioms firstOrder_modulusOne
