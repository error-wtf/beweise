/-
FirstOrderCone.lean — N9 (SSZ theory line, D4, 22.11.2026): two first-order lattice laws, formalized
SEPARATELY. Pure algebra on ℂ; the lattice laws themselves are hypotheses (see README).

Law D (diffusion — this is N9's object, D4 machine script line 24–26: ∂ₜΞ = αΔΞ by explicit Euler):
    Ξ(x,t+1) − Ξ(x,t) = +Σ_j c_j (Ξ(x+δ_j,t) − Ξ(x,t)),   c_j ≥ 0.
  Under e^{i(kx−ωt)}:  e^{−iω} = ξ_D(k) = 1 + Σ_j c_j (e^{ikδ_j} − 1) = (1 − Σ_j c_j) + Σ_j c_j e^{ikδ_j},
  a convex combination of 1 and the phasors e^{ikδ_j} when Σ_j c_j ≤ 1. Theorems `diffusion_*`:
  ‖ξ_D‖ ≤ 1; for Σ_j c_j < 1, ‖ξ_D‖ = 1 forces Σ_j c_j(1 − cos kδ_j) = 0 and Σ_j c_j sin kδ_j = 0
  (every mode with a real frequency has e^{ikδ_j} = 1 for all j with c_j > 0): no light cone.

Law A (anti-diffusion — the time-reverse law; explicit Euler for ∂ₜΞ = −αΔΞ):
    Ξ(x,t+1) − Ξ(x,t) = −Σ_j c_j (Ξ(x+δ_j,t) − Ξ(x,t)).
  ξ_A(k) = 1 − Σ_j c_j (e^{ikδ_j} − 1) = A − iB with A = 1 + Σ_j c_j(1 − cos kδ_j) ≥ 1,
  B = Σ_j c_j sin kδ_j. Theorems `antiDiffusion_*`: ‖ξ_A‖² = A² + B², ‖ξ_A‖ ≥ 1, and ‖ξ_A‖ = 1
  forces A = 1 and B = 0. Modes grow; a real frequency only where all e^{ikδ_j} = 1.

Korrektur 04.12.2026: die frühere Fassung dieser Datei nannte in der Kopfzeile Gesetz D und bewies
die Verstärker-Identität von Gesetz A (Vorzeichen). Die algebraischen Sätze bleiben (unter dem
Namen antiDiffusion_*), Gesetz D ist jetzt eigens formalisiert. Ein grüner Kernel-Replay prüft die
algebraische Aussage, nicht ihre Zuordnung zu einem Gittergesetz.
-/
import Mathlib

open Finset BigOperators Real

/-! ### Gesetz D: Diffusion (N9) -/

/-- Verstärker von Ξ(t+1) − Ξ(t) = Σ_j c_j (Ξ(x+δ_j,t) − Ξ(x,t)) unter e^{i(kx−ωt)}: ξ = (1 − Σc(1−cos)) + i Σc sin. -/
theorem diffusionAmplifier (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ) :
    ((1 - ∑ j, c j * (1 - Real.cos (k * δ j)) : ℝ) : ℂ) + Complex.I * ((∑ j, c j * Real.sin (k * δ j) : ℝ) : ℂ)
      = 1 + ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1) := by
  have hterm (j : Fin n) : c j * (Complex.exp (Complex.I * (k * δ j)) - 1)
      = ((c j * (1 - Real.cos (k * δ j)) * (-1) : ℝ) : ℂ) + Complex.I * ((c j * Real.sin (k * δ j) : ℝ) : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Finset.sum_mul]
  push_cast
  ring

theorem diffusion_sqNorm (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ) :
    (‖(1 : ℂ) + ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1)‖ : ℝ) ^ 2
      = (1 - ∑ j, c j * (1 - Real.cos (k * δ j))) ^ 2 + (∑ j, c j * Real.sin (k * δ j)) ^ 2 := by
  have hz := diffusionAmplifier n c δ k
  rw [← hz, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, one_mul]
  ring

/-- Pairwise form of T² − C² − B²: every summand is nonnegative for c_j ≥ 0. -/
theorem diffusion_pairwise (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ) :
    (∑ j, c j) ^ 2 - (∑ j, c j * Real.cos (k * δ j)) ^ 2 - (∑ j, c j * Real.sin (k * δ j)) ^ 2
      = ∑ j, ∑ l, c j * c l * (1 - Real.cos (k * δ j - k * δ l)) := by
  simp only [sq, Finset.sum_mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Real.cos_sub]
  ring

/-- Gesetz D mit c_j ≥ 0 und Σ c_j ≤ 1: der Verstärker ist eine konvexe Kombination, also ‖ξ_D‖ ≤ 1. -/
theorem diffusion_contractive (n : ℕ) (c δ : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) (hsum : ∑ j, c j ≤ 1)
    (k : ℝ) : ‖(1 : ℂ) + ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1)‖ ≤ 1 := by
  have hsq := diffusion_sqNorm n c δ k
  have hkey := diffusion_pairwise n c δ k
  have hD : 0 ≤ ∑ j, ∑ l, c j * c l * (1 - Real.cos (k * δ j - k * δ l)) :=
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg (hc j) (hc l)) (by have := Real.cos_le_one (k * δ j - k * δ l); linarith)
  have hS : 0 ≤ ∑ j, c j * (1 - Real.cos (k * δ j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (by have := Real.cos_le_one (k * δ j); linarith)
  have hSC : (∑ j, c j * (1 - Real.cos (k * δ j))) + (∑ j, c j * Real.cos (k * δ j)) = ∑ j, c j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have hT : 0 ≤ ∑ j, c j := Finset.sum_nonneg fun j _ => hc j
  have hB := sq_nonneg (∑ j, c j * Real.sin (k * δ j))
  have hpos := Complex.norm_nonneg ((1 : ℂ) + ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1))
  nlinarith

/-- Gesetz D mit Σ c_j < 1: Betrag 1 (reelle Frequenz) erzwingt Σ c_j(1 − cos kδ_j) = 0 und Σ c_j sin kδ_j = 0. -/
theorem diffusion_modulusOne (n : ℕ) (c δ : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) (hsum : ∑ j, c j < 1)
    (k : ℝ) (h : ‖(1 : ℂ) + ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1)‖ = 1) :
    (∑ j, c j * (1 - Real.cos (k * δ j))) = 0 ∧ (∑ j, c j * Real.sin (k * δ j)) = 0 := by
  have hsq := diffusion_sqNorm n c δ k
  have hkey := diffusion_pairwise n c δ k
  rw [h] at hsq
  norm_num at hsq
  set S : ℝ := ∑ j, c j * (1 - Real.cos (k * δ j)) with hSdef
  set C : ℝ := ∑ j, c j * Real.cos (k * δ j) with hCdef
  set B : ℝ := ∑ j, c j * Real.sin (k * δ j) with hBdef
  set T : ℝ := ∑ j, c j with hTdef
  set D : ℝ := ∑ j, ∑ l, c j * c l * (1 - Real.cos (k * δ j - k * δ l)) with hDdef
  have hSC : S + C = T := by
    rw [hSdef, hCdef, hTdef, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have hmain : (0 : ℝ) = 2 * S * (1 - T) + D := by
    have h1 : (1 : ℝ) - ((1 - S) ^ 2 + B ^ 2) = 2 * S * (1 - T) + D := by
      linear_combination (C + T - S) * hSC + hkey
    rw [← hsq] at h1
    linarith
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ =>
    mul_nonneg (hc j) (by have := Real.cos_le_one (k * δ j); linarith)
  have hD : 0 ≤ D := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
    mul_nonneg (mul_nonneg (hc j) (hc l)) (by have := Real.cos_le_one (k * δ j - k * δ l); linarith)
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hc j
  have hS1 : S * (1 - T) = 0 := by nlinarith
  have hS0 : S = 0 := by
    rcases mul_eq_zero.mp hS1 with h0 | h0
    · exact h0
    · exfalso; linarith
  rw [hS0] at hsq
  simp only [sub_zero, one_pow] at hsq
  have hB2 : B ^ 2 = 0 := by linarith
  have hB0 : B = 0 := by
    by_contra hB
    have hp : 0 < |B| ^ 2 := pow_pos (abs_pos.mpr hB) 2
    rw [sq_abs B] at hp
    linarith
  exact ⟨hS0, hB0⟩

/-! ### Gesetz A: Antidiffusion (Zeitumkehr von Gesetz D) -/

/-- Verstärker von Ξ(t+1) − Ξ(t) = −Σ_j c_j (Ξ(x+δ_j,t) − Ξ(x,t)) unter e^{i(kx−ωt)}: ξ = (1 + Σc(1−cos)) − i Σc sin. -/
theorem antiDiffusionAmplifier (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ) :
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

theorem antiDiffusion_sqNorm (n : ℕ) (c δ : Fin n → ℝ) (k : ℝ) :
    (‖(1 : ℂ) - ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1)‖ : ℝ) ^ 2
      = (1 + ∑ j, c j * (1 - Real.cos (k * δ j))) ^ 2 + (∑ j, c j * Real.sin (k * δ j)) ^ 2 := by
  have hz := antiDiffusionAmplifier n c δ k
  rw [← hz, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_sub, one_mul]
  ring

/-- Gesetz A mit c_j ≥ 0: jeder Modus wächst (‖ξ_A‖ ≥ 1). -/
theorem antiDiffusion_grows (n : ℕ) (c δ : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) (k : ℝ) :
    (1 : ℝ) ≤ ‖(1 : ℂ) - ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1)‖ := by
  have hS : 0 ≤ ∑ j, c j * (1 - Real.cos (k * δ j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (by have := Real.cos_le_one (k * δ j); linarith)
  have h2 := antiDiffusion_sqNorm n c δ k
  have hB := sq_nonneg (∑ j, c j * Real.sin (k * δ j))
  have hpos := Complex.norm_nonneg ((1 : ℂ) - ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1))
  nlinarith

/-- Gesetz A: Betrag 1 (reelle Frequenz) erzwingt Σ c_j(1 − cos kδ_j) = 0 und Σ c_j sin kδ_j = 0. -/
theorem antiDiffusion_modulusOne (n : ℕ) (c δ : Fin n → ℝ) (hc : ∀ j, 0 ≤ c j) (k : ℝ)
    (h : ‖(1 : ℂ) - ∑ j, c j * (Complex.exp (Complex.I * (k * δ j)) - 1)‖ = 1) :
    (∑ j, c j * (1 - Real.cos (k * δ j))) = 0 ∧ (∑ j, c j * Real.sin (k * δ j)) = 0 := by
  have h2 := antiDiffusion_sqNorm n c δ k
  have hS : 0 ≤ ∑ j, c j * (1 - Real.cos (k * δ j)) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hc j) (by have := Real.cos_le_one (k * δ j); linarith)
  have hB := sq_nonneg (∑ j, c j * Real.sin (k * δ j))
  rw [h] at h2
  norm_num at h2
  constructor <;> nlinarith

#print axioms diffusionAmplifier
#print axioms diffusion_sqNorm
#print axioms diffusion_pairwise
#print axioms diffusion_contractive
#print axioms diffusion_modulusOne
#print axioms antiDiffusionAmplifier
#print axioms antiDiffusion_sqNorm
#print axioms antiDiffusion_grows
#print axioms antiDiffusion_modulusOne
