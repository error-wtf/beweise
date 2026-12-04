/-
SecondOrderCone.lean — N9 construction space (1) (SSZ theory line, D4): the canonical SECOND-order
lattice law is hyperbolic exactly under the CFL condition. REFERENCE MODEL on lattice kinematics —
not derived from the segment dynamics (README). Pure algebra on ℂ; the lattice law is a hypothesis.

Law W (discrete wave equation, one space direction; several directions enter as a sum of λ_i² terms):
    Ξ_j^{n+1} − 2 Ξ_j^n + Ξ_j^{n−1} = λ² (Ξ_{j+1}^n − 2 Ξ_j^n + Ξ_{j−1}^n),   λ = c τ / h.
Ansatz Ξ_j^n = z^n e^{ikjh} (z = e^{−iωτ}):   z² − 2z + 1 = λ² z (e^{ikh} − 2 + e^{−ikh}),
and since e^{ikh} − 2 + e^{−ikh} = 2cos(kh) − 2 = −4 sin²(kh/2) this is   z² − 2 a z + 1 = 0,
    a = 1 − 2 λ² sin²(kh/2)                                                     (secondOrderCharPoly)
|a| ≤ 1  → every root has modulus 1 (real frequency — a light cone)             (unitCircleRoot)
|a| > 1  → no root has modulus 1 (one root grows: instability)                   (noUnitRoot)
|a| ≤ 1 ↔ λ² sin²(kh/2) ≤ 1 (cfl_iff); λ² ≤ 1 suffices for all k (cfl_sufficient)
and is necessary (cfl_necessary, mode kh = π).
-/
import Mathlib

open Finset BigOperators Real

/-- Half-angle identity cos x = 1 − 2 sin²(x/2) (from cos(2y) = 2cos²y − 1 and cos(2y) = cos²y − sin²y). -/
theorem cos_half_angle (x : ℝ) : Real.cos x = 1 - 2 * (Real.sin (x / 2)) ^ 2 := by
  have h1 := Real.cos_two_mul (x / 2)
  have h2 := Real.cos_add (x / 2) (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h1
  rw [show x / 2 + x / 2 = x by ring] at h2
  nlinarith

/-- Amplification polynomial of the discrete wave equation under Ξ_j^n = z^n e^{ikjh}. -/
theorem secondOrderCharPoly (z : ℂ) (hk lam : ℝ) :
    z ^ 2 - 2 * z + 1 = ((lam ^ 2 : ℝ) : ℂ) * z * (Complex.exp (Complex.I * hk) - 2 + Complex.exp (-(Complex.I * hk)))
      ↔ z ^ 2 - ((2 * (1 - 2 * lam ^ 2 * (Real.sin (hk / 2)) ^ 2) : ℝ) : ℂ) * z + 1 = 0 := by
  have e1 : Complex.exp (Complex.I * hk) = (Real.cos hk : ℂ) + Complex.I * (Real.sin hk : ℂ) := by
    rw [mul_comm Complex.I, Complex.exp_mul_I]
    push_cast
    ring
  have e2 : Complex.exp (-(Complex.I * hk)) = (Real.cos hk : ℂ) - Complex.I * (Real.sin hk : ℂ) := by
    rw [show -(Complex.I * hk) = (-hk) * Complex.I by ring, Complex.exp_mul_I, Complex.cos_neg,
      Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  have e3 := cos_half_angle hk
  rw [e1, e2, e3]
  push_cast
  constructor <;> intro h <;> linear_combination h

/-- |a| ≤ 1: every root of z² − 2az + 1 has modulus 1 — real frequencies, a light cone. -/
theorem unitCircleRoot (a : ℝ) (ha : |a| ≤ 1) (z : ℂ)
    (h : z ^ 2 - ((2 * a : ℝ) : ℂ) * z + 1 = 0) : ‖z‖ = 1 := by
  have ha2 : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha]
  have hr : 0 ≤ 1 - a ^ 2 := by linarith
  push_cast at h
  have hw : (z - (a : ℂ)) ^ 2 = -((1 - a ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination h
  push_cast at hw
  have hc : ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) ^ 2 = 1 - (a : ℂ) ^ 2 := by
    have hc0 := congrArg (fun t : ℝ => (t : ℂ)) (Real.sq_sqrt hr)
    push_cast at hc0
    exact hc0
  have hf : (z - (a : ℂ) - Complex.I * ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ))
      * (z - (a : ℂ) + Complex.I * ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ)) = 0 := by
    linear_combination hw + hc - ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) ^ 2 * Complex.I_mul_I
  have hnorm : ∀ w : ℂ, w = (a : ℂ) + Complex.I * ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) ∨
      w = (a : ℂ) - Complex.I * ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) → ‖w‖ ^ 2 = (a : ℝ) ^ 2 + Real.sqrt (1 - a ^ 2) ^ 2 := by
    intro w hw'
    rcases hw' with hw' | hw'
    · rw [hw', Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul]
      ring
    · rw [hw', Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, one_mul]
      ring
  have hz' : z = (a : ℂ) + Complex.I * ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) ∨
      z = (a : ℂ) - Complex.I * ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) := by
    rcases mul_eq_zero.mp hf with h1 | h1
    · left; linear_combination h1
    · right; linear_combination h1
  have h2 := hnorm z hz'
  have h3 := Real.sq_sqrt hr
  have hpos := Complex.norm_nonneg z
  nlinarith

/-- |a| > 1: no root of z² − 2az + 1 has modulus 1 (one root grows — instability). -/
theorem noUnitRoot (a : ℝ) (ha : 1 < |a|) (z : ℂ)
    (h : z ^ 2 - ((2 * a : ℝ) : ℂ) * z + 1 = 0) : ‖z‖ ≠ 1 := by
  intro hn
  have hz : z ≠ 0 := by
    intro h0
    rw [h0] at hn
    norm_num at hn
  have hdiv : z - ((2 * a : ℝ) : ℂ) + z ⁻¹ = 0 := by
    have hk := congrArg (fun w : ℂ => w * z ⁻¹) h
    rw [zero_mul] at hk
    calc z - ((2 * a : ℝ) : ℂ) + z ⁻¹ = (z ^ 2 - ((2 * a : ℝ) : ℂ) * z + 1) * z ⁻¹ := by
          field_simp
      _ = 0 := hk
  rw [Complex.inv_eq_conj hn] at hdiv
  have hre := congrArg Complex.re hdiv
  simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.conj_re, Complex.zero_re] at hre
  have hare : a = z.re := by linarith
  have hle := Complex.abs_re_le_norm z
  rw [← hare, hn] at hle
  linarith

/-- CFL: |a| ≤ 1 ⟺ λ² sin²(kh/2) ≤ 1. -/
theorem cfl_iff (lam hk : ℝ) : |1 - 2 * lam ^ 2 * (Real.sin (hk / 2)) ^ 2| ≤ 1 ↔ lam ^ 2 * (Real.sin (hk / 2)) ^ 2 ≤ 1 := by
  rw [abs_le]
  have hs : 0 ≤ lam ^ 2 * (Real.sin (hk / 2)) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  constructor
  · intro h; nlinarith
  · intro h; constructor <;> nlinarith

/-- λ² ≤ 1 is sufficient for every wave number. -/
theorem cfl_sufficient (lam hk : ℝ) (hl : lam ^ 2 ≤ 1) : lam ^ 2 * (Real.sin (hk / 2)) ^ 2 ≤ 1 := by
  have h1 := Real.neg_one_le_sin (hk / 2)
  have h2 := Real.sin_le_one (hk / 2)
  have hs : (Real.sin (hk / 2)) ^ 2 ≤ 1 := by nlinarith
  have hle := mul_le_mul_of_nonneg_left hs (sq_nonneg lam)
  rw [mul_one] at hle
  exact hle.trans hl

/-- λ² ≤ 1 is necessary: the mode kh = π has sin²(π/2) = 1. -/
theorem cfl_necessary (lam : ℝ) (h : ∀ hk : ℝ, lam ^ 2 * (Real.sin (hk / 2)) ^ 2 ≤ 1) : lam ^ 2 ≤ 1 := by
  have hp := h Real.pi
  rw [Real.sin_pi_div_two] at hp
  simpa using hp

#print axioms cos_half_angle
#print axioms secondOrderCharPoly
#print axioms unitCircleRoot
#print axioms noUnitRoot
#print axioms cfl_iff
#print axioms cfl_sufficient
#print axioms cfl_necessary
