import Mathlib

open Real

namespace InnerSegmentation

/-! # Scalar Composition No-Go, Two-Component Transfer, and Spinor Current

This module formalizes:
1. **Scalar Composition No-Go**: Any positive, even function `S : ℝ → ℝ` satisfying
   additive-rapidity multiplicativity `S (η₁ + η₂) = S η₁ * S η₂` is identically `1`
   (no continuity assumption required).
2. **Two-Component Transfer ODE**: `(S, J) = (cosh, sinh)` solves `S' = J`, `J' = S`
   with `S(0) = 1`, `J(0) = 0`, conserves `S² - J² = 1`, is the **unique** global
   solution of the initial-value problem, and yields `S = 1 / √(1 - β²)` for `β = J / S`.
3. **Spinor Current Invariant**: For any two-component complex spinor `ψ : Fin 2 → ℂ`
   with `ρ₊ = ‖ψ 0‖²`, `ρ₋ = ‖ψ 1‖²`, `S = ρ₊ + ρ₋`, `J = ρ₊ - ρ₋`,
   we have `S² - J² = 4 ρ₊ ρ₋`, and for timelike current (`ρ₊ > 0, ρ₋ > 0`) with
   `n = √(S² - J²)` and `β = J / S`: `S / n = 1 / √(1 - β²)` and `n / S = √(1 - β²)`.
-/

/-- **Scalar Composition No-Go:** A positive, direction-symmetric scalar factor that composes
multiplicatively under additive rapidity must be identically `1`. -/
theorem scalar_composition_nogo (S : ℝ → ℝ)
    (hpos : ∀ η, 0 < S η)
    (heven : ∀ η, S (-η) = S η)
    (hmul : ∀ η₁ η₂, S (η₁ + η₂) = S η₁ * S η₂) :
    ∀ η, S η = 1 := by
  have h0 : S 0 = 1 := by
    have h := hmul 0 0
    simp only [add_zero] at h
    have h0pos : 0 < S 0 := hpos 0
    nlinarith
  intro η
  have hsq : S η ^ 2 = 1 := by
    have h := hmul η (-η)
    rw [add_neg_cancel, h0, heven η] at h
    nlinarith
  have hp : 0 < S η := hpos η
  nlinarith

/-- `(cosh, sinh)` solves the two-component transfer ODE `S' = J`, `J' = S` with `S(0)=1, J(0)=0`. -/
theorem transfer_ode_solution (η : ℝ) :
    HasDerivAt Real.cosh (Real.sinh η) η ∧
    HasDerivAt Real.sinh (Real.cosh η) η ∧
    Real.cosh 0 = 1 ∧ Real.sinh 0 = 0 :=
  ⟨Real.hasDerivAt_cosh η, Real.hasDerivAt_sinh η, Real.cosh_zero, Real.sinh_zero⟩

/-- Any differentiable solution of `S' = J, J' = S` conserves `S² - J²` identically. -/
theorem transfer_invariant_deriv {S J : ℝ → ℝ}
    (hS : ∀ η, HasDerivAt S (J η) η)
    (hJ : ∀ η, HasDerivAt J (S η) η) (η : ℝ) :
    HasDerivAt (fun x => S x ^ 2 - J x ^ 2) 0 η := by
  have dS : HasDerivAt (fun x => S x ^ 2) (2 * S η ^ 1 * J η) η := (hS η).pow 2
  have dJ : HasDerivAt (fun x => J x ^ 2) (2 * J η ^ 1 * S η) η := (hJ η).pow 2
  convert dS.sub dJ using 1
  ring

/-- Global uniqueness of the two-component transfer IVP `S' = J, J' = S, S(0)=1, J(0)=0`. -/
theorem transfer_ode_unique {S J : ℝ → ℝ}
    (hS : ∀ η, HasDerivAt S (J η) η)
    (hJ : ∀ η, HasDerivAt J (S η) η)
    (hS0 : S 0 = 1) (hJ0 : J 0 = 0) (η : ℝ) :
    S η = Real.cosh η ∧ J η = Real.sinh η := by
  have hplus : ∀ x, HasDerivAt (fun t => Real.exp (-t) * (S t + J t)) 0 x := by
    intro x
    have de : HasDerivAt (fun t => Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_neg x).exp
    have dSJ : HasDerivAt (fun t => S t + J t) (J x + S x) x := (hS x).add (hJ x)
    convert de.mul dSJ using 1
    ring
  have hminus : ∀ x, HasDerivAt (fun t => Real.exp t * (S t - J t)) 0 x := by
    intro x
    have de : HasDerivAt Real.exp (Real.exp x) x := Real.hasDerivAt_exp x
    have dSJ : HasDerivAt (fun t => S t - J t) (J x - S x) x := (hS x).sub (hJ x)
    convert de.mul dSJ using 1
    ring
  have cplus : Real.exp (-η) * (S η + J η) = 1 := by
    have hc := is_const_of_deriv_eq_zero (fun x => (hplus x).differentiableAt)
      (fun x => (hplus x).deriv) η 0
    simpa [hS0, hJ0] using hc
  have cminus : Real.exp η * (S η - J η) = 1 := by
    have hc := is_const_of_deriv_eq_zero (fun x => (hminus x).differentiableAt)
      (fun x => (hminus x).deriv) η 0
    simpa [hS0, hJ0] using hc
  have hp : S η + J η = Real.exp η := by
    have h := congrArg (fun z => Real.exp η * z) cplus
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at h
    exact h
  have hm : S η - J η = Real.exp (-η) := by
    have h := congrArg (fun z => Real.exp (-η) * z) cminus
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, mul_one] at h
    exact h
  rw [Real.cosh_eq, Real.sinh_eq]
  constructor <;> linarith

/-- Under `β = J / S = sinh η / cosh η`, `S = 1 / √(1 - β²)` and `D = 1 / S = √(1 - β²)`. -/
theorem transfer_lorentz_factor (η : ℝ) :
    let S := Real.cosh η
    let J := Real.sinh η
    let β := J / S
    S ^ 2 - J ^ 2 = 1 ∧
    S = 1 / √(1 - β ^ 2) ∧
    1 / S = √(1 - β ^ 2) := by
  dsimp only
  have hcpos : 0 < Real.cosh η := Real.cosh_pos η
  have hinv : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η
  have h1 : 1 - (Real.sinh η / Real.cosh η) ^ 2 = (1 / Real.cosh η) ^ 2 := by
    field_simp [hcpos.ne']
    linarith
  have hsqrt : √(1 - (Real.sinh η / Real.cosh η) ^ 2) = 1 / Real.cosh η := by
    rw [h1, Real.sqrt_sq (div_nonneg zero_le_one hcpos.le)]
  refine ⟨hinv, ?_, hsqrt.symm⟩
  rw [hsqrt, one_div_one_div]

/-- Exact spinor current identity `S² - J² = 4 ρ₊ ρ₋` and invariant density ratio `S / n = γ`. -/
theorem spinor_current_identity (ψ : Fin 2 → ℂ) :
    let ρp := Complex.normSq (ψ 0)
    let ρm := Complex.normSq (ψ 1)
    let S := ρp + ρm
    let J := ρp - ρm
    S ^ 2 - J ^ 2 = 4 * ρp * ρm := by
  dsimp only
  ring

/-- For a timelike two-component spinor (`ρ₊ > 0, ρ₋ > 0`), `S / n = 1 / √(1 - β²)` and
`n / S = √(1 - β²)` where `n = √(S² - J²)` and `β = J / S`. -/
theorem spinor_current_lorentz {ψ : Fin 2 → ℂ}
    (hp : 0 < Complex.normSq (ψ 0)) (hm : 0 < Complex.normSq (ψ 1)) :
    let ρp := Complex.normSq (ψ 0)
    let ρm := Complex.normSq (ψ 1)
    let S := ρp + ρm
    let J := ρp - ρm
    let n := √(S ^ 2 - J ^ 2)
    let β := J / S
    0 < n ∧
    n / S = √(1 - β ^ 2) ∧
    S / n = 1 / √(1 - β ^ 2) := by
  dsimp only
  set ρp := Complex.normSq (ψ 0)
  set ρm := Complex.normSq (ψ 1)
  set S := ρp + ρm
  set J := ρp - ρm
  have hSpos : 0 < S := add_pos hp hm
  have hinv : S ^ 2 - J ^ 2 = 4 * ρp * ρm := by dsimp [S, J]; ring
  have hinvpos : 0 < S ^ 2 - J ^ 2 := by rw [hinv]; positivity
  have hnpos : 0 < √(S ^ 2 - J ^ 2) := Real.sqrt_pos.mpr hinvpos
  have hratio : 1 - (J / S) ^ 2 = (S ^ 2 - J ^ 2) / S ^ 2 := by
    field_simp [hSpos.ne']
  have hns : √(S ^ 2 - J ^ 2) / S = √(1 - (J / S) ^ 2) := by
    rw [hratio, Real.sqrt_div hinvpos.le, Real.sqrt_sq hSpos.le]
  refine ⟨hnpos, hns, ?_⟩
  rw [← hns, one_div_div]

end InnerSegmentation

#print axioms InnerSegmentation.scalar_composition_nogo
#print axioms InnerSegmentation.transfer_ode_solution
#print axioms InnerSegmentation.transfer_invariant_deriv
#print axioms InnerSegmentation.transfer_ode_unique
#print axioms InnerSegmentation.transfer_lorentz_factor
#print axioms InnerSegmentation.spinor_current_identity
#print axioms InnerSegmentation.spinor_current_lorentz
