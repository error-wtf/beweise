import Mathlib

open scoped Matrix
open Matrix

namespace ReferenceQuantumWalk

/-- A specified reference coin, not selected by SSZ postulates. -/
noncomputable def coin (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ), -Complex.I * (Real.sin θ : ℂ);
    -Complex.I * (Real.sin θ : ℂ), (Real.cos θ : ℂ)]

theorem coin_two_sided (θ : ℝ) : (coin θ)ᴴ * coin θ = 1 ∧ coin θ * (coin θ)ᴴ = 1 := by
  have hi := Real.cos_sq_add_sin_sq θ
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [coin, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re] <;> nlinarith

abbrev State (X : Type*) := X → Fin 2 → ℂ

noncomputable def onSite {X : Type*} (θ : X → ℝ) (ψ : State X) : State X :=
  fun x => (coin (θ x)).mulVec (ψ x)

def transport {X : Type*} (l r : X → X) (ψ : State X) : State X :=
  fun x => ![ψ (l x) 0, ψ (r x) 1]

noncomputable def update {X : Type*} (l r : X → X) (θ : X → ℝ) (ψ : State X) : State X :=
  transport l r (onSite θ ψ)

noncomputable def density (v : Fin 2 → ℂ) : ℝ := Complex.normSq (v 0) + Complex.normSq (v 1)

noncomputable def probability {X : Type*} [Fintype X] (ψ : State X) : ℝ := ∑ x, density (ψ x)

theorem density_coin (θ : ℝ) (v : Fin 2 → ℂ) : density ((coin θ).mulVec v) = density v := by
  have h := Real.cos_sq_add_sin_sq θ
  simp [density, coin, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.cos_ofReal_re,
    Complex.sin_ofReal_re]
  linear_combination ((v 0).re^2 + (v 0).im^2 + (v 1).re^2 + (v 1).im^2) * h

theorem probability_update {X : Type*} [Fintype X] (l r : X ≃ X) (θ : X → ℝ) (ψ : State X) :
    probability (update l r θ ψ) = probability ψ := by
  calc
    _ = ∑ x, density (onSite θ ψ x) := by
      simp only [probability, update, transport, density, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.sum_add_distrib]
      rw [Equiv.sum_comp l (fun x => Complex.normSq (onSite θ ψ x 0)),
          Equiv.sum_comp r (fun x => Complex.normSq (onSite θ ψ x 1))]
    _ = probability ψ := Finset.sum_congr rfl (fun x _ => density_coin (θ x) (ψ x))

noncomputable def undo {X : Type*} (l r : X ≃ X) (θ : X → ℝ) (ψ : State X) : State X :=
  fun x => (coin (θ x))ᴴ *ᵥ transport l.symm r.symm ψ x

theorem update_reversible {X : Type*} (l r : X ≃ X) (θ : X → ℝ) :
    Function.LeftInverse (undo l r θ) (update l r θ) ∧
    Function.RightInverse (undo l r θ) (update l r θ) := by
  constructor
  · intro ψ
    funext x
    have h : transport l.symm r.symm (update l r θ ψ) x = onSite θ ψ x := by
      funext j
      fin_cases j <;> simp [update, transport]
    simp only [undo, h, onSite, Matrix.mulVec_mulVec, (coin_two_sided (θ x)).1, Matrix.one_mulVec]
  · intro ψ
    have h (x : X) : onSite θ (undo l r θ ψ) x = transport l.symm r.symm ψ x := by
      simp only [onSite, undo, Matrix.mulVec_mulVec, (coin_two_sided (θ x)).2, Matrix.one_mulVec]
    funext x j
    fin_cases j <;> simp [update, transport, h]

/-- The parameter sequence need not be constant in space or time. -/
theorem ntimes_probability {X : Type*} [Fintype X] (l r : X ≃ X)
    (θ : ℕ → X → ℝ) (ψ : State X) (n : ℕ) :
    probability (Nat.rec ψ (fun j v => update l r (θ j) v) n) = probability ψ := by
  induction n with
  | zero => rfl
  | succ n ih => exact (probability_update l r (θ n) _).trans ih

/-- Only locality, not unitarity, implies this one-step support bound on ℤ. -/
theorem locality_on_integers (θ : ℤ → ℝ) (ψ : State ℤ) (x : ℤ)
    (hl : ψ (x-1) = 0) (hr : ψ (x+1) = 0) :
    update (fun z => z-1) (fun z => z+1) θ ψ x = 0 := by
  funext j
  fin_cases j <;> simp [update, transport, onSite, hl, hr, Matrix.mulVec_zero]

end ReferenceQuantumWalk
