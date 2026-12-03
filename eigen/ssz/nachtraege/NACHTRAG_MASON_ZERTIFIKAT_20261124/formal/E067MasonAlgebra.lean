module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic

/-! Algebraic control only: none of these definitions specifies a physical P5 block. -/

@[expose] public section

namespace E067MasonAlgebra

noncomputable section

def delta (b v w : ℝ) : ℝ := 4 * b * w - v ^ 2

def equations (b v w r₁ r₂ x₁ x₂ : ℝ) : Prop :=
  2 * b * x₁ + v * x₂ = r₁ ∧ v * x₁ + 2 * w * x₂ = r₂

def loopGain (b v w : ℝ) : ℝ := v ^ 2 / (4 * b * w)

def mason₁ (b v w r₁ r₂ : ℝ) : ℝ :=
  (r₁ / (2 * b) - v / (2 * b) * (r₂ / (2 * w))) / (1 - loopGain b v w)

def mason₂ (b v w r₁ r₂ : ℝ) : ℝ :=
  (r₂ / (2 * w) - v / (2 * w) * (r₁ / (2 * b))) / (1 - loopGain b v w)

theorem direct_solve_iff (b v w r₁ r₂ x₁ x₂ : ℝ) (hΔ : delta b v w ≠ 0) :
    equations b v w r₁ r₂ x₁ x₂ ↔
    x₁ = (2 * w * r₁ - v * r₂) / delta b v w ∧
    x₂ = (2 * b * r₂ - v * r₁) / delta b v w := by
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(eq_div_iff hΔ).2 ?_, (eq_div_iff hΔ).2 ?_⟩ <;> unfold delta
    · linear_combination (2 * w) * h₁ - v * h₂
    · linear_combination (2 * b) * h₂ - v * h₁
  · rintro ⟨rfl, rfl⟩
    unfold equations
    constructor
    · field_simp [hΔ]
      unfold delta
      ring
    · field_simp [hΔ]
      unfold delta
      ring

theorem feedback_solve_iff (b v w r₁ r₂ x₁ x₂ : ℝ)
    (hb : b ≠ 0) (hw : w ≠ 0) (hΔ : delta b v w ≠ 0) :
    equations b v w r₁ r₂ x₁ x₂ ↔ x₁ = mason₁ b v w r₁ r₂ ∧ x₂ = mason₂ b v w r₁ r₂ := by
  have hd : 1 - loopGain b v w = delta b v w / (4 * b * w) := by
    unfold loopGain delta
    field_simp [hb, hw]
  have e₁ : mason₁ b v w r₁ r₂ = (2 * w * r₁ - v * r₂) / delta b v w := by
    unfold mason₁
    rw [hd]
    field_simp [hΔ, hb, hw]
    ring
  have e₂ : mason₂ b v w r₁ r₂ = (2 * b * r₂ - v * r₁) / delta b v w := by
    unfold mason₂
    rw [hd]
    field_simp [hΔ, hb, hw]
    ring
  rw [e₁, e₂, direct_solve_iff b v w r₁ r₂ x₁ x₂ hΔ]

/-- Local quadratic model, not the P5 action. -/
def quadratic (b v w r₁ r₂ x₁ x₂ : ℝ) : ℝ :=
  b * x₁ ^ 2 + v * x₁ * x₂ + w * x₂ ^ 2 - r₁ * x₁ - r₂ * x₂

/-- Vary one coordinate at a time. Stationarity is zero linear coefficient in
    the exact quadratic increments, with no discretization. -/
theorem action_stationarity_iff (b v w r₁ r₂ x₁ x₂ : ℝ) :
    ((∀ t, quadratic b v w r₁ r₂ (x₁ + t) x₂ - quadratic b v w r₁ r₂ x₁ x₂ = b * t ^ 2) ∧
     (∀ t, quadratic b v w r₁ r₂ x₁ (x₂ + t) - quadratic b v w r₁ r₂ x₁ x₂ = w * t ^ 2)) ↔
    equations b v w r₁ r₂ x₁ x₂ := by
  unfold quadratic equations
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨by linear_combination h₁ 1, by linear_combination h₂ 1⟩
  · rintro ⟨h₁, h₂⟩
    constructor
    · intro t; linear_combination t * h₁
    · intro t; linear_combination t * h₂

/-- Pointwise, on an invertible constraint branch. The principal-symbol
    identification on the right is an input, not a consequence of elimination. -/
theorem characteristic_transfer
    (D : Matrix (Fin 2) (Fin 2) ℝ) [Invertible D]
    (B : Matrix (Fin 2) (Fin 3) ℝ) (C : Matrix (Fin 3) (Fin 2) ℝ)
    (A K : Matrix (Fin 3) (Fin 3) ℝ) (ν fh : ℝ)
    (hD : D.det ≠ 0) (hK : K.det ≠ 0)
    (hs : A - C * ⅟D * B = ν ^ 2 • K - fh • K) :
    (Matrix.fromBlocks D B C A).det = 0 ↔ ν ^ 2 = fh := by
  rw [Matrix.det_fromBlocks₁₁, hs, ← sub_smul, Matrix.det_smul, Fintype.card_fin]
  simp [hD, hK, sub_eq_zero]

end
end E067MasonAlgebra
