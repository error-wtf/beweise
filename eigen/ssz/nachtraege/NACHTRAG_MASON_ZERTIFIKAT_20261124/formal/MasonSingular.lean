module

public import E067MasonAlgebra
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

@[expose] public section

namespace MasonSingular

open E067MasonAlgebra

noncomputable section

def block (b v w : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![2*b, v; v, 2*w]

theorem block_det (b v w : ℝ) : (block b v w).det = delta b v w := by
  rw [block, Matrix.det_fin_two_of, delta]
  ring

theorem unique_solution (b v w r₁ r₂ : ℝ) (h : delta b v w ≠ 0) :
    ∃! x : ℝ × ℝ, equations b v w r₁ r₂ x.1 x.2 := by
  refine ⟨⟨_, _⟩, (direct_solve_iff b v w r₁ r₂ _ _ h).2 ⟨rfl, rfl⟩, ?_⟩
  intro x hx
  obtain ⟨h₁, h₂⟩ := (direct_solve_iff b v w r₁ r₂ x.1 x.2 h).1 hx
  exact Prod.ext h₁ h₂

/-- Left pivot: compatibility plus an explicit affine line, with x₂ free.
    Setting the right hand side to zero gives the whole kernel. -/
theorem singular_pivot_left (b v w r₁ r₂ x₁ x₂ : ℝ) (hb : b ≠ 0)
    (h : delta b v w = 0) : equations b v w r₁ r₂ x₁ x₂ ↔
    2 * b * r₂ = v * r₁ ∧ x₁ = (r₁ - v * x₂) / (2 * b) := by
  have hn : 2 * b ≠ 0 := mul_ne_zero (by norm_num) hb
  have hd : 4 * b * w - v ^ 2 = 0 := h
  unfold equations
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨?_, (eq_div_iff hn).2 ?_⟩
    · linear_combination v * h₁ - (2 * b) * h₂ + x₂ * hd
    · linear_combination h₁
  · rintro ⟨hc, hx⟩
    have h₁ : 2 * b * x₁ + v * x₂ = r₁ := by
      linear_combination (eq_div_iff hn).1 hx
    refine ⟨h₁, mul_left_cancel₀ hn ?_⟩
    linear_combination v * h₁ + x₂ * hd - hc

private theorem offDiag_eq_zero (v w : ℝ) (h : delta 0 v w = 0) : v = 0 := by
  apply sq_eq_zero_iff.mp
  unfold delta at h
  linarith

theorem singular_pivot_right (v w r₁ r₂ x₁ x₂ : ℝ) (hw : w ≠ 0)
    (h : delta 0 v w = 0) : equations 0 v w r₁ r₂ x₁ x₂ ↔
    r₁ = 0 ∧ x₂ = r₂ / (2*w) := by
  rw [offDiag_eq_zero v w h]
  simp only [equations, mul_zero, zero_mul, zero_add]
  rw [eq_div_iff (mul_ne_zero (by norm_num) hw), mul_comm x₂,
    show ((0 : ℝ) = r₁) ↔ r₁ = 0 from eq_comm]

theorem singular_zero_iff (r₁ r₂ x₁ x₂ : ℝ) : equations 0 0 0 r₁ r₂ x₁ x₂ ↔
    r₁ = 0 ∧ r₂ = 0 := by simp [equations, eq_comm]

theorem rank_zero_block : (block 0 0 0).rank = 0 := by
  have hz : block 0 0 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [block]
  rw [hz, Matrix.rank_zero]

private theorem rank_lower_of_entry (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2)
    (h : A i j ≠ 0) : 1 ≤ A.rank := by
  have hm : (A.submatrix (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)).det ≠ 0 := by
    rw [Matrix.det_fin_one]
    exact h
  have hr := Matrix.rank_submatrix_le A (fun _ : Fin 1 => i) (fun _ : Fin 1 => j)
  rw [Matrix.rank_of_det_ne_zero hm, Fintype.card_fin] at hr
  exact hr

private theorem rank_outer_le (U : Matrix (Fin 2) (Fin 1) ℝ)
    (V : Matrix (Fin 1) (Fin 2) ℝ) : (U * V).rank ≤ 1 :=
  (Matrix.rank_mul_le_left U V).trans U.rank_le_width

theorem rank_one_singular (b v w : ℝ) (h : delta b v w = 0)
    (hnz : b ≠ 0 ∨ w ≠ 0) : (block b v w).rank = 1 := by
  by_cases hb : b = 0
  · subst b
    have hw := hnz.resolve_left (not_not_intro rfl)
    have hv := offDiag_eq_zero v w h
    subst v
    have hfac : block 0 0 w = (!![0; 2*w] : Matrix (Fin 2) (Fin 1) ℝ) *
        (!![0, 1] : Matrix (Fin 1) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [block, Matrix.mul_apply]
    refine le_antisymm (hfac ▸ rank_outer_le _ _) (rank_lower_of_entry _ 1 1 ?_)
    change 2*w ≠ 0
    exact mul_ne_zero (by norm_num) hw
  · have h2b : 2*b ≠ 0 := mul_ne_zero (by norm_num) hb
    have h22 : v * (v/(2*b)) = 2*w := by
      rw [← mul_div_assoc, div_eq_iff h2b]
      unfold delta at h
      linear_combination -h
    have hfac : block b v w = (!![2*b; v] : Matrix (Fin 2) (Fin 1) ℝ) *
        (!![1, v/(2*b)] : Matrix (Fin 1) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [block, Matrix.mul_apply, h22, mul_div_cancel₀, h2b]
    refine le_antisymm (hfac ▸ rank_outer_le _ _) (rank_lower_of_entry _ 0 0 ?_)
    exact h2b

/-- Absolute componentwise sensitivity to a residual computed in the original equations. -/
theorem residual_component_bound (b v w r₁ r₂ x₁ x₂ : ℝ) (h : delta b v w ≠ 0)
    (he : equations b v w r₁ r₂ x₁ x₂) :
    |x₁| ≤ (|2*w| * |r₁| + |v| * |r₂|) / |delta b v w| ∧
    |x₂| ≤ (|2*b| * |r₂| + |v| * |r₁|) / |delta b v w| := by
  obtain ⟨hx, hy⟩ := (direct_solve_iff b v w r₁ r₂ x₁ x₂ h).1 he
  constructor
  · rw [hx, abs_div, ← abs_mul, ← abs_mul]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (2*w*r₁) (-(v*r₂))
  · rw [hy, abs_div, ← abs_mul, ← abs_mul]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    simpa only [← sub_eq_add_neg, abs_neg] using abs_add_le (2*b*r₂) (-(v*r₁))

/-- The antisymmetric residual excites the ε-eigenvalue exactly. -/
theorem residual_amplification (ε ρ : ℝ) (h : ε ≠ 0) :
    equations 1 (2-ε) 1 ρ (-ρ) (ρ/ε) (-(ρ/ε)) := by
  unfold equations
  constructor <;> field_simp [h] <;> ring

end
end MasonSingular
