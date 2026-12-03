import Mathlib

/-!
# Mason's formula, finite systems: the kernel theorems

Mason's gain formula for a finite signal-flow graph computes
`C/R = Σ P_k Δ_k / Δ` where `Δ = det(1 - K)` is the loop-gain
determinant.  For finite systems this is exactly adjugate/Cramer
theory; the path/loop enumeration is a combinatorial reading of the
Leibniz expansion.  Kernel-proved here (division-free form
`Δ · C-column = M · adj-column`, which IS Mason's `Δ·C = Σ P·Δ_k`):

1. `mason_geom_sum`: telescope `(1 - K) * Σ_{k<N+1} K^k = 1 - K^{N+1}`
   (Neumann series truncated — Mason's repeated-feedback sum).
2. `mason_nilpotent_inverse`: if `K^(N+1) = 0` the truncated series IS
   the resolvent (finite Volterra case).
3. `mason_two_kernel`: `Δ·f-column = M·adj-column` for a 2×2 system.
4. `ssz_block_kernel`: a TOY 2×2 instance in the SHAPE of the SSZ
   constraint-map block, M = [[2b, v],[v, 2w]], Δ = 4bw − v² — pure
   algebra, no SSZ-specific content.
5. `mason_instance_two_thirds`: the picture's numbers, Δ = 15,
   numerator 10, C/Δ = 2/3.
-/

open Matrix

/-- Telescope: `(1 - K) · Σ_{k<N+1} K^k = 1 - K^{N+1}` in any matrix ring. -/
theorem mason_geom_sum {n : Type} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (N : ℕ) :
    ((1 : Matrix n n ℝ) - K) * (∑ k ∈ Finset.range (N + 1), K ^ k) = 1 - K ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : ((1 : Matrix n n ℝ) - K) * K ^ (N + 1) = K ^ (N + 1) - K ^ (N + 2) := by
      rw [Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, h2]
    abel

/-- Nilpotent case: the truncated Neumann series IS the resolvent. -/
theorem mason_nilpotent_inverse {n : Type} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (N : ℕ) (h : K ^ (N + 1) = 0) :
    ((1 : Matrix n n ℝ) - K) * (∑ k ∈ Finset.range (N + 1), K ^ k) = 1 := by
  rw [mason_geom_sum, h, sub_zero]

/-- Mason kernel for a 2×2 system: `Δ · f-column = M · adj-column`,
`Δ = a·d − b·c` (Cramer without division; this IS Mason's `Δ·C = Σ P·Δ_k`). -/
theorem mason_two_kernel (a b c d f₁ f₂ : ℝ) :
    (a * d - b * c) •
        (Matrix.of ![![f₁], ![f₂]] : Matrix (Fin 2) (Fin 1) ℝ)
      = (Matrix.of ![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.of ![![d * f₁ - b * f₂], ![a * f₂ - c * f₁]] : Matrix (Fin 2) (Fin 1) ℝ) := by
  ext i
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The SSZ constraint-reduction block: `Δ = 4·b·w − v²` with
`Δ·(R₁, R₂)ᵀ = M·(adj-column)` — exactly the constraint-map block. -/
theorem ssz_block_kernel (b v w R₁ R₂ : ℝ) :
    (4 * b * w - v * v) •
        (Matrix.of ![![R₁], ![R₂]] : Matrix (Fin 2) (Fin 1) ℝ)
      = (Matrix.of ![![2 * b, v], ![v, 2 * w]] : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.of ![![2 * w * R₁ - v * R₂], ![2 * b * R₂ - v * R₁]] : Matrix (Fin 2) (Fin 1) ℝ) := by
  ext i
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The picture's numbers as a Mason instance: Δ = 15, numerator 10,
C = 10, C/Δ = 2/3. -/
theorem mason_instance_two_thirds :
    (15 : ℝ) •
        (Matrix.of ![![5], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)
      = (Matrix.of ![![5, -5], ![2, 1]] : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.of ![![10], ![-5]] : Matrix (Fin 2) (Fin 1) ℝ) := by
  norm_num [Matrix.mul_apply, Fin.sum_univ_two]

#print axioms mason_geom_sum
#print axioms mason_nilpotent_inverse
#print axioms mason_two_kernel
#print axioms ssz_block_kernel
#print axioms mason_instance_two_thirds
