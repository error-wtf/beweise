import MasonResolvent

/-! Exact response of the original example and two-sided finite resolvent.
The numerical certificate uses the baseline's division-free equation, not a
standalone quotient. The resolvent requires no norm or convergence argument. -/

namespace MasonResolventRefined

open Matrix

/-- The finite sum through degree `N`, including the identity at degree zero. -/
def finiteSum {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (K : Matrix n n R) (N : ℕ) : Matrix n n R :=
  ∑ k ∈ Finset.range (N + 1), K ^ k

/-- Both products are the identity, also over noncommutative coefficient rings. -/
theorem mason_nilpotent_inverse_two_sided {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (K : Matrix n n R) (N : ℕ) (h : K ^ (N + 1) = 0) :
    (1 - K) * finiteSum K N = 1 ∧ finiteSum K N * (1 - K) = 1 := by
  unfold finiteSum
  rw [mul_neg_geom_sum, geom_sum_mul_neg, h, sub_zero]
  exact ⟨rfl, rfl⟩

/-- The formula specifies the unique solution, including for several columns at once. -/
theorem mason_nilpotent_solve_iff {R n m : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (K : Matrix n n R) (N : ℕ) (h : K ^ (N + 1) = 0) (X B : Matrix n m R) :
    (1 - K) * X = B ↔ X = finiteSum K N * B := by
  obtain ⟨hl, hr⟩ := mason_nilpotent_inverse_two_sided K N h
  constructor
  · intro hx
    calc
      X = (finiteSum K N * (1 - K)) * X := by rw [hr, Matrix.one_mul]
      _ = finiteSum K N * B := by rw [Matrix.mul_assoc, hx]
  · intro hx
    rw [hx, ← Matrix.mul_assoc, hl, Matrix.one_mul]

/-- The result does not depend on which admissible truncation index was chosen. -/
theorem mason_nilpotent_sum_independent {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (K : Matrix n n R) (N M : ℕ) (hN : K ^ (N + 1) = 0) (hM : K ^ (M + 1) = 0) :
    finiteSum K N = finiteSum K M := by
  have hi := (mason_nilpotent_solve_iff K N hN (finiteSum K M) 1).mp
    (mason_nilpotent_inverse_two_sided K M hM).1
  simpa only [Matrix.mul_one] using hi.symm

noncomputable section

def sampleMatrix : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![5, -5], ![2, 1]]

def sampleRhs : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![5], ![1]]

/-- Scale the baseline numerator column by its determinant, not by its first entry. -/
def sampleResponse : Matrix (Fin 2) (Fin 1) ℝ :=
  sampleMatrix.det⁻¹ • (Matrix.of ![![10], ![-5]] : Matrix (Fin 2) (Fin 1) ℝ)

theorem sample_det : sampleMatrix.det = 15 := by
  norm_num [sampleMatrix, Matrix.det_fin_two_of]

private theorem sample_response_solves : sampleMatrix * sampleResponse = sampleRhs := by
  have h15 : (15 : ℝ) ≠ 0 := by norm_num
  have hbase : (15 : ℝ) • sampleRhs = sampleMatrix *
      (Matrix.of ![![10], ![-5]] : Matrix (Fin 2) (Fin 1) ℝ) :=
    mason_instance_two_thirds
  rw [sampleResponse, sample_det, Matrix.mul_smul, ← hbase, smul_smul,
    inv_mul_cancel₀ h15, one_smul]

/-- Equivalence with the original two-row system. -/
theorem sample_solution_iff (X : Matrix (Fin 2) (Fin 1) ℝ) :
    sampleMatrix * X = sampleRhs ↔ X = sampleResponse := by
  have hu : IsUnit sampleMatrix.det := by
    rw [sample_det]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  constructor
  · intro h
    have he : sampleMatrix * X = sampleMatrix * sampleResponse := h.trans sample_response_solves.symm
    have hh := congrArg (fun B : Matrix (Fin 2) (Fin 1) ℝ => sampleMatrix⁻¹ * B) he
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul] using hh
  · rintro rfl
    exact sample_response_solves

theorem mason_instance_unique_response : ∃! X : Matrix (Fin 2) (Fin 1) ℝ,
    sampleMatrix * X = sampleRhs :=
  ⟨sampleResponse, sample_response_solves, fun X h => (sample_solution_iff X).mp h⟩

/-- For the solution of the original system, the first entry is exactly `10/15 = 2/3`. -/
theorem mason_instance_two_thirds_exact (X : Matrix (Fin 2) (Fin 1) ℝ)
    (h : sampleMatrix * X = sampleRhs) :
    X 0 0 = (10 : ℝ) / 15 ∧ X 0 0 = 2 / 3 ∧ X 1 0 = -(1 / 3) := by
  rw [(sample_solution_iff X).mp h]
  norm_num [sampleResponse, sample_det, Matrix.smul_apply, smul_eq_mul]

end
end MasonResolventRefined
