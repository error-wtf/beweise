import Mathlib

noncomputable section
namespace SSZ.D044
open Real

/-- S. 10 and 12 with the same positive reference time and segment counts. -/
theorem common_clock {A B T : ℝ} (ha : 0 < A) (hb : 0 < B) (ht : 0 < T) :
    (B/T) / (A/T) = A/B ↔ A = B := by
  constructor
  · intro h
    field_simp at h
    nlinarith
  · rintro rfl
    simp [ha.ne', ht.ne']

/-- S. 23 and 24. Units refer to the reference time in the printed formula. -/
theorem emission {A B c : ℝ} (ha : 0 < A) (hab : A < B) (hc : 0 < c) :
    c / (4*c/A) = A/4 ∧ 4*c/B < 4*c/A ∧ c/(4*c/A) < c/(4*c/B) := by
  have hb := ha.trans hab
  have h := div_lt_div_of_pos_left (show 0 < 4*c by positivity) ha hab
  exact ⟨by field_simp, h, div_lt_div_of_pos_left hc (by positivity) h⟩

/-- S. 25. One summand, with the printed second angle coordinate. -/
def mode (L p θ x y : ℝ) :=
  |sin (2*π/L * (x*cos θ + y*sin θ) + p)| ^ 2

theorem finite_bounds (n : ℕ) (L p θ : Fin n → ℝ) (x y : ℝ) :
    0 ≤ ∑ i, mode (L i) (p i) (θ i) x y ∧
    ∑ i, mode (L i) (p i) (θ i) x y ≤ n := by
  constructor
  · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · calc
      _ ≤ ∑ _i : Fin n, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        unfold mode
        rw [sq_abs]
        exact sin_sq_le_one _
      _ = _ := by simp

theorem degenerate (L p x : ℝ) : ¬ Function.Injective (mode L p 0 x) := by
  intro h
  have := h (a₁ := 0) (a₂ := 1) (by simp [mode])
  norm_num at this

theorem aliasing {L : ℝ} (h : 0 < L) (p x y : ℝ) :
    y < y + L/2 ∧ mode L p (π/2) x (y + L/2) = mode L p (π/2) x y := by
  refine ⟨by linarith, ?_⟩
  simp only [mode, cos_pi_div_two, sin_pi_div_two, mul_zero, zero_add, mul_one]
  rw [show 2*π/L*(y+L/2)+p = (2*π/L*y+p)+π by field_simp; ring,
    sin_add_pi, abs_neg]

/-- S. 28–30. Total mass computed from the sum of both contributions. -/
theorem total_energy {c : ℝ} (hc : 0 < c) (E₀ Eext : ℝ) :
    let m := (E₀ + Eext) / c^2
    E₀ + Eext = m*c^2 ∧ (Eext = m*c^2 ↔ E₀ = 0) ∧ (E₀ = m*c^2 ↔ Eext = 0) := by
  dsimp
  rw [div_mul_cancel₀ _ (by positivity)]
  simp

end SSZ.D044
#print axioms SSZ.D044.common_clock
#print axioms SSZ.D044.emission
#print axioms SSZ.D044.finite_bounds
#print axioms SSZ.D044.degenerate
#print axioms SSZ.D044.aliasing
#print axioms SSZ.D044.total_energy
