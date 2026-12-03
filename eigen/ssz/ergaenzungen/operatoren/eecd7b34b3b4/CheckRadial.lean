import E067B2A3Radial

open E067B2A3Radial

example {f h p φ : ℝ → ℝ} {r df dh dp dφ : ℝ}
    (hf : HasDerivAt f df r) (hh : HasDerivAt h dh r)
    (hp : HasDerivAt p dp r) (hφ : HasDerivAt φ dφ r) (hfh : 0 < f r * h r) :
    HasDerivAt (a3 f h p φ)
      (((df * h r + f r * dh) / (2 * Real.sqrt (f r * h r))) *
        (p r * r ^ 2 / 4 - r * (2 - φ r) / 2) +
      Real.sqrt (f r * h r) * (dp * r ^ 2 / 4 + p r * r / 2 - (2 - φ r) / 2 + r * dφ / 2)) r :=
  hasDerivAt_a3_expanded hf hh hp hφ hfh

-- Evaluation at 1 is not injective on derivative data.
example : (fun x : ℝ => x) 1 = (fun _ : ℝ => (1 : ℝ)) 1 ∧
    deriv (fun x : ℝ => x) 1 ≠ deriv (fun _ : ℝ => (1 : ℝ)) 1 := by
  refine ⟨rfl, ?_⟩
  rw [(hasDerivAt_id' (1 : ℝ)).deriv, (hasDerivAt_const (1 : ℝ) (1 : ℝ)).deriv]
  norm_num

-- f and h smooth, product ≥ 0: without a strict guard q need not be differentiable.
example : ¬ DifferentiableAt ℝ (q (fun x => x ^ 2) (fun _ => 1)) 0 := by
  have heq : q (fun x => x ^ 2) (fun _ => 1) = (abs : ℝ → ℝ) := by
    funext x
    simp only [q, mul_one, Real.sqrt_sq_eq_abs]
  rw [heq]
  exact not_differentiableAt_abs_zero

#print axioms a3_eq_closed
#print axioms hasDerivAt_F
#print axioms hasDerivAt_q
#print axioms hasDerivAt_a3_expanded
#print axioms hasDerivAt_a3_profile
