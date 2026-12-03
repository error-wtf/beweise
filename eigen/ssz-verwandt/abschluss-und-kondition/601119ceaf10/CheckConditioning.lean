import ConstraintConditioning

open ConstraintConditioning

example {R : Type*} [NormedRing R] [CompleteSpace R] (u : Rˣ) (e : R)
    (h : ‖(↑u⁻¹ : R) * e‖ < 1) :
    ∃ v : Rˣ, (↑v : R) = ↑u + e ∧
      ‖(↑v⁻¹ : R) - (↑u⁻¹ : R)‖ ≤ ‖(↑u⁻¹ : R) * e‖ * ‖(↑u⁻¹ : R)‖ / (1 - ‖(↑u⁻¹ : R) * e‖) :=
  inverse_perturbation u e h

#print axioms inverse_perturbation
#print axioms inverse_perturbation_product
