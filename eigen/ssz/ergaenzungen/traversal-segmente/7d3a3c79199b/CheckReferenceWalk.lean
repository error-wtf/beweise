import ReferenceQuantumWalk

open ReferenceQuantumWalk
open scoped Matrix

example (θ : ℝ) : (coin θ)ᴴ * coin θ = 1 ∧ coin θ * (coin θ)ᴴ = 1 :=
  coin_two_sided θ

example {X : Type} [Fintype X] (left right : X ≃ X) (θ : X → ℝ) (ψ : State X) :
    probability (update left right θ ψ) = probability ψ :=
  probability_update left right θ ψ

#print axioms coin_two_sided
#print axioms probability_update
#print axioms update_reversible
#print axioms ntimes_probability
#print axioms locality_on_integers
