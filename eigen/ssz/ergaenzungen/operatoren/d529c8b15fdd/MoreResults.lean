import Mathlib
namespace PhysicsMethod
-- Fixed unit-vector Rayleigh lower bounds at grid sites; operator-norm control in radius.
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
theorem radial_cover {I G : Set ℝ} (K : ℝ → E →L[ℝ] E) (b L h : ℝ)
    (hL : 0 ≤ L) (cover : ∀ r ∈ I, ∃ s ∈ G, |r-s| ≤ h)
    (lip : ∀ r ∈ I, ∀ s ∈ G, ‖K r - K s‖ ≤ L*|r-s|)
    (samples : ∀ s ∈ G, ∀ v : E, ‖v‖ = 1 → b ≤ ⟪v,K s v⟫_ℝ) :
    ∀ r ∈ I, ∀ v : E, ‖v‖ = 1 → b-L*h ≤ ⟪v,K r v⟫_ℝ := by
  intro r hr v hv
  obtain ⟨s,hs,hd⟩ := cover r hr
  have hvv := real_inner_le_norm v (K s v - K r v)
  have hdiff := (K s - K r).le_opNorm v
  rw [sub_apply, hv, mul_one, norm_sub_rev (K s) (K r)] at hdiff
  rw [inner_sub_right,hv,one_mul] at hvv
  linarith [samples s hs v hv,lip r hr s hs,mul_le_mul_of_nonneg_left hd hL]
-- Square 9-point stencil: normalized second moment and isotropic fourth tensor.
theorem stencil_fourth_selects (cx cy cd c0 : ℝ) (norm : 2*cx+4*cd=2)
 (square : cx=cy) (fourth : 2*cx+4*cd=3*(4*cd)) (mass : c0+2*cx+2*cy+4*cd=0) :
 cd=1/6 ∧ cx=2/3 ∧ cy=2/3 ∧ c0= -10/3 := by constructor <;> [linarith;constructor <;> [linarith;constructor <;> linarith]]
end PhysicsMethod
#print axioms PhysicsMethod.radial_cover
#print axioms PhysicsMethod.stencil_fourth_selects
