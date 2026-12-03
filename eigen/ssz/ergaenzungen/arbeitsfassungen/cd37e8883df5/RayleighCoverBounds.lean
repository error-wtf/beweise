import ContinuousSpectralCertificate

open ContinuousSpectralCertificate
open scoped InnerProductSpace

/-! Lift certified lower bounds on unit samples to the sphere. No attainment assumption.
`lower` can be supplied by interval evaluation; it is not inferred from sampled floats. -/
namespace RayleighCoverBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem lower_of_cover (A : E →L[ℝ] E) {G : Finset E} {b L h : ℝ}
    (hne : ∃ w : E, ‖w‖ = 1) (hL : 0 ≤ L)
    (hunit : ∀ g ∈ G, ‖g‖ = 1)
    (hcover : ∀ w : E, ‖w‖ = 1 → ∃ g ∈ G, dist w g ≤ h)
    (hLip : ∀ w g : E, ‖w‖ = 1 → ‖g‖ = 1 →
      |⟪w, A w⟫_ℝ - ⟪g, A g⟫_ℝ| ≤ L * dist w g)
    (lower : ∀ g ∈ G, b ≤ ⟪g, A g⟫_ℝ) :
    b - L * h ≤ rayleighMin A := by
  obtain ⟨w, hw⟩ := hne
  refine le_csInf ⟨⟪w, A w⟫_ℝ, Set.mem_image_of_mem _ hw⟩ ?_
  rintro y ⟨v, hv, rfl⟩
  rw [Set.mem_ofPred_eq] at hv
  obtain ⟨g, hg, hd⟩ := hcover v hv
  have ha := (abs_le.mp (hLip v g hv (hunit g hg))).1
  have hb := lower g hg
  have hc := mul_le_mul_of_nonneg_left hd hL
  linarith

#print axioms lower_of_cover

end RayleighCoverBounds
