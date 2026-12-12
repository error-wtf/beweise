import B01_profil_kollaps

namespace SSZ.M0

open SSZPaper.Analytic

theorem unbounded_gravity_collapse (p : Parameters) : UnboundedGravityCollapseTarget p := by
  apply collapse_target_from_profiles
  intro Q _ ε hε
  obtain ⟨u, hu⟩ := quartic_functional_arbitrarily_small p Q ε hε
  refine ⟨⟨u.val, u.property.1⟩, ?_⟩
  change gravityEnergy p Q u.1.1 u.1.2 < ε
  change gravityEnergy p Q u.1.1 u.1.2 + W4 p u.1.2 < ε at hu
  exact lt_of_le_of_lt (le_add_of_nonneg_right (W4_nonnegative p u.1.2)) hu

#print axioms unbounded_gravity_collapse
end SSZ.M0
