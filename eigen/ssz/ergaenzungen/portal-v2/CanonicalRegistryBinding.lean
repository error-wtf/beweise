import SSZCanonicalRegularity
import ResearchClaimRegistry

open Set
open scoped ContDiff
open SSZCanonicalModel ResearchClaimRegistry

namespace CanonicalRegistryBinding

/-- The reserve model is the rational function globally, but its positivity
    is transported to the canonical lock on a restricted exterior only. -/
noncomputable def rationalPositive : Claim := ⟨.rationalGlobal, Ioi 0, fun x => 0 < rationalGlobal x⟩
noncomputable def canonicalExteriorPositive : Claim := ⟨.canonicalP0, Ioi x1, fun x => 0 < xi x⟩

theorem canonical_exterior_eq_rational {x : ℝ} (hx : x1 < x) : xi x = rationalGlobal x := by
  have hh : ¬ x < x0 := by unfold x0 x1 at *; linarith
  simp [xi, rationalGlobal, hh, hx]

theorem explicit_exterior_transport : ScopeTransport rationalPositive canonicalExteriorPositive := by
  constructor
  · intro x hx
    have hh : 0 < x1 := by norm_num [x1]
    exact hh.trans (show x1 < x from hx)
  · intro x hx hv
    change 0 < xi x
    rw [canonical_exterior_eq_rational (show x1 < x from hx)]
    exact hv

theorem canonical_exterior_positive : Verified canonicalExteriorPositive := by
  apply transport_verified explicit_exterior_transport
  intro x hx
  exact one_div_pos.mpr (mul_pos (by norm_num) (show 0 < x from hx))

end CanonicalRegistryBinding
#print axioms CanonicalRegistryBinding.canonical_exterior_eq_rational
#print axioms CanonicalRegistryBinding.explicit_exterior_transport
#print axioms CanonicalRegistryBinding.canonical_exterior_positive
