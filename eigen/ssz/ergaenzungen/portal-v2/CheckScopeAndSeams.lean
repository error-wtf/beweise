import SSZCanonicalRegularity
import ResearchClaimRegistry

open Set
open scoped ContDiff
open SSZCanonicalModel HermiteBridgeExact ResearchClaimRegistry

example : ContDiffOn ℝ 2 xi (Ioi 0) := SSZCanonicalRegularity.canonical_xi_C2

/-- The unscaled right jet printed by the portal is not the normalized jet. -/
theorem missing_width_detected : deriv (value width leftJet rightJet) 1 ≠ rightJet.slope := by
  rw [(endpoint_jets width leftJet rightJet).2]
  norm_num [rightJet, x1, width]

def demoClaim (lk : Lock) (s : Set ℝ) : Claim := ⟨lk, s, fun x => 0 < x⟩

/-- A concrete exterior restriction has a genuine domain inclusion. -/
theorem positive_exterior_restriction : Verified (demoClaim .canonicalP0 (Ioi (11/5))) := by
  apply transport_verified (s := demoClaim .canonicalP0 (Ioi 0))
  · constructor
    · intro x hx
      exact (by norm_num : (0:ℝ) < 11/5).trans (show (11/5:ℝ) < x from hx)
    · exact fun _ _ h => h
  · exact fun _ hx => hx

/-- The reverse transport must be rejected: x=1 is in the interior of the larger scope. -/
theorem exterior_cannot_cover_all_radii :
    ¬ ScopeTransport (demoClaim .canonicalP0 (Ioi (11/5))) (demoClaim .canonicalP0 (Ioi 0)) := by
  intro ht
  have h := ht.subset (show (1:ℝ) ∈ Ioi (0:ℝ) from by norm_num)
  change (11/5:ℝ) < 1 at h
  norm_num at h

/-- A self-edge violates the rank contract even if there is only one claim. -/
theorem nonempty_cycle_cannot_be_registered :
    ¬ ∃ r : Registry Unit, r.direct () () := by
  rintro ⟨r,h⟩
  exact dependency_graph_acyclic r () (Relation.TransGen.single h)

#print axioms missing_width_detected
#print axioms positive_exterior_restriction
#print axioms exterior_cannot_cover_all_radii
#print axioms nonempty_cycle_cannot_be_registered
