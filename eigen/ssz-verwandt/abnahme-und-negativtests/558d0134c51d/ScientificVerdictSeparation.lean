import ExpectedFailureSemantics
namespace Audit
inductive Claim | proved | refuted | unresolved deriving DecidableEq, BEq, Repr
structure Verdict where
  red : Bool
  observation : Outcome
  theoremState : Claim
  deriving Repr
def replay (v : Verdict) := matchOutcome v.red v.observation
theorem successful_refutation : ∃ v : Verdict, replay v = true ∧ v.theoremState = .refuted := ⟨⟨true,.designatedRed,.refuted⟩,rfl,rfl⟩
end Audit
