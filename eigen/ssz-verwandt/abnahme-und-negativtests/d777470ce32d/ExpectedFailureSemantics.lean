import Lean
namespace Audit
inductive Outcome | green | designatedRed | otherFailure | missing deriving BEq, DecidableEq, Repr
def matchOutcome (red : Bool) (actual : Outcome) := if red then actual == .designatedRed else actual == .green
theorem unexpected_green_rejected : matchOutcome true .green = false := rfl
theorem unrelated_failure_rejected : matchOutcome true .otherFailure = false := rfl
theorem expected_failure_accepted : matchOutcome true .designatedRed = true := rfl
end Audit
