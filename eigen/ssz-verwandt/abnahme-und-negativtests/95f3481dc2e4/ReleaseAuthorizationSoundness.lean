import AxiomPolicySoundness
import SourceArtifactBinding
import ScientificVerdictSeparation
namespace Audit
open Lean
structure Inputs where
  verdict : Verdict
  deps : List Name
  build : Bool
  refLock : Lock
  actualLock : Lock
  required : List Nat
  received : Nat → Option Bool
  author : Bool
def checks (i : Inputs) := !i.required.isEmpty && i.required.all fun n => i.received n == some true
def authorize (i : Inputs) := i.author && replay i.verdict && decide (i.verdict.theoremState = .proved) && policy i.build i.deps && bound i.refLock i.actualLock && checks i
theorem release_implies_binding {i : Inputs} (h : authorize i = true) : i.refLock = i.actualLock := bound_same (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
theorem empty_never_passes (i : Inputs) (h : i.required = []) : authorize i = false := by simp [authorize, checks, h]
theorem missing_blocks (i : Inputs) {n : Nat} (hn : n ∈ i.required) (hm : i.received n = none) : authorize i = false := by
  cases v : authorize i with
  | false => rfl
  | true => have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).2).2; have h' := List.all_eq_true.mp h n hn; simp [hm] at h'
end Audit
