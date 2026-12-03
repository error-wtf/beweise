import Init

/-! Logical reference rule for a closure node. Inputs are evidence flags,
not statements about the metric, the provenance of a flag, or the Python evaluator. -/
namespace ClosureEvidence

variable {α : Type}

def nodeReady (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) : Bool :=
  summary && !tests.isEmpty && tests.all (fun key => result key == some true) && deps.all prior

theorem ready_iff (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) :
    nodeReady summary tests deps result prior = true ↔
      summary = true ∧ tests ≠ [] ∧ (∀ key ∈ tests, result key = some true) ∧
      (∀ key ∈ deps, prior key = true) := by
  cases tests <;> simp [nodeReady, Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem reject_missing_test (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) {key : α}
    (registered : key ∈ tests) (missing : result key = none) :
    nodeReady summary tests deps result prior = false := by
  cases h : nodeReady summary tests deps result prior with
  | false => rfl
  | true =>
    have proved := ((ready_iff summary tests deps result prior).mp h).2.2.1 key registered
    simp [missing] at proved

theorem reject_failed_dependency (summary : Bool) (tests deps : List α)
    (result : α → Option Bool) (prior : α → Bool) {key : α}
    (required : key ∈ deps) (failed : prior key = false) :
    nodeReady summary tests deps result prior = false := by
  cases h : nodeReady summary tests deps result prior with
  | false => rfl
  | true =>
    have proved := ((ready_iff summary tests deps result prior).mp h).2.2.2 key required
    simp [failed] at proved

example : nodeReady true [0] [1] (fun _ : Nat => some true) (fun _ => true) = true := rfl
example : nodeReady true ([] : List Nat) [] (fun _ => some true) (fun _ => true) = false := rfl

#print axioms ready_iff
#print axioms reject_missing_test
#print axioms reject_failed_dependency

/-- A receipt must name this member, not merely a member. Digest validity and
    provenance of bytes are obligations of the producer, not this lemma. -/
def memberReady (expected : String) (receipt : Option String) (priorReady : Bool) : Bool :=
  decide (receipt = some expected) && priorReady

theorem member_ready_iff (expected : String) (receipt : Option String) (priorReady : Bool) :
    memberReady expected receipt priorReady = true ↔ receipt = some expected ∧ priorReady = true := by
  simp [memberReady, Bool.and_eq_true]

#print axioms member_ready_iff

end ClosureEvidence
