import Lean
namespace Audit
def detects {α : Type} (f mutant : α → Bool) (cases : List α) := cases.any fun x => f x != mutant x
theorem detection_has_witness {α : Type} (f m : α → Bool) (xs : List α) (h : detects f m xs = true) : ∃ x ∈ xs, f x ≠ m x := by simpa [detects] using h
end Audit
