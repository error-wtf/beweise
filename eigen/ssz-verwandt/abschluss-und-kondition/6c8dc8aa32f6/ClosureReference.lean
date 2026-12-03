import Lean
namespace Ref
-- list indices are gate identifiers; each row carries decoded local validity + dependencies.
abbrev Row := Bool × List Nat
def steps (rs : List Row) : Nat → List Nat
 | 0 => []
 | n+1 => let prev := steps rs n; (List.range rs.length).filter fun i =>
     let row := rs[i]!; row.1 && row.2.all (fun j => prev.contains j)
def blocked (rs : List Row) : List Nat := (List.range rs.length).filter fun i => !(steps rs rs.length).contains i
def pass (rs : List Row) := !rs.isEmpty && (blocked rs).isEmpty
theorem empty_blocks : pass [] = false := rfl
theorem self_cycle_blocks : blocked [(true,[0])] = [0] := by decide
theorem missing_blocks : blocked [(true,[1]),(true,[2])] = [0,1] := by decide
-- Any admitted gate has a finite tree of genuine local receipts and admitted dependencies.
inductive Genuine (rs : List Row) : Nat → Prop where
 | gate {i : Nat} (hi : i < rs.length) (hgood : rs[i]!.1 = true)
     (deps : ∀ j ∈ rs[i]!.2, Genuine rs j) : Genuine rs i
theorem step_sound (rs : List Row) (n i : Nat) (h : i ∈ steps rs n) : Genuine rs i := by
  induction n generalizing i with
  | zero => simp [steps] at h
  | succ n ih =>
    simp only [steps,List.mem_filter,List.mem_range,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at h
    exact .gate h.1 h.2.1 (fun j hj => ih j (h.2.2 j hj))
end Ref
#print axioms Ref.step_sound
