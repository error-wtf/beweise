import Lean
namespace Audit
open Lean
def allowed (n : Name) := [``propext, ``Classical.choice, ``Quot.sound].contains n
def policy (build : Bool) (deps : List Name) := build && deps.all allowed
theorem forbidden_blocks {x : Name} {ds : List Name} (hx : x ∈ ds) (h : allowed x = false) (b : Bool) : policy b ds = false := by
  cases v : policy b ds with
  | false => rfl
  | true => have ha := (Bool.and_eq_true_iff.mp v).2; have hh := List.all_eq_true.mp ha x hx; simp [h] at hh
open Elab Command in
elab "#audit_decl " n:ident : command => do
  let target ← resolveGlobalConstNoOverload n
  let some (.thmInfo _) := (← getEnv).find? target | throwError "expected theorem"
  let axs ← Lean.collectAxioms target
  unless policy true axs.toList do throwError "disallowed dependencies of {target}: {axs}"
  logInfo m!"ACCEPT {target}: {axs}"
end Audit
