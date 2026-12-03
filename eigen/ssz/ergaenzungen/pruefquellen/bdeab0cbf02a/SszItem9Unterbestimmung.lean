import Mathverify.SszItem9Unterbestimmung
import Lean

set_option pp.universes true
set_option pp.proofs true
set_option pp.fullNames true
set_option pp.maxSteps 10000000
set_option pp.deepTerms true
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Mathverify.SszItem9Unterbestimmung | throwError "Missing audited module"
  let mut count : Nat := 0
  for (n, ci) in env.constants.toList do
    if env.getModuleIdxFor? n == some idx then
      match ci with
      | .thmInfo _ =>
        let axs ← Lean.collectAxioms n
        let ty ← liftTermElabM (Meta.ppExpr ci.type)
        logInfo m!"AUDIT_THM {n} : {ty}\nAUDIT_AXIOMS {axs}"
        count := count + 1
      | .axiomInfo _ => logInfo m!"AUDIT_DECLARED_AXIOM {n}"
      | _ => pure ()
  logInfo m!"AUDIT_END {count}"
