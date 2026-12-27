import PTATGMain
#check GreenV11.B12.gamma_majorant
#print axioms GreenV11.B12.gamma_majorant
#check GreenV11.B12.factorial_ratio
#print axioms GreenV11.B12.factorial_ratio
#check GreenV11.B12.split
#print axioms GreenV11.B12.split
#check GreenV11.B12.cofactor_small
#print axioms GreenV11.B12.cofactor_small
#check GreenV11.B12.telescope
#print axioms GreenV11.B12.telescope
#check GreenV11.B12.term
#print axioms GreenV11.B12.term
#check GreenV11.B12.expansion
#print axioms GreenV11.B12.expansion
#check GreenV11.B12.sector_budget
#print axioms GreenV11.B12.sector_budget
#check GreenV11.B12.coupled_lower
#print axioms GreenV11.B12.coupled_lower
#check GreenV11.B12.coupled
#print axioms GreenV11.B12.coupled
#check GreenV11.B12.signed_block
#print axioms GreenV11.B12.signed_block
#check GreenV11.B12.deficit
#print axioms GreenV11.B12.deficit
#check GreenV11.B12.shell
#print axioms GreenV11.B12.shell
#check GreenV11.B12.step
#print axioms GreenV11.B12.step
#check GreenV11.B12.jump
#print axioms GreenV11.B12.jump
#check GreenV11.B12.commute
#print axioms GreenV11.B12.commute
#check GreenV11.B12.eigen
#print axioms GreenV11.B12.eigen
#check GreenV11.B12.poly
#print axioms GreenV11.B12.poly
#check GreenV11.B12.exact_remainder
#print axioms GreenV11.B12.exact_remainder
#check GreenV11.B12.inside
#print axioms GreenV11.B12.inside
#check GreenV11.B12.outside
#print axioms GreenV11.B12.outside
#check GreenV11.B12.moment
#print axioms GreenV11.B12.moment
#check GreenV11.B12.jet
#print axioms GreenV11.B12.jet
#check GreenV11.B12.leading
#print axioms GreenV11.B12.leading
#check GreenV11.B12.cauchy
#print axioms GreenV11.B12.cauchy
#check GreenV11.B12.disk_margin
#print axioms GreenV11.B12.disk_margin
open Lean in
run_cmd do
  let e ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let isForbidden (n : Name) : Bool :=
    match n.components with
    | `GreenV10 :: _ => true
    | `GreenV9 :: _ => true
    | `GreenV8 :: _ => true
    | `GreenV7 :: _ => true
    | `GreenV6 :: _ => true
    | `GreenV5 :: _ => true
    | `RH :: _ => true
    | `New :: _ => true
    | `RiemannHypothesis :: _ => true
    | _ => false
  let mut total : Nat := 0
  let mut bad : Nat := 0
  let mut depBad : Nat := 0
  for (n, ci) in e.constants.toList do
    if n.components.contains `GreenV11 && n.components.contains `B12 then
      total := total + 1
      let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms n)
      let extra := axs.toList.filter fun a => !allowed.contains a
      if !extra.isEmpty then
        bad := bad + 1
        logError m!"BAD_AXIOM {n} {extra}"
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter (fun d => d.components.contains `B12)}"
      let fdeps := deps.filter isForbidden
      if !fdeps.isEmpty then
        depBad := depBad + 1
        logError m!"BAD_DEP {n} {fdeps}"
  logInfo m!"ALL_GREEN11_B12_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
