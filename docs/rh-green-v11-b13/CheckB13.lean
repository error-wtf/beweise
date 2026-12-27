import VaughanLocalization
#check GreenV11.B13.entry
#print axioms GreenV11.B13.entry
#check GreenV11.B13.box
#print axioms GreenV11.B13.box
#check GreenV11.B13.box_card
#print axioms GreenV11.B13.box_card
#check GreenV11.B13.mu_bound
#print axioms GreenV11.B13.mu_bound
#check GreenV11.B13.reduction
#print axioms GreenV11.B13.reduction
#check GreenV11.B13.entry_bound
#print axioms GreenV11.B13.entry_bound
#check GreenV11.B13.sparse_bound
#print axioms GreenV11.B13.sparse_bound
#check GreenV11.B13.rectangle_bound
#print axioms GreenV11.B13.rectangle_bound
#check GreenV11.B13.box_mono
#print axioms GreenV11.B13.box_mono
#check GreenV11.B13.core
#print axioms GreenV11.B13.core
#check GreenV11.B13.discard
#print axioms GreenV11.B13.discard
#check GreenV11.B13.localization
#print axioms GreenV11.B13.localization
#check GreenV11.B13.bern
#print axioms GreenV11.B13.bern
#check GreenV11.B13.bern_bound
#print axioms GreenV11.B13.bern_bound
#check GreenV11.B13.variation_budget
#print axioms GreenV11.B13.variation_budget
#check GreenV11.B13.quadrature_budget
#print axioms GreenV11.B13.quadrature_budget
#check GreenV11.B13.scale_budget
#print axioms GreenV11.B13.scale_budget
#check GreenV11.B13.localized_bound
#print axioms GreenV11.B13.localized_bound
#check GreenV11.B13.one_sided
#print axioms GreenV11.B13.one_sided
#check GreenV11.B13.rays
#print axioms GreenV11.B13.rays
#check GreenV11.B13.rays_card
#print axioms GreenV11.B13.rays_card
#check GreenV11.B13.bothRays
#print axioms GreenV11.B13.bothRays
#check GreenV11.B13.both_card
#print axioms GreenV11.B13.both_card
#check GreenV11.B13.ray_mem
#print axioms GreenV11.B13.ray_mem
#check GreenV11.B13.slope_localization
#print axioms GreenV11.B13.slope_localization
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
    | `RH :: `ProducerReduction :: _ => false
    | `RH :: _ => true
    | `New :: _ => true
    | `RiemannHypothesis :: _ => true
    | _ => false
  let mut total : Nat := 0
  let mut bad : Nat := 0
  let mut depBad : Nat := 0
  for (n, ci) in e.constants.toList do
    if n.components.contains `GreenV11 && n.components.contains `B13 then
      total := total + 1
      let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms n)
      let extra := axs.toList.filter fun a => !allowed.contains a
      if !extra.isEmpty then
        bad := bad + 1
        logError m!"BAD_AXIOM {n} {extra}"
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter (fun d => d.components.contains `B13)}"
      let fdeps := deps.filter isForbidden
      if !fdeps.isEmpty then
        depBad := depBad + 1
        logError m!"BAD_DEP {n} {fdeps}"
  logInfo m!"ALL_GREEN11_B13_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
