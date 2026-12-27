import FinalSynthesis

/-!
# CheckB7 — Audit check of all 16 public Revision 11 (B7) theorems, all GreenV11.B7 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b7 -DwarningAsError=true docs/rh-green-v11-b7/CheckB7.lean > docs/rh-green-v11-b7/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.B7` constant and emits forbidden-dependency checks
against `GreenV5..V10`, `RH`, `New`, and `RiemannHypothesis`.
-/

-- FinalSynthesis (16 public theorems)
#check GreenV11.B7.parameters18480_arith
#print axioms GreenV11.B7.parameters18480_arith
#check GreenV11.B7.mellin_cpow_Ioi_eq
#print axioms GreenV11.B7.mellin_cpow_Ioi_eq
#check GreenV11.B7.mellin_kernel_eq
#print axioms GreenV11.B7.mellin_kernel_eq
#check GreenV11.B7.mellin_tail_eq
#print axioms GreenV11.B7.mellin_tail_eq
#check GreenV11.B7.mellin_tail_sub_pole_entire
#print axioms GreenV11.B7.mellin_tail_sub_pole_entire
#check GreenV11.B7.landau_residue_neg
#print axioms GreenV11.B7.landau_residue_neg
#check GreenV11.B7.exists_factorisation_le
#print axioms GreenV11.B7.exists_factorisation_le
#check GreenV11.B7.exists_factorisation_three_le
#print axioms GreenV11.B7.exists_factorisation_three_le
#check GreenV11.B7.exists_fourier_coeff_ge
#print axioms GreenV11.B7.exists_fourier_coeff_ge
#check GreenV11.B7.test_form_ineq_A
#print axioms GreenV11.B7.test_form_ineq_A
#check GreenV11.B7.rank_one_projection_height_step
#print axioms GreenV11.B7.rank_one_projection_height_step
#check GreenV11.B7.hecke_height_combine_6B0
#print axioms GreenV11.B7.hecke_height_combine_6B0
#check GreenV11.B7.integral_forms_long_cancel
#print axioms GreenV11.B7.integral_forms_long_cancel
#check GreenV11.B7.star_inequality_exact
#print axioms GreenV11.B7.star_inequality_exact
#check GreenV11.B7.star_inequality_conditional_7E
#print axioms GreenV11.B7.star_inequality_conditional_7E
#check GreenV11.B7.star_inequality_7E_counterexample
#print axioms GreenV11.B7.star_inequality_7E_counterexample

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
    if n.components.contains `GreenV11 && n.components.contains `B7 then
      total := total + 1
      let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms n)
      let extra := axs.toList.filter fun a => !allowed.contains a
      if !extra.isEmpty then
        bad := bad + 1
        logError m!"BAD_AXIOM {n} {extra}"
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      let fdeps := deps.filter isForbidden
      if !fdeps.isEmpty then
        depBad := depBad + 1
        logError m!"BAD_DEP {n} {fdeps}"
  logInfo m!"ALL_GREEN11_B7_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
