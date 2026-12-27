import LubinTateFrobenius
import PTATGWindowLandau

/-!
# CheckB9 — Audit check of all 17 public Revision 11 (B9) theorems, all GreenV11.B9 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b9 -DwarningAsError=true docs/rh-green-v11-b9/CheckB9.lean > docs/rh-green-v11-b9/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.B9` constant and emits forbidden-dependency checks
against `GreenV5..V10`, `RH`, `New`, and `RiemannHypothesis`.
-/

-- LubinTateFrobenius (7 public theorems)
#check GreenV11.B9.LubinTate.lubinTate_B_integral_and_red
#print axioms GreenV11.B9.LubinTate.lubinTate_B_integral_and_red
#check GreenV11.B9.LubinTate.rescaled_log_integral_and_red
#print axioms GreenV11.B9.LubinTate.rescaled_log_integral_and_red
#check GreenV11.B9.LubinTate.frob_inv_coeff_eq
#print axioms GreenV11.B9.LubinTate.frob_inv_coeff_eq
#check GreenV11.B9.LubinTate.frob_inv_coeff_isUnit
#print axioms GreenV11.B9.LubinTate.frob_inv_coeff_isUnit
#check GreenV11.B9.LubinTate.frob_inv_rescale_normalize_unit
#print axioms GreenV11.B9.LubinTate.frob_inv_rescale_normalize_unit
#check GreenV11.B9.LubinTate.lubinTate_frob_norm_eq_one
#print axioms GreenV11.B9.LubinTate.lubinTate_frob_norm_eq_one
#check GreenV11.B9.LubinTate.lubinTate_three_scales
#print axioms GreenV11.B9.LubinTate.lubinTate_three_scales

-- PTATGWindowLandau (10 public theorems)
#check GreenV11.B9.PTATG.directed_vs_undirected_counterexample
#print axioms GreenV11.B9.PTATG.directed_vs_undirected_counterexample
#check GreenV11.B9.PTATG.ptatg_box_integral_eq
#print axioms GreenV11.B9.PTATG.ptatg_box_integral_eq
#check GreenV11.B9.PTATG.ptatg_W_hat_ne_zero
#print axioms GreenV11.B9.PTATG.ptatg_W_hat_ne_zero
#check GreenV11.B9.PTATG.ptatg_k_hat_zero_limit
#print axioms GreenV11.B9.PTATG.ptatg_k_hat_zero_limit
#check GreenV11.B9.PTATG.ptatg_mellin_sub_eq
#print axioms GreenV11.B9.PTATG.ptatg_mellin_sub_eq
#check GreenV11.B9.PTATG.ptatg_tail_sub_pole_entire
#print axioms GreenV11.B9.PTATG.ptatg_tail_sub_pole_entire
#check GreenV11.B9.PTATG.dirichlet_eta_term_pos
#print axioms GreenV11.B9.PTATG.dirichlet_eta_term_pos
#check GreenV11.B9.PTATG.one_sub_two_rpow_neg
#print axioms GreenV11.B9.PTATG.one_sub_two_rpow_neg
#check GreenV11.B9.PTATG.zeta_neg_of_eta_pos
#print axioms GreenV11.B9.PTATG.zeta_neg_of_eta_pos
#check GreenV11.B9.PTATG.window_two_scale_algebra
#print axioms GreenV11.B9.PTATG.window_two_scale_algebra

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
    if n.components.contains `GreenV11 && n.components.contains `B9 then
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
  logInfo m!"ALL_GREEN11_B9_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
