import ThetaJetCoefficients

/-!
# CheckB4 — Audit check of all 20 public Revision 11 (B4) theorems, all GreenV11.B4 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b4 -DwarningAsError=true docs/rh-green-v11-b4/CheckB4.lean > docs/rh-green-v11-b4/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.B4` constant (including private/auxiliary constants
and definitions) and emits forbidden-dependency checks against `GreenV5..V10`, `RH`, `New`,
and `RiemannHypothesis`.
-/

-- ThetaJetCoefficients (20 public theorems)
#check GreenV11.B4.ThetaJets.val_natCast_eq_padicValNat
#print axioms GreenV11.B4.ThetaJets.val_natCast_eq_padicValNat
#check GreenV11.B4.ThetaJets.val_sum_ge_of_forall_ge
#print axioms GreenV11.B4.ThetaJets.val_sum_ge_of_forall_ge
#check GreenV11.B4.ThetaJets.val_sum_eq_of_unique_min
#print axioms GreenV11.B4.ThetaJets.val_sum_eq_of_unique_min
#check GreenV11.B4.ThetaJets.val_kappa_pow_div_factorial
#print axioms GreenV11.B4.ThetaJets.val_kappa_pow_div_factorial
#check GreenV11.B4.ThetaJets.expCoeffVal_step
#print axioms GreenV11.B4.ThetaJets.expCoeffVal_step
#check GreenV11.B4.ThetaJets.expCoeffVal_strictAnti
#print axioms GreenV11.B4.ThetaJets.expCoeffVal_strictAnti
#check GreenV11.B4.ThetaJets.not_strictAnti_expCoeffVal_two
#print axioms GreenV11.B4.ThetaJets.not_strictAnti_expCoeffVal_two
#check GreenV11.B4.ThetaJets.coeff_expSeries
#print axioms GreenV11.B4.ThetaJets.coeff_expSeries
#check GreenV11.B4.ThetaJets.constantCoeff_expSeries
#print axioms GreenV11.B4.ThetaJets.constantCoeff_expSeries
#check GreenV11.B4.ThetaJets.coeff_expSeries_eq_sum_of_ge
#print axioms GreenV11.B4.ThetaJets.coeff_expSeries_eq_sum_of_ge
#check GreenV11.B4.ThetaJets.expSeries_add
#print axioms GreenV11.B4.ThetaJets.expSeries_add
#check GreenV11.B4.ThetaJets.isIntegralPS_mul
#print axioms GreenV11.B4.ThetaJets.isIntegralPS_mul
#check GreenV11.B4.ThetaJets.isIntegralPS_pow
#print axioms GreenV11.B4.ThetaJets.isIntegralPS_pow
#check GreenV11.B4.ThetaJets.expSeries_integral_of_kappa_pi
#print axioms GreenV11.B4.ThetaJets.expSeries_integral_of_kappa_pi
#check GreenV11.B4.ThetaJets.order_unit_mul_one_const
#print axioms GreenV11.B4.ThetaJets.order_unit_mul_one_const
#check GreenV11.B4.ThetaJets.theta_coeff_val_eq
#print axioms GreenV11.B4.ThetaJets.theta_coeff_val_eq
#check GreenV11.B4.ThetaJets.theta_full_factor_coeff_val_eq
#print axioms GreenV11.B4.ThetaJets.theta_full_factor_coeff_val_eq
#check GreenV11.B4.ThetaJets.theta_jet_val_eq
#print axioms GreenV11.B4.ThetaJets.theta_jet_val_eq
#check GreenV11.B4.ThetaJets.theta_jet_val_eq_zero
#print axioms GreenV11.B4.ThetaJets.theta_jet_val_eq_zero
#check GreenV11.B4.ThetaJets.theta_unscaled_jet_val_eq
#print axioms GreenV11.B4.ThetaJets.theta_unscaled_jet_val_eq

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
    if n.components.contains `GreenV11 && n.components.contains `B4 then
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
  logInfo m!"ALL_GREEN11_B4_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
