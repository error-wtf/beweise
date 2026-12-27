import FrobPackingLargePrime
import FrobDiffOperator

/-!
# CheckB5 — Audit check of all 37 public Revision 11 (B5) theorems, all GreenV11.B5 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b5 -DwarningAsError=true docs/rh-green-v11-b5/CheckB5.lean > docs/rh-green-v11-b5/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.B5` constant (including auxiliary constants
and definitions) and emits forbidden-dependency checks against `GreenV5..V10`, `RH`, `New`,
and `RiemannHypothesis`.
-/

-- FrobPackingLargePrime (9 public theorems)
#check GreenV11.B5.Packing.depthLossRoot_eq_prod
#print axioms GreenV11.B5.Packing.depthLossRoot_eq_prod
#check GreenV11.B5.Packing.depthLossRoot_pos
#print axioms GreenV11.B5.Packing.depthLossRoot_pos
#check GreenV11.B5.Packing.factorial_dvd_depthLossRoot
#print axioms GreenV11.B5.Packing.factorial_dvd_depthLossRoot
#check GreenV11.B5.Packing.factorial_dvd_mul_depthLossRoot
#print axioms GreenV11.B5.Packing.factorial_dvd_mul_depthLossRoot
#check GreenV11.B5.Packing.padicValNat_factorial_eq_div_add
#print axioms GreenV11.B5.Packing.padicValNat_factorial_eq_div_add
#check GreenV11.B5.Packing.padicValNat_factorial_le_div_add_depthLoss
#print axioms GreenV11.B5.Packing.padicValNat_factorial_le_div_add_depthLoss
#check GreenV11.B5.Packing.largePrime_isFrobPacking
#print axioms GreenV11.B5.Packing.largePrime_isFrobPacking
#check GreenV11.B5.Packing.largePrime_val_sub_y_le
#print axioms GreenV11.B5.Packing.largePrime_val_sub_y_le
#check GreenV11.B5.Packing.largePrime_sum_le_inertBudget
#print axioms GreenV11.B5.Packing.largePrime_sum_le_inertBudget

-- FrobDiffOperator (28 public theorems)
#check GreenV11.B5.DiffOp.val_natCast_nonneg
#print axioms GreenV11.B5.DiffOp.val_natCast_nonneg
#check GreenV11.B5.DiffOp.mv_inv_eq_of_mul_eq_one
#print axioms GreenV11.B5.DiffOp.mv_inv_eq_of_mul_eq_one
#check GreenV11.B5.DiffOp.val_sum_ge_of_forall_ge
#print axioms GreenV11.B5.DiffOp.val_sum_ge_of_forall_ge
#check GreenV11.B5.DiffOp.val_natCast_eq_padicValNat
#print axioms GreenV11.B5.DiffOp.val_natCast_eq_padicValNat
#check GreenV11.B5.DiffOp.isIntegralMV_one
#print axioms GreenV11.B5.DiffOp.isIntegralMV_one
#check GreenV11.B5.DiffOp.isIntegralMV_add
#print axioms GreenV11.B5.DiffOp.isIntegralMV_add
#check GreenV11.B5.DiffOp.isIntegralMV_mul
#print axioms GreenV11.B5.DiffOp.isIntegralMV_mul
#check GreenV11.B5.DiffOp.isIntegralMV_smul
#print axioms GreenV11.B5.DiffOp.isIntegralMV_smul
#check GreenV11.B5.DiffOp.isIntegralMV_pderiv
#print axioms GreenV11.B5.DiffOp.isIntegralMV_pderiv
#check GreenV11.B5.DiffOp.map_subtype_liftToValRing
#print axioms GreenV11.B5.DiffOp.map_subtype_liftToValRing
#check GreenV11.B5.DiffOp.inv_integral_of_const_eq_one
#print axioms GreenV11.B5.DiffOp.inv_integral_of_const_eq_one
#check GreenV11.B5.DiffOp.pderiv_mul_eq_kappa_smul
#print axioms GreenV11.B5.DiffOp.pderiv_mul_eq_kappa_smul
#check GreenV11.B5.DiffOp.logDerivOp_integral
#print axioms GreenV11.B5.DiffOp.logDerivOp_integral
#check GreenV11.B5.DiffOp.redMV_logDerivOp
#print axioms GreenV11.B5.DiffOp.redMV_logDerivOp
#check GreenV11.B5.DiffOp.pderiv_comm_mv
#print axioms GreenV11.B5.DiffOp.pderiv_comm_mv
#check GreenV11.B5.DiffOp.coeff_foldr_pderiv
#print axioms GreenV11.B5.DiffOp.coeff_foldr_pderiv
#check GreenV11.B5.DiffOp.coeff_iterDeriv
#print axioms GreenV11.B5.DiffOp.coeff_iterDeriv
#check GreenV11.B5.DiffOp.exists_integral_Q_iterDeriv
#print axioms GreenV11.B5.DiffOp.exists_integral_Q_iterDeriv
#check GreenV11.B5.DiffOp.weightOf_add
#print axioms GreenV11.B5.DiffOp.weightOf_add
#check GreenV11.B5.DiffOp.weightOf_single
#print axioms GreenV11.B5.DiffOp.weightOf_single
#check GreenV11.B5.DiffOp.IsLowestTerm.one
#print axioms GreenV11.B5.DiffOp.IsLowestTerm.one
#check GreenV11.B5.DiffOp.IsLowestTerm.mul
#print axioms GreenV11.B5.DiffOp.IsLowestTerm.mul
#check GreenV11.B5.DiffOp.IsLowestTerm.pow
#print axioms GreenV11.B5.DiffOp.IsLowestTerm.pow
#check GreenV11.B5.DiffOp.IsLowestTerm.prod
#print axioms GreenV11.B5.DiffOp.IsLowestTerm.prod
#check GreenV11.B5.DiffOp.isLowestTerm_pderiv_of_packing
#print axioms GreenV11.B5.DiffOp.isLowestTerm_pderiv_of_packing
#check GreenV11.B5.DiffOp.val_coeff_Q_eq_zero_of_packing
#print axioms GreenV11.B5.DiffOp.val_coeff_Q_eq_zero_of_packing
#check GreenV11.B5.DiffOp.exists_coeff_split_F
#print axioms GreenV11.B5.DiffOp.exists_coeff_split_F
#check GreenV11.B5.DiffOp.exists_coeff_split_unscaled
#print axioms GreenV11.B5.DiffOp.exists_coeff_split_unscaled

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
    if n.components.contains `GreenV11 && n.components.contains `B5 then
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
  logInfo m!"ALL_GREEN11_B5_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
