import FrobPackingSmallPrime
import ThetaFiveCopyCarry

/-!
# CheckB6 — Audit check of all 38 public Revision 11 (B6) theorems, all GreenV11.B6 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b6 -DwarningAsError=true docs/rh-green-v11-b6/CheckB6.lean > docs/rh-green-v11-b6/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.B6` constant (including auxiliary constants
and definitions) and emits forbidden-dependency checks against `GreenV5..V10`, `RH`, `New`,
and `RiemannHypothesis`.
-/

-- FrobPackingSmallPrime (22 public theorems)
#check GreenV11.B6.SmallPrime.odd_pow_eq_one_imp_eq_one
#print axioms GreenV11.B6.SmallPrime.odd_pow_eq_one_imp_eq_one
#check GreenV11.B6.SmallPrime.neg_nat_ne_one_zmod_two_pow
#print axioms GreenV11.B6.SmallPrime.neg_nat_ne_one_zmod_two_pow
#check GreenV11.B6.SmallPrime.phi_pow_odd_ne_one
#print axioms GreenV11.B6.SmallPrime.phi_pow_odd_ne_one
#check GreenV11.B6.SmallPrime.frobEdge_no_odd_self_loop
#print axioms GreenV11.B6.SmallPrime.frobEdge_no_odd_self_loop
#check GreenV11.B6.SmallPrime.frobEdge_no_two_out
#print axioms GreenV11.B6.SmallPrime.frobEdge_no_two_out
#check GreenV11.B6.SmallPrime.frobEdge_no_two_in
#print axioms GreenV11.B6.SmallPrime.frobEdge_no_two_in
#check GreenV11.B6.SmallPrime.frobEdge_no_consecutive
#print axioms GreenV11.B6.SmallPrime.frobEdge_no_consecutive
#check GreenV11.B6.SmallPrime.smallPrimeI_spec
#print axioms GreenV11.B6.SmallPrime.smallPrimeI_spec
#check GreenV11.B6.SmallPrime.smallPrimeY_ne_zero_imp_edge
#print axioms GreenV11.B6.SmallPrime.smallPrimeY_ne_zero_imp_edge
#check GreenV11.B6.SmallPrime.smallPrime_isFrobPacking
#print axioms GreenV11.B6.SmallPrime.smallPrime_isFrobPacking
#check GreenV11.B6.SmallPrime.sub_posPart_eq_min
#print axioms GreenV11.B6.SmallPrime.sub_posPart_eq_min
#check GreenV11.B6.SmallPrime.inert_alpha_eq_tsum
#print axioms GreenV11.B6.SmallPrime.inert_alpha_eq_tsum
#check GreenV11.B6.SmallPrime.ramified_alpha_eq_tsum
#print axioms GreenV11.B6.SmallPrime.ramified_alpha_eq_tsum
#check GreenV11.B6.SmallPrime.tail_geom_le
#print axioms GreenV11.B6.SmallPrime.tail_geom_le
#check GreenV11.B6.SmallPrime.ramified_neg_pow_ne_one_mod
#print axioms GreenV11.B6.SmallPrime.ramified_neg_pow_ne_one_mod
#check GreenV11.B6.SmallPrime.overlap_decomp_eq
#print axioms GreenV11.B6.SmallPrime.overlap_decomp_eq
#check GreenV11.B6.SmallPrime.smallPrime_place_bound
#print axioms GreenV11.B6.SmallPrime.smallPrime_place_bound
#check GreenV11.B6.SmallPrime.div_le_padicValNat_ascFactorial
#print axioms GreenV11.B6.SmallPrime.div_le_padicValNat_ascFactorial
#check GreenV11.B6.SmallPrime.error_le_padicValNat_depthLossInt
#print axioms GreenV11.B6.SmallPrime.error_le_padicValNat_depthLossInt
#check GreenV11.B6.SmallPrime.smallPrime_sum_le_budget
#print axioms GreenV11.B6.SmallPrime.smallPrime_sum_le_budget
#check GreenV11.B6.SmallPrime.smallPrime_budget_of_scales
#print axioms GreenV11.B6.SmallPrime.smallPrime_budget_of_scales
#check GreenV11.B6.SmallPrime.largePrime_conditions_of_scales
#print axioms GreenV11.B6.SmallPrime.largePrime_conditions_of_scales

-- ThetaFiveCopyCarry (16 public theorems)
#check GreenV11.B6.Carry.exists_four_squares_eq_neg_two_padicInt
#print axioms GreenV11.B6.Carry.exists_four_squares_eq_neg_two_padicInt
#check GreenV11.B6.Carry.mv_inv_eq_of_mul_eq_one
#print axioms GreenV11.B6.Carry.mv_inv_eq_of_mul_eq_one
#check GreenV11.B6.Carry.inv_integral_of_const_eq_one_mv
#print axioms GreenV11.B6.Carry.inv_integral_of_const_eq_one_mv
#check GreenV11.B6.Carry.isIntegralSeries_prod
#print axioms GreenV11.B6.Carry.isIntegralSeries_prod
#check GreenV11.B6.Carry.five_copy_theta_inversion
#print axioms GreenV11.B6.Carry.five_copy_theta_inversion
#check GreenV11.B6.Carry.five_copy_theta_product_inversion
#print axioms GreenV11.B6.Carry.five_copy_theta_product_inversion
#check GreenV11.B6.Carry.HasLargeSplit.mono
#print axioms GreenV11.B6.Carry.HasLargeSplit.mono
#check GreenV11.B6.Carry.HasLargeSplit.mul
#print axioms GreenV11.B6.Carry.HasLargeSplit.mul
#check GreenV11.B6.Carry.IsCarriedBy.mul
#print axioms GreenV11.B6.Carry.IsCarriedBy.mul
#check GreenV11.B6.Carry.five_copy_isCarriedBy
#print axioms GreenV11.B6.Carry.five_copy_isCarriedBy
#check GreenV11.B6.Carry.six_plus_six_split
#print axioms GreenV11.B6.Carry.six_plus_six_split
#check GreenV11.B6.Carry.shiftEnergy_eq_norm_sq
#print axioms GreenV11.B6.Carry.shiftEnergy_eq_norm_sq
#check GreenV11.B6.Carry.transitionCount_eq_half_energy
#print axioms GreenV11.B6.Carry.transitionCount_eq_half_energy
#check GreenV11.B6.Carry.addChar_norm_eq_one
#print axioms GreenV11.B6.Carry.addChar_norm_eq_one
#check GreenV11.B6.Carry.arithmeticEnergy_spectral_diag
#print axioms GreenV11.B6.Carry.arithmeticEnergy_spectral_diag
#check GreenV11.B6.Carry.sieve_integral_eq_sum
#print axioms GreenV11.B6.Carry.sieve_integral_eq_sum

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
    if n.components.contains `GreenV11 && n.components.contains `B6 then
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
  logInfo m!"ALL_GREEN11_B6_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
