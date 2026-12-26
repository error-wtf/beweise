import GraphLiftPrimitive
import QuadraticPrimeChannels

/-!
# CheckB2 — Audit check of all 30 public Revision 11 (B2) theorems, all GreenV11.B2 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b2 -DwarningAsError=true docs/rh-green-v11-b2/CheckB2.lean > docs/rh-green-v11-b2/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.B2` constant (including private/auxiliary constants
and definitions) and emits forbidden-dependency checks against `GreenV5..V10`, `RH`, `New`,
and `RiemannHypothesis`.
-/

-- GraphLiftPrimitive (21 public theorems)
#check GreenV11.B2.GraphLift.graphBlock_apply_pair
#print axioms GreenV11.B2.GraphLift.graphBlock_apply_pair
#check GreenV11.B2.GraphLift.graphBlock_injective
#print axioms GreenV11.B2.GraphLift.graphBlock_injective
#check GreenV11.B2.GraphLift.gramMat_graphBlock
#print axioms GreenV11.B2.GraphLift.gramMat_graphBlock
#check GreenV11.B2.GraphLift.volumeZ_graphBlock
#print axioms GreenV11.B2.GraphLift.volumeZ_graphBlock
#check GreenV11.B2.GraphLift.volumeZ_graphBlock_pos
#print axioms GreenV11.B2.GraphLift.volumeZ_graphBlock_pos
#check GreenV11.B2.GraphLift.gramMat_graphChain
#print axioms GreenV11.B2.GraphLift.gramMat_graphChain
#check GreenV11.B2.GraphLift.graphChain_injective
#print axioms GreenV11.B2.GraphLift.graphChain_injective
#check GreenV11.B2.GraphLift.volumeZ_graphChain
#print axioms GreenV11.B2.GraphLift.volumeZ_graphChain
#check GreenV11.B2.GraphLift.leftInvBlock_mul_primBlock
#print axioms GreenV11.B2.GraphLift.leftInvBlock_mul_primBlock
#check GreenV11.B2.GraphLift.graphBlock_eq_inv_smul_primBlock
#print axioms GreenV11.B2.GraphLift.graphBlock_eq_inv_smul_primBlock
#check GreenV11.B2.GraphLift.chainB_pos
#print axioms GreenV11.B2.GraphLift.chainB_pos
#check GreenV11.B2.GraphLift.chainN_pos
#print axioms GreenV11.B2.GraphLift.chainN_pos
#check GreenV11.B2.GraphLift.leftInvChain_mul_primChain
#print axioms GreenV11.B2.GraphLift.leftInvChain_mul_primChain
#check GreenV11.B2.GraphLift.graphChain_eq_inv_B_smul_prim
#print axioms GreenV11.B2.GraphLift.graphChain_eq_inv_B_smul_prim
#check GreenV11.B2.GraphLift.volumeZ_graphChain_prim
#print axioms GreenV11.B2.GraphLift.volumeZ_graphChain_prim
#check GreenV11.B2.GraphLift.isPIntegral_graphChain_mul_iff
#print axioms GreenV11.B2.GraphLift.isPIntegral_graphChain_mul_iff
#check GreenV11.B2.GraphLift.min_index_cost_ge
#print axioms GreenV11.B2.GraphLift.min_index_cost_ge
#check GreenV11.B2.GraphLift.min_index_cost_achieved
#print axioms GreenV11.B2.GraphLift.min_index_cost_achieved
#check GreenV11.B2.GraphLift.local_volume_balance_eq
#print axioms GreenV11.B2.GraphLift.local_volume_balance_eq
#check GreenV11.B2.GraphLift.global_volume_balance_eq
#print axioms GreenV11.B2.GraphLift.global_volume_balance_eq
#check GreenV11.B2.GraphLift.global_volume_balance_nonneg
#print axioms GreenV11.B2.GraphLift.global_volume_balance_nonneg

-- QuadraticPrimeChannels (9 public theorems)
#check GreenV11.B2.QuadraticChannels.mod_four_eq_three_of_mod_18480
#print axioms GreenV11.B2.QuadraticChannels.mod_four_eq_three_of_mod_18480
#check GreenV11.B2.QuadraticChannels.legendreSym_neg_d_eq
#print axioms GreenV11.B2.QuadraticChannels.legendreSym_neg_d_eq
#check GreenV11.B2.QuadraticChannels.inert_not_dvd_quad_norm
#print axioms GreenV11.B2.QuadraticChannels.inert_not_dvd_quad_norm
#check GreenV11.B2.QuadraticChannels.inert_padicValRat_chainN_eq_zero
#print axioms GreenV11.B2.QuadraticChannels.inert_padicValRat_chainN_eq_zero
#check GreenV11.B2.QuadraticChannels.inert_local_balance_eq_const
#print axioms GreenV11.B2.QuadraticChannels.inert_local_balance_eq_const
#check GreenV11.B2.QuadraticChannels.split_exists_pow_dvd_norm
#print axioms GreenV11.B2.QuadraticChannels.split_exists_pow_dvd_norm
#check GreenV11.B2.QuadraticChannels.split_finset_simultaneous_pow_dvd
#print axioms GreenV11.B2.QuadraticChannels.split_finset_simultaneous_pow_dvd
#check GreenV11.B2.QuadraticChannels.producer_weight_inert
#print axioms GreenV11.B2.QuadraticChannels.producer_weight_inert
#check GreenV11.B2.QuadraticChannels.producer_weight_split
#print axioms GreenV11.B2.QuadraticChannels.producer_weight_split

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
    if n.components.contains `GreenV11 && n.components.contains `B2 then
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
  logInfo m!"ALL_GREEN11_B2_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
