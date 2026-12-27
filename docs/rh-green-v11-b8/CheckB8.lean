import KatzDivisibilityCore

/-!
# CheckB8 — Audit check of all 15 public Revision 11 (B8) theorems, all GreenV11.B8 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b8 -DwarningAsError=true docs/rh-green-v11-b8/CheckB8.lean > docs/rh-green-v11-b8/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.B8` constant and emits forbidden-dependency checks
against `GreenV5..V10`, `RH`, `New`, and `RiemannHypothesis`.
-/

-- KatzDivisibilityCore (15 public theorems)
#check GreenV11.B8.star_inequality_corrected_div
#print axioms GreenV11.B8.star_inequality_corrected_div
#check GreenV11.B8.charP_valRing_quot_maxIdeal
#print axioms GreenV11.B8.charP_valRing_quot_maxIdeal
#check GreenV11.B8.coeff_pow_p_pow_of_char
#print axioms GreenV11.B8.coeff_pow_p_pow_of_char
#check GreenV11.B8.frob_eq_coeff_pow_eq_one
#print axioms GreenV11.B8.frob_eq_coeff_pow_eq_one
#check GreenV11.B8.frob_param_coeff_norm_eq_one
#print axioms GreenV11.B8.frob_param_coeff_norm_eq_one
#check GreenV11.B8.padicValNat_factorial_prime_pow
#print axioms GreenV11.B8.padicValNat_factorial_prime_pow
#check GreenV11.B8.norm_natCast_eq_rpow_neg_padicValNat
#print axioms GreenV11.B8.norm_natCast_eq_rpow_neg_padicValNat
#check GreenV11.B8.norm_frob_param_jet_eq
#print axioms GreenV11.B8.norm_frob_param_jet_eq
#check GreenV11.B8.maxJetNorm_nonneg
#print axioms GreenV11.B8.maxJetNorm_nonneg
#check GreenV11.B8.maxJetNorm_zero_eq_one
#print axioms GreenV11.B8.maxJetNorm_zero_eq_one
#check GreenV11.B8.exists_maximizer_maxJetNorm
#print axioms GreenV11.B8.exists_maximizer_maxJetNorm
#check GreenV11.B8.norm_jet_le_maxJetNorm
#print axioms GreenV11.B8.norm_jet_le_maxJetNorm
#check GreenV11.B8.maxJetNorm_add_le_mul
#print axioms GreenV11.B8.maxJetNorm_add_le_mul
#check GreenV11.B8.submult_ge_one_of_unif_pos_lb
#print axioms GreenV11.B8.submult_ge_one_of_unif_pos_lb
#check GreenV11.B8.katz_divisibility_limit_core
#print axioms GreenV11.B8.katz_divisibility_limit_core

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
    if n.components.contains `GreenV11 && n.components.contains `B8 then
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
  logInfo m!"ALL_GREEN11_B8_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
