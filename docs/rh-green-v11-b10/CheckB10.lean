import QuantitativePrimeTorus

/-!
# CheckB10 — Audit check of all 15 public Revision 11 (B10) theorems, all GreenV11.B10 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b10 -DwarningAsError=true docs/rh-green-v11-b10/CheckB10.lean > docs/rh-green-v11-b10/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.B10` constant and emits forbidden-dependency checks
against `GreenV5..V10`, `RH`, `New`, and `RiemannHypothesis`.
-/

-- QuantitativePrimeTorus (15 public theorems)
#check GreenV11.B10.circleAvg_exp_int
#print axioms GreenV11.B10.circleAvg_exp_int
#check GreenV11.B10.torusAvg_primeChar_orthogonality
#print axioms GreenV11.B10.torusAvg_primeChar_orthogonality
#check GreenV11.B10.exact_quadratic_tensor_energy
#print axioms GreenV11.B10.exact_quadratic_tensor_energy
#check GreenV11.B10.squarefree_indicator_eq_sum
#print axioms GreenV11.B10.squarefree_indicator_eq_sum
#check GreenV11.B10.squarefree_count_error_bound
#print axioms GreenV11.B10.squarefree_count_error_bound
#check GreenV11.B10.directed_vanishing_pow
#print axioms GreenV11.B10.directed_vanishing_pow
#check GreenV11.B10.re_im_sq_split
#print axioms GreenV11.B10.re_im_sq_split
#check GreenV11.B10.higher_moment_eq_sum_conv_sq
#print axioms GreenV11.B10.higher_moment_eq_sum_conv_sq
#check GreenV11.B10.cauchy_schwarz_conv_bound
#print axioms GreenV11.B10.cauchy_schwarz_conv_bound
#check GreenV11.B10.higher_moment_energy_bound
#print axioms GreenV11.B10.higher_moment_energy_bound
#check GreenV11.B10.markov_concentration_exponent
#print axioms GreenV11.B10.markov_concentration_exponent
#check GreenV11.B10.deriv_FX_uniform_bound
#print axioms GreenV11.B10.deriv_FX_uniform_bound
#check GreenV11.B10.counterexample_mu_char_star
#print axioms GreenV11.B10.counterexample_mu_char_star
#check GreenV11.B10.counterexample_W_hat_i_ne_zero
#print axioms GreenV11.B10.counterexample_W_hat_i_ne_zero
#check GreenV11.B10.counterexample_onesided_rotation
#print axioms GreenV11.B10.counterexample_onesided_rotation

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
    if n.components.contains `GreenV11 && n.components.contains `B10 then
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
  logInfo m!"ALL_GREEN11_B10_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
