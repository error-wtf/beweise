import DeterministicPrimeSplit
#check GreenV11.B11.primeDilation
#print axioms GreenV11.B11.primeDilation
#check GreenV11.B11.eulerOp
#print axioms GreenV11.B11.eulerOp
#check GreenV11.B11.prime_dilation_comm
#print axioms GreenV11.B11.prime_dilation_comm
#check GreenV11.B11.euler_op_comm
#print axioms GreenV11.B11.euler_op_comm
#check GreenV11.B11.prime_dilation_eigenmode
#print axioms GreenV11.B11.prime_dilation_eigenmode
#check GreenV11.B11.eulerOpProd
#print axioms GreenV11.B11.eulerOpProd
#check GreenV11.B11.euler_op_prod_eigenmode
#print axioms GreenV11.B11.euler_op_prod_eigenmode
#check GreenV11.B11.finite_euler_operator_factorization
#print axioms GreenV11.B11.finite_euler_operator_factorization
#check GreenV11.B11.unique_large_prime_factor
#print axioms GreenV11.B11.unique_large_prime_factor
#check GreenV11.B11.largest_prime_factor_split
#print axioms GreenV11.B11.largest_prime_factor_split
#check GreenV11.B11.smoothSum
#print axioms GreenV11.B11.smoothSum
#check GreenV11.B11.smooth_moebius_prime_jump
#print axioms GreenV11.B11.smooth_moebius_prime_jump
#check GreenV11.B11.smooth_moebius_recursion
#print axioms GreenV11.B11.smooth_moebius_recursion
#check GreenV11.B11.window_log_moment_coeffs
#print axioms GreenV11.B11.window_log_moment_coeffs
#check GreenV11.B11.geom_series_exact_rem
#print axioms GreenV11.B11.geom_series_exact_rem
#check GreenV11.B11.sector_leading_pos_and_dominates
#print axioms GreenV11.B11.sector_leading_pos_and_dominates
#check GreenV11.B11.finite_prefix_mu_char_eq
#print axioms GreenV11.B11.finite_prefix_mu_char_eq
#check GreenV11.B11.finite_prefix_const_ne_zero
#print axioms GreenV11.B11.finite_prefix_const_ne_zero
#check GreenV11.B11.finite_prefix_local_factor_identity
#print axioms GreenV11.B11.finite_prefix_local_factor_identity
#check GreenV11.B11.finite_prefix_geom_summable
#print axioms GreenV11.B11.finite_prefix_geom_summable
#check GreenV11.B11.mertens_to_window_integral_bound
#print axioms GreenV11.B11.mertens_to_window_integral_bound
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
    if n.components.contains `GreenV11 && n.components.contains `B11 then
      total := total + 1
      let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms n)
      let extra := axs.toList.filter fun a => !allowed.contains a
      if !extra.isEmpty then
        bad := bad + 1
        logError m!"BAD_AXIOM {n} {extra}"
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter (fun d => d.components.contains `B11)}"
      let fdeps := deps.filter isForbidden
      if !fdeps.isEmpty then
        depBad := depBad + 1
        logError m!"BAD_DEP {n} {fdeps}"
  logInfo m!"ALL_GREEN11_B11_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
