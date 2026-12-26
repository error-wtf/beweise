import FrobeniusNormalForm
import LocalAskTorusFourier

/-!
# CheckB3 — Audit check of all 26 public Revision 11 (B3) theorems, all GreenV11.B3 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b3 -DwarningAsError=true docs/rh-green-v11-b3/CheckB3.lean > docs/rh-green-v11-b3/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.B3` constant (including private/auxiliary constants
and definitions) and emits forbidden-dependency checks against `GreenV5..V10`, `RH`, `New`,
and `RiemannHypothesis`.
-/

-- FrobeniusNormalForm (16 public theorems)
#check GreenV11.B3.Frobenius.coeff_pow_p_of_char
#print axioms GreenV11.B3.Frobenius.coeff_pow_p_of_char
#check GreenV11.B3.Frobenius.coeff_pow_p_sq_of_char
#print axioms GreenV11.B3.Frobenius.coeff_pow_p_sq_of_char
#check GreenV11.B3.Frobenius.coeff_frobSeries
#print axioms GreenV11.B3.Frobenius.coeff_frobSeries
#check GreenV11.B3.Frobenius.constantCoeff_frobSeries
#print axioms GreenV11.B3.Frobenius.constantCoeff_frobSeries
#check GreenV11.B3.Frobenius.frobSeries_pow_p_coeff
#print axioms GreenV11.B3.Frobenius.frobSeries_pow_p_coeff
#check GreenV11.B3.Frobenius.frobSeries_pow_p_sq_coeff
#print axioms GreenV11.B3.Frobenius.frobSeries_pow_p_sq_coeff
#check GreenV11.B3.Frobenius.frobSeries_sub_pow_eq_X
#print axioms GreenV11.B3.Frobenius.frobSeries_sub_pow_eq_X
#check GreenV11.B3.Frobenius.frobSeries_eq_unique
#print axioms GreenV11.B3.Frobenius.frobSeries_eq_unique
#check GreenV11.B3.Frobenius.frobSeries_coupling_ratio
#print axioms GreenV11.B3.Frobenius.frobSeries_coupling_ratio
#check GreenV11.B3.Frobenius.odd_even_pow_sum_inj
#print axioms GreenV11.B3.Frobenius.odd_even_pow_sum_inj
#check GreenV11.B3.Frobenius.frobSeries_pow_p_mul_coeff
#print axioms GreenV11.B3.Frobenius.frobSeries_pow_p_mul_coeff
#check GreenV11.B3.Frobenius.legendre_factorial_eq
#print axioms GreenV11.B3.Frobenius.legendre_factorial_eq
#check GreenV11.B3.Frobenius.exp_kappa_pi_val_eq
#print axioms GreenV11.B3.Frobenius.exp_kappa_pi_val_eq
#check GreenV11.B3.Frobenius.exp_kappa_pi_val_nonneg
#print axioms GreenV11.B3.Frobenius.exp_kappa_pi_val_nonneg
#check GreenV11.B3.Frobenius.padicValNat_factorial_p_add_one
#print axioms GreenV11.B3.Frobenius.padicValNat_factorial_p_add_one
#check GreenV11.B3.Frobenius.exp_normal_form_deg_p_add_one_val
#print axioms GreenV11.B3.Frobenius.exp_normal_form_deg_p_add_one_val

-- LocalAskTorusFourier (10 public theorems)
#check GreenV11.B3.TorusAsk.localAsk_split_eq_zero
#print axioms GreenV11.B3.TorusAsk.localAsk_split_eq_zero
#check GreenV11.B3.TorusAsk.localAsk_inert_eq
#print axioms GreenV11.B3.TorusAsk.localAsk_inert_eq
#check GreenV11.B3.TorusAsk.localAsk_ramified_eq
#print axioms GreenV11.B3.TorusAsk.localAsk_ramified_eq
#check GreenV11.B3.TorusAsk.finite_support_max_div
#print axioms GreenV11.B3.TorusAsk.finite_support_max_div
#check GreenV11.B3.TorusAsk.two_mul_sum_forcedPart_eq_vonMangoldt
#print axioms GreenV11.B3.TorusAsk.two_mul_sum_forcedPart_eq_vonMangoldt
#check GreenV11.B3.TorusAsk.two_mul_sum_forcedPart_legendreSym
#print axioms GreenV11.B3.TorusAsk.two_mul_sum_forcedPart_legendreSym
#check GreenV11.B3.TorusAsk.forcedPart_twoLevel_eq
#print axioms GreenV11.B3.TorusAsk.forcedPart_twoLevel_eq
#check GreenV11.B3.TorusAsk.CT_fourier_term_nonneg
#print axioms GreenV11.B3.TorusAsk.CT_fourier_term_nonneg
#check GreenV11.B3.TorusAsk.CT_eq_fourier
#print axioms GreenV11.B3.TorusAsk.CT_eq_fourier
#check GreenV11.B3.TorusAsk.CT_eq_fourier_sin_sq
#print axioms GreenV11.B3.TorusAsk.CT_eq_fourier_sin_sq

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
    if n.components.contains `GreenV11 && n.components.contains `B3 then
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
  logInfo m!"ALL_GREEN11_B3_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
