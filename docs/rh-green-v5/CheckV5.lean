import GreenOrientationNoGo
import DoubleExponentialCountermodel
import CountermodelSchurPositivity
import GaussianCoshCountermodel
import FourierPerturbationStability
import ArithmeticThetaSeparation

/-!
# Revision 5 Axiom, Type, and Dependency Audit

Verifies that every public theorem in the six Revision 5 modules elaborates
cleanly, depends only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and emits its direct intra-project dependency graph (`DEPS`).
-/

-- 1. GreenOrientationNoGo
#check GreenV5.Orientation.reflected_hasDerivAt
#print axioms GreenV5.Orientation.reflected_hasDerivAt
#check GreenV5.Orientation.flux_integral_left
#print axioms GreenV5.Orientation.flux_integral_left
#check GreenV5.Orientation.flux_integral_right
#print axioms GreenV5.Orientation.flux_integral_right
#check GreenV5.Orientation.flux_limit_balance
#print axioms GreenV5.Orientation.flux_limit_balance
#check GreenV5.Orientation.boundary_flux_tendsto_zero
#print axioms GreenV5.Orientation.boundary_flux_tendsto_zero
#check GreenV5.Orientation.boundary_flux_majorized
#print axioms GreenV5.Orientation.boundary_flux_majorized
#check GreenV5.Orientation.hermForm_posDef_iff_schur
#print axioms GreenV5.Orientation.hermForm_posDef_iff_schur
#check GreenV5.Orientation.right_matrix_posDef
#print axioms GreenV5.Orientation.right_matrix_posDef
#check GreenV5.Orientation.left_matrix_posDef
#print axioms GreenV5.Orientation.left_matrix_posDef

-- 2. DoubleExponentialCountermodel
#check GreenV5.DoubleExp.cParam_pos
#print axioms GreenV5.DoubleExp.cParam_pos
#check GreenV5.DoubleExp.cParam_lt_one
#print axioms GreenV5.DoubleExp.cParam_lt_one
#check GreenV5.DoubleExp.profile_even
#print axioms GreenV5.DoubleExp.profile_even
#check GreenV5.DoubleExp.profile_pos
#print axioms GreenV5.DoubleExp.profile_pos
#check GreenV5.DoubleExp.profile_smooth
#print axioms GreenV5.DoubleExp.profile_smooth
#check GreenV5.DoubleExp.double_exp_upper
#print axioms GreenV5.DoubleExp.double_exp_upper
#check GreenV5.DoubleExp.double_exp_lower
#print axioms GreenV5.DoubleExp.double_exp_lower
#check GreenV5.DoubleExp.log_profile_double_exp_asymp
#print axioms GreenV5.DoubleExp.log_profile_double_exp_asymp
#check GreenV5.DoubleExp.logTerm2_bounds
#print axioms GreenV5.DoubleExp.logTerm2_bounds
#check GreenV5.DoubleExp.logTerm4_abs_le_four
#print axioms GreenV5.DoubleExp.logTerm4_abs_le_four
#check GreenV5.DoubleExp.logTerm3_abs_le_four_mul
#print axioms GreenV5.DoubleExp.logTerm3_abs_le_four_mul
#check GreenV5.DoubleExp.logTerm1_bounds
#print axioms GreenV5.DoubleExp.logTerm1_bounds
#check GreenV5.DoubleExp.Phi_deriv_ge
#print axioms GreenV5.DoubleExp.Phi_deriv_ge
#check GreenV5.DoubleExp.P_fn_ge_19
#print axioms GreenV5.DoubleExp.P_fn_ge_19
#check GreenV5.DoubleExp.Phi_strictConvexOn
#print axioms GreenV5.DoubleExp.Phi_strictConvexOn
#check GreenV5.DoubleExp.P_fn_lt_22
#print axioms GreenV5.DoubleExp.P_fn_lt_22
#check GreenV5.DoubleExp.T_fn_gt_27
#print axioms GreenV5.DoubleExp.T_fn_gt_27
#check GreenV5.DoubleExp.profile_pow_exp_integrable
#print axioms GreenV5.DoubleExp.profile_pow_exp_integrable

-- 3. CountermodelSchurPositivity
#check GreenV5.Schur.schurPoly_quarter_pos
#print axioms GreenV5.Schur.schurPoly_quarter_pos
#check GreenV5.Schur.schurPoly_pos
#print axioms GreenV5.Schur.schurPoly_pos
#check GreenV5.Schur.G_beta_pos_all
#print axioms GreenV5.Schur.G_beta_pos_all
#check GreenV5.Schur.H_plus_and_H_minus_posDef
#print axioms GreenV5.Schur.H_plus_and_H_minus_posDef

-- 4. GaussianCoshCountermodel
#check GreenV5.GaussianCosh.fourierProfile_zero_eq
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_eq
#check GreenV5.GaussianCosh.fourierProfile_zero_differentiable
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_differentiable
#check GreenV5.GaussianCosh.fourierProfile_zero_eq_zero_iff
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_eq_zero_iff
#check GreenV5.GaussianCosh.fourierProfile_zero_root
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_root
#check GreenV5.GaussianCosh.fourierProfile_zero_simple
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_simple
#check GreenV5.GaussianCosh.fourierProfile_zero_sphere_lower
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_sphere_lower
#check GreenV5.GaussianCosh.laguerre_F0_at_20pi_neg
#print axioms GreenV5.GaussianCosh.laguerre_F0_at_20pi_neg

-- 5. FourierPerturbationStability
#check GreenV5.Perturbation.KB_le
#print axioms GreenV5.Perturbation.KB_le
#check GreenV5.Perturbation.KB_half_lt_four
#print axioms GreenV5.Perturbation.KB_half_lt_four
#check GreenV5.Perturbation.fourierProfile_perturbation_bound
#print axioms GreenV5.Perturbation.fourierProfile_perturbation_bound
#check GreenV5.Perturbation.fourierProfile_tendstoUniformlyOn
#print axioms GreenV5.Perturbation.fourierProfile_tendstoUniformlyOn
#check GreenV5.Perturbation.fourierProfile_differentiable
#print axioms GreenV5.Perturbation.fourierProfile_differentiable
#check GreenV5.Perturbation.circleIntegral_logDeriv_eq_of_rouche
#print axioms GreenV5.Perturbation.circleIntegral_logDeriv_eq_of_rouche
#check GreenV5.Perturbation.circleIntegral_logDeriv_eq_nat_mul
#print axioms GreenV5.Perturbation.circleIntegral_logDeriv_eq_nat_mul
#check GreenV5.Perturbation.rouche_unique_simple_zero
#print axioms GreenV5.Perturbation.rouche_unique_simple_zero
#check GreenV5.Perturbation.extended_green_nogo_theorem
#print axioms GreenV5.Perturbation.extended_green_nogo_theorem
#check GreenV5.Perturbation.laguerre_violation_persists_small_delta
#print axioms GreenV5.Perturbation.laguerre_violation_persists_small_delta

-- 6. ArithmeticThetaSeparation
#check GreenV5.Arithmetic.trapezoid_step_identity
#print axioms GreenV5.Arithmetic.trapezoid_step_identity
#check GreenV5.Arithmetic.trapezoid_step_bound
#print axioms GreenV5.Arithmetic.trapezoid_step_bound
#check GreenV5.Arithmetic.trapRem_differentiableOn
#print axioms GreenV5.Arithmetic.trapRem_differentiableOn
#check GreenV5.Arithmetic.riemannZeta_eq_Z_N_add_trapRem
#print axioms GreenV5.Arithmetic.riemannZeta_eq_Z_N_add_trapRem
#check GreenV5.Arithmetic.trapezoid_error_bound
#print axioms GreenV5.Arithmetic.trapezoid_error_bound
#check GreenV5.Arithmetic.moebius_mul_dirichlet_eq
#print axioms GreenV5.Arithmetic.moebius_mul_dirichlet_eq
#check GreenV5.Arithmetic.truncCoeff_one
#print axioms GreenV5.Arithmetic.truncCoeff_one
#check GreenV5.Arithmetic.truncCoeff_eq_zero
#print axioms GreenV5.Arithmetic.truncCoeff_eq_zero
#check GreenV5.Arithmetic.zeta_ne_zero_of_moebius_trapezoid
#print axioms GreenV5.Arithmetic.zeta_ne_zero_of_moebius_trapezoid
#check GreenV5.Arithmetic.zeta_ne_zero_of_trapezoid_re
#print axioms GreenV5.Arithmetic.zeta_ne_zero_of_trapezoid_re
#check GreenV5.Arithmetic.riemannZeta_re_gt_two_of_box
#print axioms GreenV5.Arithmetic.riemannZeta_re_gt_two_of_box
#check GreenV5.Arithmetic.thetaR_lower
#print axioms GreenV5.Arithmetic.thetaR_lower
#check GreenV5.Arithmetic.thetaR_upper
#print axioms GreenV5.Arithmetic.thetaR_upper
#check GreenV5.Arithmetic.ratio_dichotomy_lt_two_pi
#print axioms GreenV5.Arithmetic.ratio_dichotomy_lt_two_pi
#check GreenV5.Arithmetic.ratio_dichotomy_ge_two_pi
#print axioms GreenV5.Arithmetic.ratio_dichotomy_ge_two_pi
#check GreenV5.Arithmetic.no_countermodel_comparable_to_thetaR
#print axioms GreenV5.Arithmetic.no_countermodel_comparable_to_thetaR
#check GreenV5.Arithmetic.vaughan_dirichlet_identity
#print axioms GreenV5.Arithmetic.vaughan_dirichlet_identity

open Lean in
run_cmd do
  let e ← getEnv
  let isV5 (n : Name) : Bool :=
    match n.components with
    | `GreenV5 :: _ => true
    | _ => false
  for (n, ci) in e.constants.toList do
    if isV5 n then
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter isV5}"
