import MoebiusRotationNoGo
import MoebiusCoupledTrapezoid
import DirectedArithmeticRemainder
import ExactThetaTailGluing
import LogSlopeInterpolation
import GluedGreenPositivity
import ExactTailFourierStability
import ExactThetaTailNoGo

/-!
# Revision 6 Axiom, Type, and Dependency Audit

Verifies that every public theorem in the eight Revision 6 modules elaborates
cleanly, depends only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and emits its direct intra-project dependency graph (`DEPS`).
-/

-- 1. MoebiusRotationNoGo
#check GreenV6.MoebiusNoGo.re_mul_div_norm_le
#print axioms GreenV6.MoebiusNoGo.re_mul_div_norm_le
#check GreenV6.MoebiusNoGo.re_mul_div_norm_eq_unit_re
#print axioms GreenV6.MoebiusNoGo.re_mul_div_norm_eq_unit_re
#check GreenV6.MoebiusNoGo.moebius_re_implies_modulus
#print axioms GreenV6.MoebiusNoGo.moebius_re_implies_modulus
#check GreenV6.MoebiusNoGo.exists_phase_achieving_modulus
#print axioms GreenV6.MoebiusNoGo.exists_phase_achieving_modulus
#check GreenV6.MoebiusNoGo.zeta_ne_zero_of_modulus_trapezoid
#print axioms GreenV6.MoebiusNoGo.zeta_ne_zero_of_modulus_trapezoid
#check GreenV6.MoebiusNoGo.exists_moebius_re_iff_modulus
#print axioms GreenV6.MoebiusNoGo.exists_moebius_re_iff_modulus
#check GreenV6.MoebiusNoGo.moebius_trapezoid_implies_modulus_pass
#print axioms GreenV6.MoebiusNoGo.moebius_trapezoid_implies_modulus_pass

-- 2. MoebiusCoupledTrapezoid
#check GreenV6.CoupledTrap.cH_one
#print axioms GreenV6.CoupledTrap.cH_one
#check GreenV6.CoupledTrap.cH_eq_zero
#print axioms GreenV6.CoupledTrap.cH_eq_zero
#check GreenV6.CoupledTrap.coupledMain_eq_dirichlet_add_boundary
#print axioms GreenV6.CoupledTrap.coupledMain_eq_dirichlet_add_boundary
#check GreenV6.CoupledTrap.coupledDirichlet_eq_sum_cH
#print axioms GreenV6.CoupledTrap.coupledDirichlet_eq_sum_cH
#check GreenV6.CoupledTrap.coupledDirichlet_cancelled
#print axioms GreenV6.CoupledTrap.coupledDirichlet_cancelled
#check GreenV6.CoupledTrap.moebius_mul_zeta_eq_coupled
#print axioms GreenV6.CoupledTrap.moebius_mul_zeta_eq_coupled
#check GreenV6.CoupledTrap.moebius_mul_zeta_cancelled
#print axioms GreenV6.CoupledTrap.moebius_mul_zeta_cancelled
#check GreenV6.CoupledTrap.norm_coupledRem_le
#print axioms GreenV6.CoupledTrap.norm_coupledRem_le

-- 3. DirectedArithmeticRemainder
#check GreenV6.DirectedRem.bernoulli2Frac_bounds
#print axioms GreenV6.DirectedRem.bernoulli2Frac_bounds
#check GreenV6.DirectedRem.bernoulli2Frac_eq_trapKern
#print axioms GreenV6.DirectedRem.bernoulli2Frac_eq_trapKern
#check GreenV6.DirectedRem.bernoulli2Frac_measurable
#print axioms GreenV6.DirectedRem.bernoulli2Frac_measurable
#check GreenV6.DirectedRem.bernoulli2Frac_cpow_integrableOn
#print axioms GreenV6.DirectedRem.bernoulli2Frac_cpow_integrableOn
#check GreenV6.DirectedRem.trapRem_eq_integral_Ioi
#print axioms GreenV6.DirectedRem.trapRem_eq_integral_Ioi
#check GreenV6.DirectedRem.cpow_neg_mul_trapRem_rescaled
#print axioms GreenV6.DirectedRem.cpow_neg_mul_trapRem_rescaled
#check GreenV6.DirectedRem.coupledRem_eq_signed_kernel_add_boundary
#print axioms GreenV6.DirectedRem.coupledRem_eq_signed_kernel_add_boundary
#check GreenV6.DirectedRem.moebius_two_mul_of_odd
#print axioms GreenV6.DirectedRem.moebius_two_mul_of_odd
#check GreenV6.DirectedRem.pair_boundary_cancel_even
#print axioms GreenV6.DirectedRem.pair_boundary_cancel_even
#check GreenV6.DirectedRem.pair_rem_signed_kernel
#print axioms GreenV6.DirectedRem.pair_rem_signed_kernel

-- 4. ExactThetaTailGluing
#check GreenV6.ThetaTail.p0_eq
#print axioms GreenV6.ThetaTail.p0_eq
#check GreenV6.ThetaTail.p0_bounds
#print axioms GreenV6.ThetaTail.p0_bounds
#check GreenV6.ThetaTail.p0_pos
#print axioms GreenV6.ThetaTail.p0_pos
#check GreenV6.ThetaTail.hasDerivAt_p0
#print axioms GreenV6.ThetaTail.hasDerivAt_p0
#check GreenV6.ThetaTail.deriv_p0_eq
#print axioms GreenV6.ThetaTail.deriv_p0_eq
#check GreenV6.ThetaTail.deriv_p0_bounds
#print axioms GreenV6.ThetaTail.deriv_p0_bounds
#check GreenV6.ThetaTail.hasDerivAt_deriv_p0
#print axioms GreenV6.ThetaTail.hasDerivAt_deriv_p0
#check GreenV6.ThetaTail.logTerm3_abs_le_six
#print axioms GreenV6.ThetaTail.logTerm3_abs_le_six
#check GreenV6.ThetaTail.p0_deriv2_abs_le_six
#print axioms GreenV6.ThetaTail.p0_deriv2_abs_le_six
#check GreenV6.ThetaTail.p0_contDiff
#print axioms GreenV6.ThetaTail.p0_contDiff
#check GreenV6.ThetaTail.hTailTerm_nonneg
#print axioms GreenV6.ThetaTail.hTailTerm_nonneg
#check GreenV6.ThetaTail.pow_mul_exp_neg_le_factorial
#print axioms GreenV6.ThetaTail.pow_mul_exp_neg_le_factorial
#check GreenV6.ThetaTail.tail_geom_bound
#print axioms GreenV6.ThetaTail.tail_geom_bound
#check GreenV6.ThetaTail.pow_le_m10_E4
#print axioms GreenV6.ThetaTail.pow_le_m10_E4
#check GreenV6.ThetaTail.hTailTerm_le
#print axioms GreenV6.ThetaTail.hTailTerm_le
#check GreenV6.ThetaTail.hTail_summable
#print axioms GreenV6.ThetaTail.hTail_summable
#check GreenV6.ThetaTail.hTail_sum_le
#print axioms GreenV6.ThetaTail.hTail_sum_le
#check GreenV6.ThetaTail.thetaR_eq_factor
#print axioms GreenV6.ThetaTail.thetaR_eq_factor
#check GreenV6.ThetaTail.hTheta_ge_three
#print axioms GreenV6.ThetaTail.hTheta_ge_three
#check GreenV6.ThetaTail.thetaR_pos
#print axioms GreenV6.ThetaTail.thetaR_pos
#check GreenV6.ThetaTail.hTail_analyticOnNhd_strip
#print axioms GreenV6.ThetaTail.hTail_analyticOnNhd_strip
#check GreenV6.ThetaTail.hTail_real_analytic
#print axioms GreenV6.ThetaTail.hTail_real_analytic
#check GreenV6.ThetaTail.hTheta_analyticAt
#print axioms GreenV6.ThetaTail.hTheta_analyticAt
#check GreenV6.ThetaTail.hTheta_contDiff
#print axioms GreenV6.ThetaTail.hTheta_contDiff
#check GreenV6.ThetaTail.thetaR_contDiffOn_Ioi
#print axioms GreenV6.ThetaTail.thetaR_contDiffOn_Ioi
#check GreenV6.ThetaTail.thetaR_contDiffAt
#print axioms GreenV6.ThetaTail.thetaR_contDiffAt
#check GreenV6.ThetaTail.hasDerivAt_hTailTerm
#print axioms GreenV6.ThetaTail.hasDerivAt_hTailTerm
#check GreenV6.ThetaTail.hasDerivAt_hTailTerm1
#print axioms GreenV6.ThetaTail.hasDerivAt_hTailTerm1
#check GreenV6.ThetaTail.hasDerivAt_hTailTerm2
#print axioms GreenV6.ThetaTail.hasDerivAt_hTailTerm2
#check GreenV6.ThetaTail.hTailTerm_derivs_abs_le
#print axioms GreenV6.ThetaTail.hTailTerm_derivs_abs_le
#check GreenV6.ThetaTail.hasDerivAt_hTheta
#print axioms GreenV6.ThetaTail.hasDerivAt_hTheta
#check GreenV6.ThetaTail.hasDerivAt_hTheta1
#print axioms GreenV6.ThetaTail.hasDerivAt_hTheta1
#check GreenV6.ThetaTail.hasDerivAt_hTheta2
#print axioms GreenV6.ThetaTail.hasDerivAt_hTheta2
#check GreenV6.ThetaTail.hTheta_derivs_abs_le
#print axioms GreenV6.ThetaTail.hTheta_derivs_abs_le
#check GreenV6.ThetaTail.pR_true_eq
#print axioms GreenV6.ThetaTail.pR_true_eq
#check GreenV6.ThetaTail.hasDerivAt_pR_true
#print axioms GreenV6.ThetaTail.hasDerivAt_pR_true
#check GreenV6.ThetaTail.hasDerivAt_deriv_pR_true
#print axioms GreenV6.ThetaTail.hasDerivAt_deriv_pR_true
#check GreenV6.ThetaTail.pR_true_asymp
#print axioms GreenV6.ThetaTail.pR_true_asymp
#check GreenV6.ThetaTail.pR_true_contDiffAt
#print axioms GreenV6.ThetaTail.pR_true_contDiffAt

-- 5. LogSlopeInterpolation
#check GreenV6.LogSlope.chiR_contDiff
#print axioms GreenV6.LogSlope.chiR_contDiff
#check GreenV6.LogSlope.chiR_nonneg
#print axioms GreenV6.LogSlope.chiR_nonneg
#check GreenV6.LogSlope.chiR_le_one
#print axioms GreenV6.LogSlope.chiR_le_one
#check GreenV6.LogSlope.chiR_zero_of_le
#print axioms GreenV6.LogSlope.chiR_zero_of_le
#check GreenV6.LogSlope.chiR_one_of_ge
#print axioms GreenV6.LogSlope.chiR_one_of_ge
#check GreenV6.LogSlope.chiR_monotone
#print axioms GreenV6.LogSlope.chiR_monotone
#check GreenV6.LogSlope.hasDerivAt_chiR
#print axioms GreenV6.LogSlope.hasDerivAt_chiR
#check GreenV6.LogSlope.deriv_chiR_nonneg
#print axioms GreenV6.LogSlope.deriv_chiR_nonneg
#check GreenV6.LogSlope.deriv_chiR_zero_of_lt
#print axioms GreenV6.LogSlope.deriv_chiR_zero_of_lt
#check GreenV6.LogSlope.deriv_chiR_zero_of_gt
#print axioms GreenV6.LogSlope.deriv_chiR_zero_of_gt
#check GreenV6.LogSlope.hasDerivAt_deriv_chiR
#print axioms GreenV6.LogSlope.hasDerivAt_deriv_chiR
#check GreenV6.LogSlope.deriv_chi_bound
#print axioms GreenV6.LogSlope.deriv_chi_bound
#check GreenV6.LogSlope.deriv2_chi_bound
#print axioms GreenV6.LogSlope.deriv2_chi_bound
#check GreenV6.LogSlope.deriv_chiR_le
#print axioms GreenV6.LogSlope.deriv_chiR_le
#check GreenV6.LogSlope.deriv2_chiR_abs_le
#print axioms GreenV6.LogSlope.deriv2_chiR_abs_le
#check GreenV6.LogSlope.exp_neg_two_mul_10_27
#print axioms GreenV6.LogSlope.exp_neg_two_mul_10_27
#check GreenV6.LogSlope.pR_true_tight_bounds
#print axioms GreenV6.LogSlope.pR_true_tight_bounds
#check GreenV6.LogSlope.pR_true_pos_ge50
#print axioms GreenV6.LogSlope.pR_true_pos_ge50
#check GreenV6.LogSlope.pR_true_gt_p0
#print axioms GreenV6.LogSlope.pR_true_gt_p0
#check GreenV6.LogSlope.log_pR_div_p0_bounds
#print axioms GreenV6.LogSlope.log_pR_div_p0_bounds
#check GreenV6.LogSlope.pR_ratio_bounds
#print axioms GreenV6.LogSlope.pR_ratio_bounds
#check GreenV6.LogSlope.pR_ratio_deriv_abs_le
#print axioms GreenV6.LogSlope.pR_ratio_deriv_abs_le
#check GreenV6.LogSlope.pR_glue_eq_p0
#print axioms GreenV6.LogSlope.pR_glue_eq_p0
#check GreenV6.LogSlope.pR_glue_eq_exp
#print axioms GreenV6.LogSlope.pR_glue_eq_exp
#check GreenV6.LogSlope.pR_glue_eq_pR_true
#print axioms GreenV6.LogSlope.pR_glue_eq_pR_true
#check GreenV6.LogSlope.pR_glue_eq_rpow
#print axioms GreenV6.LogSlope.pR_glue_eq_rpow
#check GreenV6.LogSlope.pR_glue_pos
#print axioms GreenV6.LogSlope.pR_glue_pos
#check GreenV6.LogSlope.pR_glue_ge_p0
#print axioms GreenV6.LogSlope.pR_glue_ge_p0
#check GreenV6.LogSlope.pR_glue_contDiff
#print axioms GreenV6.LogSlope.pR_glue_contDiff
#check GreenV6.LogSlope.qR_glue_eq
#print axioms GreenV6.LogSlope.qR_glue_eq
#check GreenV6.LogSlope.c_consts_pos
#print axioms GreenV6.LogSlope.c_consts_pos
#check GreenV6.LogSlope.qR_glue_bounds
#print axioms GreenV6.LogSlope.qR_glue_bounds

-- 6. GluedGreenPositivity
#check GreenV6.GluedPos.R0_green_ge_100
#print axioms GreenV6.GluedPos.R0_green_ge_100
#check GreenV6.GluedPos.R0_green_gt_margin
#print axioms GreenV6.GluedPos.R0_green_gt_margin
#check GreenV6.GluedPos.P_glue_eq_P0
#print axioms GreenV6.GluedPos.P_glue_eq_P0
#check GreenV6.GluedPos.T_glue_eq_T0
#print axioms GreenV6.GluedPos.T_glue_eq_T0
#check GreenV6.GluedPos.P_glue_eq_p_mul_q
#print axioms GreenV6.GluedPos.P_glue_eq_p_mul_q
#check GreenV6.GluedPos.P_glue_pos
#print axioms GreenV6.GluedPos.P_glue_pos
#check GreenV6.GluedPos.P_glue_lt_22
#print axioms GreenV6.GluedPos.P_glue_lt_22
#check GreenV6.GluedPos.T_glue_eq
#print axioms GreenV6.GluedPos.T_glue_eq
#check GreenV6.GluedPos.T_glue_ge_38t
#print axioms GreenV6.GluedPos.T_glue_ge_38t
#check GreenV6.GluedPos.T_glue_gt_27t
#print axioms GreenV6.GluedPos.T_glue_gt_27t
#check GreenV6.GluedPos.G_beta_glue_pos_all
#print axioms GreenV6.GluedPos.G_beta_glue_pos_all
#check GreenV6.GluedPos.H_plus_and_H_minus_glue_posDef
#print axioms GreenV6.GluedPos.H_plus_and_H_minus_glue_posDef

-- 7. ExactTailFourierStability
#check GreenV6.ExactTail.Phi_glue_even
#print axioms GreenV6.ExactTail.Phi_glue_even
#check GreenV6.ExactTail.Theta_glue_even
#print axioms GreenV6.ExactTail.Theta_glue_even
#check GreenV6.ExactTail.thetaTilde_even
#print axioms GreenV6.ExactTail.thetaTilde_even
#check GreenV6.ExactTail.Theta_glue_pos
#print axioms GreenV6.ExactTail.Theta_glue_pos
#check GreenV6.ExactTail.thetaTilde_pos
#print axioms GreenV6.ExactTail.thetaTilde_pos
#check GreenV6.ExactTail.Phi0_even
#print axioms GreenV6.ExactTail.Phi0_even
#check GreenV6.ExactTail.Phi_glue_eq_Phi0
#print axioms GreenV6.ExactTail.Phi_glue_eq_Phi0
#check GreenV6.ExactTail.Theta_glue_eq_profile0
#print axioms GreenV6.ExactTail.Theta_glue_eq_profile0
#check GreenV6.ExactTail.hasDerivAt_Phi_glue_pos
#print axioms GreenV6.ExactTail.hasDerivAt_Phi_glue_pos
#check GreenV6.ExactTail.Phi_glue_contDiff
#print axioms GreenV6.ExactTail.Phi_glue_contDiff
#check GreenV6.ExactTail.Theta_glue_contDiff
#print axioms GreenV6.ExactTail.Theta_glue_contDiff
#check GreenV6.ExactTail.thetaTilde_contDiff
#print axioms GreenV6.ExactTail.thetaTilde_contDiff
#check GreenV6.ExactTail.neg_log_thetaTilde
#print axioms GreenV6.ExactTail.neg_log_thetaTilde
#check GreenV6.ExactTail.deriv_neg_log_thetaTilde_pos
#print axioms GreenV6.ExactTail.deriv_neg_log_thetaTilde_pos
#check GreenV6.ExactTail.deriv2_neg_log_thetaTilde_pos
#print axioms GreenV6.ExactTail.deriv2_neg_log_thetaTilde_pos
#check GreenV6.ExactTail.Phi_glue_strictConvexOn
#print axioms GreenV6.ExactTail.Phi_glue_strictConvexOn
#check GreenV6.ExactTail.Phi_glue_eq_neg_log_thetaR_add_CR
#print axioms GreenV6.ExactTail.Phi_glue_eq_neg_log_thetaR_add_CR
#check GreenV6.ExactTail.thetaTilde_eq_thetaR_abs_tail
#print axioms GreenV6.ExactTail.thetaTilde_eq_thetaR_abs_tail
#check GreenV6.ExactTail.thetaTilde_eq_thetaR_pos_tail
#print axioms GreenV6.ExactTail.thetaTilde_eq_thetaR_pos_tail
#check GreenV6.ExactTail.Theta_glue_le_profile0
#print axioms GreenV6.ExactTail.Theta_glue_le_profile0
#check GreenV6.ExactTail.fourierThetaTilde_eq_mul
#print axioms GreenV6.ExactTail.fourierThetaTilde_eq_mul
#check GreenV6.ExactTail.thetaGlue_fourier_integrable
#print axioms GreenV6.ExactTail.thetaGlue_fourier_integrable
#check GreenV6.ExactTail.fourierThetaGlue_differentiable
#print axioms GreenV6.ExactTail.fourierThetaGlue_differentiable
#check GreenV6.ExactTail.fourierThetaTilde_differentiable
#print axioms GreenV6.ExactTail.fourierThetaTilde_differentiable
#check GreenV6.ExactTail.profile0_exp_integrable
#print axioms GreenV6.ExactTail.profile0_exp_integrable
#check GreenV6.ExactTail.fourierThetaGlue_sub_bound
#print axioms GreenV6.ExactTail.fourierThetaGlue_sub_bound
#check GreenV6.ExactTail.tailIntegral_tendsto_zero
#print axioms GreenV6.ExactTail.tailIntegral_tendsto_zero
#check GreenV6.ExactTail.fourierThetaTilde_unique_simple_zero
#print axioms GreenV6.ExactTail.fourierThetaTilde_unique_simple_zero

-- 8. ExactThetaTailNoGo
#check GreenV6.ExactTailNoGo.thetaTilde_boundary_flux_tendsto_zero
#print axioms GreenV6.ExactTailNoGo.thetaTilde_boundary_flux_tendsto_zero
#check GreenV6.ExactTailNoGo.exact_theta_tail_nogo_theorem
#print axioms GreenV6.ExactTailNoGo.exact_theta_tail_nogo_theorem
#check GreenV6.ExactTailNoGo.real_analytic_tail_rigidity
#print axioms GreenV6.ExactTailNoGo.real_analytic_tail_rigidity
#check GreenV6.ExactTailNoGo.thetaTilde_not_real_analytic
#print axioms GreenV6.ExactTailNoGo.thetaTilde_not_real_analytic
#check GreenV6.ExactTailNoGo.thetaR_ext_eq_thetaR
#print axioms GreenV6.ExactTailNoGo.thetaR_ext_eq_thetaR
#check GreenV6.ExactTailNoGo.thetaR_ext_analyticAt
#print axioms GreenV6.ExactTailNoGo.thetaR_ext_analyticAt
#check GreenV6.ExactTailNoGo.realAnalyticAsympVar_analyticAt
#print axioms GreenV6.ExactTailNoGo.realAnalyticAsympVar_analyticAt
#check GreenV6.ExactTailNoGo.realAnalyticAsympVar_ratio_tendsto_one
#print axioms GreenV6.ExactTailNoGo.realAnalyticAsympVar_ratio_tendsto_one

open Lean in
run_cmd do
  let e ← getEnv
  let isProj (n : Name) : Bool :=
    match n.components with
    | `GreenV6 :: _ => true
    | `GreenV5 :: _ => true
    | _ => false
  for (n, ci) in e.constants.toList do
    if n.components.head? == some `GreenV6 then
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter isProj}"
