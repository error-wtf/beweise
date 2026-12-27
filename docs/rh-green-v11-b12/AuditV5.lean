import GreenOrientationNoGo
import DoubleExponentialCountermodel
import CountermodelSchurPositivity
import GaussianCoshCountermodel
import FourierPerturbationStability
import ArithmeticThetaSeparation

#check GreenV5.Arithmetic.Z_N
#print axioms GreenV5.Arithmetic.Z_N
#check GreenV5.Arithmetic.D_N
#print axioms GreenV5.Arithmetic.D_N
#check GreenV5.Arithmetic.trapKern
#print axioms GreenV5.Arithmetic.trapKern
#check GreenV5.Arithmetic.trapKern_nonneg_le
#print axioms GreenV5.Arithmetic.trapKern_nonneg_le
#check GreenV5.Arithmetic.hasDerivAt_ofReal_cpow
#print axioms GreenV5.Arithmetic.hasDerivAt_ofReal_cpow
#check GreenV5.Arithmetic.trapezoid_step_identity
#print axioms GreenV5.Arithmetic.trapezoid_step_identity
#check GreenV5.Arithmetic.trapezoid_step_bound
#print axioms GreenV5.Arithmetic.trapezoid_step_bound
#check GreenV5.Arithmetic.trapRemTerm
#print axioms GreenV5.Arithmetic.trapRemTerm
#check GreenV5.Arithmetic.trapRem
#print axioms GreenV5.Arithmetic.trapRem
#check GreenV5.Arithmetic.norm_trapRemTerm_le
#print axioms GreenV5.Arithmetic.norm_trapRemTerm_le
#check GreenV5.Arithmetic.summable_telescope_rpow
#print axioms GreenV5.Arithmetic.summable_telescope_rpow
#check GreenV5.Arithmetic.norm_trapRem_le
#print axioms GreenV5.Arithmetic.norm_trapRem_le
#check GreenV5.Arithmetic.riemannZeta_eq_Z_N_add_trapRem_gt_one
#print axioms GreenV5.Arithmetic.riemannZeta_eq_Z_N_add_trapRem_gt_one
#check GreenV5.Arithmetic.intervalIntegral_cpow_differentiable
#print axioms GreenV5.Arithmetic.intervalIntegral_cpow_differentiable
#check GreenV5.Arithmetic.nat_cpow_neg_differentiable
#print axioms GreenV5.Arithmetic.nat_cpow_neg_differentiable
#check GreenV5.Arithmetic.trapRem_differentiableOn
#print axioms GreenV5.Arithmetic.trapRem_differentiableOn
#check GreenV5.Arithmetic.riemannZeta_eq_Z_N_add_trapRem
#print axioms GreenV5.Arithmetic.riemannZeta_eq_Z_N_add_trapRem
#check GreenV5.Arithmetic.trapezoid_error_bound
#print axioms GreenV5.Arithmetic.trapezoid_error_bound
#check GreenV5.Arithmetic.trapezoid_error_bound_gt_one
#print axioms GreenV5.Arithmetic.trapezoid_error_bound_gt_one
#check GreenV5.Arithmetic.nat_cpow_neg_mul
#print axioms GreenV5.Arithmetic.nat_cpow_neg_mul
#check GreenV5.Arithmetic.moebiusPoly
#print axioms GreenV5.Arithmetic.moebiusPoly
#check GreenV5.Arithmetic.truncCoeff
#print axioms GreenV5.Arithmetic.truncCoeff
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
#check GreenV5.Arithmetic.thetaR
#print axioms GreenV5.Arithmetic.thetaR
#check GreenV5.Arithmetic.thetaR_term_nonneg
#print axioms GreenV5.Arithmetic.thetaR_term_nonneg
#check GreenV5.Arithmetic.pow4_exp_neg_le
#print axioms GreenV5.Arithmetic.pow4_exp_neg_le
#check GreenV5.Arithmetic.thetaR_summable
#print axioms GreenV5.Arithmetic.thetaR_summable
#check GreenV5.Arithmetic.thetaR_lower
#print axioms GreenV5.Arithmetic.thetaR_lower
#check GreenV5.Arithmetic.thetaR_upper
#print axioms GreenV5.Arithmetic.thetaR_upper
#check GreenV5.Arithmetic.tendsto_exp_two_sub_quad_atTop
#print axioms GreenV5.Arithmetic.tendsto_exp_two_sub_quad_atTop
#check GreenV5.Arithmetic.ratio_dichotomy_lt_two_pi
#print axioms GreenV5.Arithmetic.ratio_dichotomy_lt_two_pi
#check GreenV5.Arithmetic.ratio_dichotomy_ge_two_pi
#print axioms GreenV5.Arithmetic.ratio_dichotomy_ge_two_pi
#check GreenV5.Arithmetic.no_countermodel_comparable_to_thetaR
#print axioms GreenV5.Arithmetic.no_countermodel_comparable_to_thetaR
#check GreenV5.Arithmetic.vaughan_dirichlet_identity
#print axioms GreenV5.Arithmetic.vaughan_dirichlet_identity
#check GreenV5.Schur.corrF
#print axioms GreenV5.Schur.corrF
#check GreenV5.Schur.corrF'
#print axioms GreenV5.Schur.corrF'
#check GreenV5.Schur.corrK
#print axioms GreenV5.Schur.corrK
#check GreenV5.Schur.corrK'
#print axioms GreenV5.Schur.corrK'
#check GreenV5.Schur.hasDerivAt_corrF
#print axioms GreenV5.Schur.hasDerivAt_corrF
#check GreenV5.Schur.hasDerivAt_corrK_interior
#print axioms GreenV5.Schur.hasDerivAt_corrK_interior
#check GreenV5.Schur.schurPoly
#print axioms GreenV5.Schur.schurPoly
#check GreenV5.Schur.schurPoly_quarter_pos
#print axioms GreenV5.Schur.schurPoly_quarter_pos
#check GreenV5.Schur.schurPoly_pos
#print axioms GreenV5.Schur.schurPoly_pos
#check GreenV5.Schur.G_beta
#print axioms GreenV5.Schur.G_beta
#check GreenV5.Schur.G_beta_pos_all
#print axioms GreenV5.Schur.G_beta_pos_all
#check GreenV5.Schur.H_plus_and_H_minus_posDef
#print axioms GreenV5.Schur.H_plus_and_H_minus_posDef
#check GreenV5.DoubleExp.cParam
#print axioms GreenV5.DoubleExp.cParam
#check GreenV5.DoubleExp.cParam_pos
#print axioms GreenV5.DoubleExp.cParam_pos
#check GreenV5.DoubleExp.cParam_lt_one
#print axioms GreenV5.DoubleExp.cParam_lt_one
#check GreenV5.DoubleExp.profile
#print axioms GreenV5.DoubleExp.profile
#check GreenV5.DoubleExp.logTerm
#print axioms GreenV5.DoubleExp.logTerm
#check GreenV5.DoubleExp.Phi
#print axioms GreenV5.DoubleExp.Phi
#check GreenV5.DoubleExp.P_fn
#print axioms GreenV5.DoubleExp.P_fn
#check GreenV5.DoubleExp.T_fn
#print axioms GreenV5.DoubleExp.T_fn
#check GreenV5.DoubleExp.denom_pos
#print axioms GreenV5.DoubleExp.denom_pos
#check GreenV5.DoubleExp.profile_even
#print axioms GreenV5.DoubleExp.profile_even
#check GreenV5.DoubleExp.profile_pos
#print axioms GreenV5.DoubleExp.profile_pos
#check GreenV5.DoubleExp.profile_smooth
#print axioms GreenV5.DoubleExp.profile_smooth
#check GreenV5.DoubleExp.profile_eq_exp_neg_Phi
#print axioms GreenV5.DoubleExp.profile_eq_exp_neg_Phi
#check GreenV5.DoubleExp.cosh_eq_abs_bounds
#print axioms GreenV5.DoubleExp.cosh_eq_abs_bounds
#check GreenV5.DoubleExp.cosh_two_bounds
#print axioms GreenV5.DoubleExp.cosh_two_bounds
#check GreenV5.DoubleExp.double_exp_upper
#print axioms GreenV5.DoubleExp.double_exp_upper
#check GreenV5.DoubleExp.double_exp_lower
#print axioms GreenV5.DoubleExp.double_exp_lower
#check GreenV5.DoubleExp.log_profile_double_exp_asymp
#print axioms GreenV5.DoubleExp.log_profile_double_exp_asymp
#check GreenV5.DoubleExp.logTerm1
#print axioms GreenV5.DoubleExp.logTerm1
#check GreenV5.DoubleExp.logTerm2
#print axioms GreenV5.DoubleExp.logTerm2
#check GreenV5.DoubleExp.logTerm3
#print axioms GreenV5.DoubleExp.logTerm3
#check GreenV5.DoubleExp.logTerm4
#print axioms GreenV5.DoubleExp.logTerm4
#check GreenV5.DoubleExp.hasDerivAt_logTerm
#print axioms GreenV5.DoubleExp.hasDerivAt_logTerm
#check GreenV5.DoubleExp.hasDerivAt_logTerm1
#print axioms GreenV5.DoubleExp.hasDerivAt_logTerm1
#check GreenV5.DoubleExp.hasDerivAt_logTerm2
#print axioms GreenV5.DoubleExp.hasDerivAt_logTerm2
#check GreenV5.DoubleExp.hasDerivAt_logTerm3
#print axioms GreenV5.DoubleExp.hasDerivAt_logTerm3
#check GreenV5.DoubleExp.logTerm2_bounds
#print axioms GreenV5.DoubleExp.logTerm2_bounds
#check GreenV5.DoubleExp.logTerm4_abs_le_four
#print axioms GreenV5.DoubleExp.logTerm4_abs_le_four
#check GreenV5.DoubleExp.logTerm3_abs_le_four_mul
#print axioms GreenV5.DoubleExp.logTerm3_abs_le_four_mul
#check GreenV5.DoubleExp.logTerm1_bounds
#print axioms GreenV5.DoubleExp.logTerm1_bounds
#check GreenV5.DoubleExp.hasDerivAt_Phi
#print axioms GreenV5.DoubleExp.hasDerivAt_Phi
#check GreenV5.DoubleExp.deriv_Phi_eq
#print axioms GreenV5.DoubleExp.deriv_Phi_eq
#check GreenV5.DoubleExp.hasDerivAt_deriv_Phi
#print axioms GreenV5.DoubleExp.hasDerivAt_deriv_Phi
#check GreenV5.DoubleExp.P_fn_eq
#print axioms GreenV5.DoubleExp.P_fn_eq
#check GreenV5.DoubleExp.hasDerivAt_P_fn
#print axioms GreenV5.DoubleExp.hasDerivAt_P_fn
#check GreenV5.DoubleExp.deriv_P_fn_eq
#print axioms GreenV5.DoubleExp.deriv_P_fn_eq
#check GreenV5.DoubleExp.Phi_deriv_ge
#print axioms GreenV5.DoubleExp.Phi_deriv_ge
#check GreenV5.DoubleExp.P_fn_ge
#print axioms GreenV5.DoubleExp.P_fn_ge
#check GreenV5.DoubleExp.P_fn_ge_19
#print axioms GreenV5.DoubleExp.P_fn_ge_19
#check GreenV5.DoubleExp.Phi_strictConvexOn
#print axioms GreenV5.DoubleExp.Phi_strictConvexOn
#check GreenV5.DoubleExp.cosh_one_lt_two
#print axioms GreenV5.DoubleExp.cosh_one_lt_two
#check GreenV5.DoubleExp.P_fn_lt_22
#print axioms GreenV5.DoubleExp.P_fn_lt_22
#check GreenV5.DoubleExp.sinh_le_mul_cosh
#print axioms GreenV5.DoubleExp.sinh_le_mul_cosh
#check GreenV5.DoubleExp.T_fn_gt_27
#print axioms GreenV5.DoubleExp.T_fn_gt_27
#check GreenV5.DoubleExp.profile_pow_exp_integrable
#print axioms GreenV5.DoubleExp.profile_pow_exp_integrable
#check GreenV5.Perturbation.KB
#print axioms GreenV5.Perturbation.KB
#check GreenV5.Perturbation.integral_gauss_abs_le
#print axioms GreenV5.Perturbation.integral_gauss_abs_le
#check GreenV5.Perturbation.KB_integrable
#print axioms GreenV5.Perturbation.KB_integrable
#check GreenV5.Perturbation.KB_le
#print axioms GreenV5.Perturbation.KB_le
#check GreenV5.Perturbation.KB_half_lt_four
#print axioms GreenV5.Perturbation.KB_half_lt_four
#check GreenV5.Perturbation.profile_fourier_integrable
#print axioms GreenV5.Perturbation.profile_fourier_integrable
#check GreenV5.Perturbation.fourierProfile_perturbation_bound
#print axioms GreenV5.Perturbation.fourierProfile_perturbation_bound
#check GreenV5.Perturbation.fourierProfile_tendstoUniformlyOn
#print axioms GreenV5.Perturbation.fourierProfile_tendstoUniformlyOn
#check GreenV5.Perturbation.hasDerivAt_fourierProfile
#print axioms GreenV5.Perturbation.hasDerivAt_fourierProfile
#check GreenV5.Perturbation.fourierProfile_differentiable
#print axioms GreenV5.Perturbation.fourierProfile_differentiable
#check GreenV5.Perturbation.logDeriv_mul_eq
#print axioms GreenV5.Perturbation.logDeriv_mul_eq
#check GreenV5.Perturbation.circleIntegral_logDeriv_eq_zero
#print axioms GreenV5.Perturbation.circleIntegral_logDeriv_eq_zero
#check GreenV5.Perturbation.circleIntegral_logDeriv_eq_of_rouche
#print axioms GreenV5.Perturbation.circleIntegral_logDeriv_eq_of_rouche
#check GreenV5.Perturbation.entire_factor_zero
#print axioms GreenV5.Perturbation.entire_factor_zero
#check GreenV5.Perturbation.finite_zeros_closedBall
#print axioms GreenV5.Perturbation.finite_zeros_closedBall
#check GreenV5.Perturbation.circleIntegral_logDeriv_eq_nat_mul
#print axioms GreenV5.Perturbation.circleIntegral_logDeriv_eq_nat_mul
#check GreenV5.Perturbation.rouche_unique_simple_zero
#print axioms GreenV5.Perturbation.rouche_unique_simple_zero
#check GreenV5.Perturbation.extended_green_nogo_theorem
#print axioms GreenV5.Perturbation.extended_green_nogo_theorem
#check GreenV5.Perturbation.laguerre_violation_persists_small_delta
#print axioms GreenV5.Perturbation.laguerre_violation_persists_small_delta
#check GreenV5.GaussianCosh.fourierProfile
#print axioms GreenV5.GaussianCosh.fourierProfile
#check GreenV5.GaussianCosh.F0_closed
#print axioms GreenV5.GaussianCosh.F0_closed
#check GreenV5.GaussianCosh.integral_gauss_linear
#print axioms GreenV5.GaussianCosh.integral_gauss_linear
#check GreenV5.GaussianCosh.fourierProfile_zero_eq
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_eq
#check GreenV5.GaussianCosh.F0_closed_differentiable
#print axioms GreenV5.GaussianCosh.F0_closed_differentiable
#check GreenV5.GaussianCosh.fourierProfile_zero_differentiable
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_differentiable
#check GreenV5.GaussianCosh.alpha0
#print axioms GreenV5.GaussianCosh.alpha0
#check GreenV5.GaussianCosh.one_add_cos_div_cosh_factor
#print axioms GreenV5.GaussianCosh.one_add_cos_div_cosh_factor
#check GreenV5.GaussianCosh.fourierProfile_zero_eq_zero_iff
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_eq_zero_iff
#check GreenV5.GaussianCosh.fourierProfile_zero_root
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_root
#check GreenV5.GaussianCosh.hasDerivAt_F0_closed
#print axioms GreenV5.GaussianCosh.hasDerivAt_F0_closed
#check GreenV5.GaussianCosh.fourierProfile_zero_simple
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_simple
#check GreenV5.GaussianCosh.radius
#print axioms GreenV5.GaussianCosh.radius
#check GreenV5.GaussianCosh.margin
#print axioms GreenV5.GaussianCosh.margin
#check GreenV5.GaussianCosh.radius_pos
#print axioms GreenV5.GaussianCosh.radius_pos
#check GreenV5.GaussianCosh.radius_lt_b
#print axioms GreenV5.GaussianCosh.radius_lt_b
#check GreenV5.GaussianCosh.radius_strip
#print axioms GreenV5.GaussianCosh.radius_strip
#check GreenV5.GaussianCosh.margin_pos
#print axioms GreenV5.GaussianCosh.margin_pos
#check GreenV5.GaussianCosh.norm_sin_ge_half
#print axioms GreenV5.GaussianCosh.norm_sin_ge_half
#check GreenV5.GaussianCosh.fourierProfile_zero_sphere_lower
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_sphere_lower
#check GreenV5.GaussianCosh.F0_real
#print axioms GreenV5.GaussianCosh.F0_real
#check GreenV5.GaussianCosh.fourierProfile_zero_real_eq
#print axioms GreenV5.GaussianCosh.fourierProfile_zero_real_eq
#check GreenV5.GaussianCosh.laguerre_F0_at_20pi_neg
#print axioms GreenV5.GaussianCosh.laguerre_F0_at_20pi_neg
#check GreenV5.Orientation.reflected_hasDerivAt
#print axioms GreenV5.Orientation.reflected_hasDerivAt
#check GreenV5.Orientation.flux_integral_left
#print axioms GreenV5.Orientation.flux_integral_left
#check GreenV5.Orientation.flux_integral_right
#print axioms GreenV5.Orientation.flux_integral_right
#check GreenV5.Orientation.flux_limit_balance
#print axioms GreenV5.Orientation.flux_limit_balance
#check GreenV5.Orientation.boundaryFluxBound
#print axioms GreenV5.Orientation.boundaryFluxBound
#check GreenV5.Orientation.boundary_flux_tendsto_zero
#print axioms GreenV5.Orientation.boundary_flux_tendsto_zero
#check GreenV5.Orientation.boundary_flux_majorized
#print axioms GreenV5.Orientation.boundary_flux_majorized
#check GreenV5.Orientation.hermForm
#print axioms GreenV5.Orientation.hermForm
#check GreenV5.Orientation.hermForm_posDef_iff_schur
#print axioms GreenV5.Orientation.hermForm_posDef_iff_schur
#check GreenV5.Orientation.right_matrix_posDef
#print axioms GreenV5.Orientation.right_matrix_posDef
#check GreenV5.Orientation.left_matrix_posDef
#print axioms GreenV5.Orientation.left_matrix_posDef
