import SmoothMellinFactorization
import SmallDivisorPowerClosure
import InfiniteConvolutionGevrey
import InfiniteMellinProduct
import ArithmeticPoissonAndLogClosure
import LargeDivisorNoGoAndBridge
import SmoothBSplineExactIBP
import SmoothLandauClosure
import InfiniteConvolutionRealized

/-!
# Revision 8 Axiom, Type, and Dependency Audit (Post-Audit Fixes)

Verifies that every public theorem across all nine Revision 8 modules elaborates
cleanly, depends only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and emits its direct intra-project dependency graph (`DEPS`),
including `RH.A11` dependencies used by `SmoothLandauClosure`.
-/

-- 1. SmoothMellinFactorization (18 theorems)
#check GreenV8.SmoothMellin.deltaM_pos
#print axioms GreenV8.SmoothMellin.deltaM_pos
#check GreenV8.SmoothMellin.phiSmoothC_eq_zero_of_le_zero
#print axioms GreenV8.SmoothMellin.phiSmoothC_eq_zero_of_le_zero
#check GreenV8.SmoothMellin.phiSmoothC_eq_phiSmooth_of_pos
#print axioms GreenV8.SmoothMellin.phiSmoothC_eq_phiSmooth_of_pos
#check GreenV8.SmoothMellin.phiSmoothC_nonneg
#print axioms GreenV8.SmoothMellin.phiSmoothC_nonneg
#check GreenV8.SmoothMellin.phiSmoothC_eq_zero_outside_support
#print axioms GreenV8.SmoothMellin.phiSmoothC_eq_zero_outside_support
#check GreenV8.SmoothMellin.phiSmoothC_eq_zero_outside_A11
#print axioms GreenV8.SmoothMellin.phiSmoothC_eq_zero_outside_A11
#check GreenV8.SmoothMellin.phiSmoothC_continuous
#print axioms GreenV8.SmoothMellin.phiSmoothC_continuous
#check GreenV8.SmoothMellin.sinhFactor_zero
#print axioms GreenV8.SmoothMellin.sinhFactor_zero
#check GreenV8.SmoothMellin.sinhFactor_ne_zero_of_re_ne_zero
#print axioms GreenV8.SmoothMellin.sinhFactor_ne_zero_of_re_ne_zero
#check GreenV8.SmoothMellin.sinhFactor_differentiable
#print axioms GreenV8.SmoothMellin.sinhFactor_differentiable
#check GreenV8.SmoothMellin.mellinFactorM_zero
#print axioms GreenV8.SmoothMellin.mellinFactorM_zero
#check GreenV8.SmoothMellin.mellinFactorM_ne_zero
#print axioms GreenV8.SmoothMellin.mellinFactorM_ne_zero
#check GreenV8.SmoothMellin.mellinFactorM_differentiable
#print axioms GreenV8.SmoothMellin.mellinFactorM_differentiable
#check GreenV8.SmoothMellin.laplace_uniform_box_eq_sinh
#print axioms GreenV8.SmoothMellin.laplace_uniform_box_eq_sinh
#check GreenV8.SmoothMellin.mellin_y_deriv_eq
#print axioms GreenV8.SmoothMellin.mellin_y_deriv_eq
#check GreenV8.SmoothMellin.mellin_term_change_of_vars
#print axioms GreenV8.SmoothMellin.mellin_term_change_of_vars
#check GreenV8.SmoothMellin.mellin_TW_product_identity
#print axioms GreenV8.SmoothMellin.mellin_TW_product_identity
#check GreenV8.SmoothMellin.landau_product_eq
#print axioms GreenV8.SmoothMellin.landau_product_eq

-- 2. SmallDivisorPowerClosure (7 theorems)
#check GreenV8.SmallDiv.channel_integral_eq_neg_sum
#print axioms GreenV8.SmallDiv.channel_integral_eq_neg_sum
#check GreenV8.SmallDiv.abs_channel_integral_le_sq_of_C2
#print axioms GreenV8.SmallDiv.abs_channel_integral_le_sq_of_C2
#check GreenV8.SmallDiv.sum_small_divisors_sq_le
#print axioms GreenV8.SmallDiv.sum_small_divisors_sq_le
#check GreenV8.SmallDiv.small_divisor_closure_5_6
#print axioms GreenV8.SmallDiv.small_divisor_closure_5_6
#check GreenV8.SmallDiv.small_divisor_closure_general_m
#print axioms GreenV8.SmallDiv.small_divisor_closure_general_m
#check GreenV8.SmallDiv.cutoff_exponent_beats_fixed_eta
#print axioms GreenV8.SmallDiv.cutoff_exponent_beats_fixed_eta
#check GreenV8.SmallDiv.remaining_j_range_5_6
#print axioms GreenV8.SmallDiv.remaining_j_range_5_6

-- 3. InfiniteConvolutionGevrey (19 theorems)
#check GreenV8.InfConv.aSeq_pos
#print axioms GreenV8.InfConv.aSeq_pos
#check GreenV8.InfConv.aSeq_partial_sum
#print axioms GreenV8.InfConv.aSeq_partial_sum
#check GreenV8.InfConv.aSeq_hasSum
#print axioms GreenV8.InfConv.aSeq_hasSum
#check GreenV8.InfConv.aSeq_summable
#print axioms GreenV8.InfConv.aSeq_summable
#check GreenV8.InfConv.aSeq_tsum_eq
#print axioms GreenV8.InfConv.aSeq_tsum_eq
#check GreenV8.InfConv.aSeq_le_div_sq
#print axioms GreenV8.InfConv.aSeq_le_div_sq
#check GreenV8.InfConv.aSeq_sq_summable
#print axioms GreenV8.InfConv.aSeq_sq_summable
#check GreenV8.InfConv.zetaReal_summable
#print axioms GreenV8.InfConv.zetaReal_summable
#check GreenV8.InfConv.zetaReal_pos
#print axioms GreenV8.InfConv.zetaReal_pos
#check GreenV8.InfConv.aSeqP_pos
#print axioms GreenV8.InfConv.aSeqP_pos
#check GreenV8.InfConv.aSeqP_tsum_eq
#print axioms GreenV8.InfConv.aSeqP_tsum_eq
#check GreenV8.InfConv.aSeqP_sq_summable
#print axioms GreenV8.InfConv.aSeqP_sq_summable
#check GreenV8.InfConv.harmonic_not_summable
#print axioms GreenV8.InfConv.harmonic_not_summable
#check GreenV8.InfConv.prod_inv_aSeq
#print axioms GreenV8.InfConv.prod_inv_aSeq
#check GreenV8.InfConv.gevrey2_deriv_majorant
#print axioms GreenV8.InfConv.gevrey2_deriv_majorant
#check GreenV8.InfConv.prod_inv_aSeqP
#print axioms GreenV8.InfConv.prod_inv_aSeqP
#check GreenV8.InfConv.phiInf_support_endpoints
#print axioms GreenV8.InfConv.phiInf_support_endpoints
#check GreenV8.InfConv.stretched_exp_of_gevrey2
#print axioms GreenV8.InfConv.stretched_exp_of_gevrey2
#check GreenV8.InfConv.stretched_exp_of_gevrey_p
#print axioms GreenV8.InfConv.stretched_exp_of_gevrey_p

-- 4. InfiniteMellinProduct (11 theorems)
#check GreenV8.InfMellin.norm_sinhFactor_sub_one_le
#print axioms GreenV8.InfMellin.norm_sinhFactor_sub_one_le
#check GreenV8.InfMellin.norm_sinhFactor_aSeq_sub_one_le
#print axioms GreenV8.InfMellin.norm_sinhFactor_aSeq_sub_one_le
#check GreenV8.InfMellin.summable_norm_sinhFactor_sub_one
#print axioms GreenV8.InfMellin.summable_norm_sinhFactor_sub_one
#check GreenV8.InfMellin.GInf_zero
#print axioms GreenV8.InfMellin.GInf_zero
#check GreenV8.InfMellin.mellinWInf_zero
#print axioms GreenV8.InfMellin.mellinWInf_zero
#check GreenV8.InfMellin.GInf_multipliable
#print axioms GreenV8.InfMellin.GInf_multipliable
#check GreenV8.InfMellin.GInf_ne_zero
#print axioms GreenV8.InfMellin.GInf_ne_zero
#check GreenV8.InfMellin.mellinWInf_ne_zero
#print axioms GreenV8.InfMellin.mellinWInf_ne_zero
#check GreenV8.InfMellin.GInf_differentiable
#print axioms GreenV8.InfMellin.GInf_differentiable
#check GreenV8.InfMellin.mellinWInf_differentiable
#print axioms GreenV8.InfMellin.mellinWInf_differentiable
#check GreenV8.InfMellin.GInfP_ne_zero
#print axioms GreenV8.InfMellin.GInfP_ne_zero

-- 5. ArithmeticPoissonAndLogClosure (8 theorems)
#check GreenV8.LogClosure.sqrt_mul_ge_avg
#print axioms GreenV8.LogClosure.sqrt_mul_ge_avg
#check GreenV8.LogClosure.summable_exp_neg_sqrt
#print axioms GreenV8.LogClosure.summable_exp_neg_sqrt
#check GreenV8.LogClosure.channel_stretched_exp_bound
#print axioms GreenV8.LogClosure.channel_stretched_exp_bound
#check GreenV8.LogClosure.log_small_divisor_closure
#print axioms GreenV8.LogClosure.log_small_divisor_closure
#check GreenV8.LogClosure.log_cutoff_beats_power_cutoff
#print axioms GreenV8.LogClosure.log_cutoff_beats_power_cutoff
#check GreenV8.LogClosure.gevrey_p_log_cutoff_closure
#print axioms GreenV8.LogClosure.gevrey_p_log_cutoff_closure
#check GreenV8.LogClosure.combinedWeightQ_eq_zero_of_gt
#print axioms GreenV8.LogClosure.combinedWeightQ_eq_zero_of_gt
#check GreenV8.LogClosure.remaining_j_range_log
#print axioms GreenV8.LogClosure.remaining_j_range_log

-- 6. LargeDivisorNoGoAndBridge (6 theorems)
#check GreenV8.LargeDivNoGo.ratio_lt_three_halves
#print axioms GreenV8.LargeDivNoGo.ratio_lt_three_halves
#check GreenV8.LargeDivNoGo.channel_two_isolated
#print axioms GreenV8.LargeDivNoGo.channel_two_isolated
#check GreenV8.LargeDivNoGo.large_divisor_abs_sum_linear_lower
#print axioms GreenV8.LargeDivNoGo.large_divisor_abs_sum_linear_lower
#check GreenV8.LargeDivNoGo.producer_T_lower_of_large_divisor_rest
#print axioms GreenV8.LargeDivNoGo.producer_T_lower_of_large_divisor_rest
#check GreenV8.LargeDivNoGo.riemannZeta_ne_zero_of_generalized_product
#print axioms GreenV8.LargeDivNoGo.riemannZeta_ne_zero_of_generalized_product
#check GreenV8.LargeDivNoGo.riemannZeta_ne_zero_of_inf_product
#print axioms GreenV8.LargeDivNoGo.riemannZeta_ne_zero_of_inf_product

-- 7. SmoothBSplineExactIBP (51 theorems)
#check GreenV8.BSplineIBP.bspline3_piecewise_eq
#print axioms GreenV8.BSplineIBP.bspline3_piecewise_eq
#check GreenV8.BSplineIBP.bspline3_d1_eq_zero_of_ge
#print axioms GreenV8.BSplineIBP.bspline3_d1_eq_zero_of_ge
#check GreenV8.BSplineIBP.bspline3_d2_eq_zero_of_ge
#print axioms GreenV8.BSplineIBP.bspline3_d2_eq_zero_of_ge
#check GreenV8.BSplineIBP.bspline3_d3_eq_zero_of_out
#print axioms GreenV8.BSplineIBP.bspline3_d3_eq_zero_of_out
#check GreenV8.BSplineIBP.bspline3_d1_continuous
#print axioms GreenV8.BSplineIBP.bspline3_d1_continuous
#check GreenV8.BSplineIBP.bspline3_d2_continuous
#print axioms GreenV8.BSplineIBP.bspline3_d2_continuous
#check GreenV8.BSplineIBP.bspline3_hasDerivAt
#print axioms GreenV8.BSplineIBP.bspline3_hasDerivAt
#check GreenV8.BSplineIBP.bspline3_d1_hasDerivAt
#print axioms GreenV8.BSplineIBP.bspline3_d1_hasDerivAt
#check GreenV8.BSplineIBP.bspline3_d2_hasDerivAt_of_non_int
#print axioms GreenV8.BSplineIBP.bspline3_d2_hasDerivAt_of_non_int
#check GreenV8.BSplineIBP.aStar_pos
#print axioms GreenV8.BSplineIBP.aStar_pos
#check GreenV8.BSplineIBP.analyticCw_pos
#print axioms GreenV8.BSplineIBP.analyticCw_pos
#check GreenV8.BSplineIBP.bsplineKnot_strictMono
#print axioms GreenV8.BSplineIBP.bsplineKnot_strictMono
#check GreenV8.BSplineIBP.bsplineKnot_zero
#print axioms GreenV8.BSplineIBP.bsplineKnot_zero
#check GreenV8.BSplineIBP.bsplineKnot_four
#print axioms GreenV8.BSplineIBP.bsplineKnot_four
#check GreenV8.BSplineIBP.bsplineKnot_in_A11
#print axioms GreenV8.BSplineIBP.bsplineKnot_in_A11
#check GreenV8.BSplineIBP.log_knot_div_two_delta
#print axioms GreenV8.BSplineIBP.log_knot_div_two_delta
#check GreenV8.BSplineIBP.phiD1_eq_zero_of_outside
#print axioms GreenV8.BSplineIBP.phiD1_eq_zero_of_outside
#check GreenV8.BSplineIBP.phiD2_eq_zero_of_outside
#print axioms GreenV8.BSplineIBP.phiD2_eq_zero_of_outside
#check GreenV8.BSplineIBP.phiD1_eq_zero_outside_A11
#print axioms GreenV8.BSplineIBP.phiD1_eq_zero_outside_A11
#check GreenV8.BSplineIBP.phiD2_eq_zero_outside_A11
#print axioms GreenV8.BSplineIBP.phiD2_eq_zero_outside_A11
#check GreenV8.BSplineIBP.Wsm_eq_zero_outside_A11
#print axioms GreenV8.BSplineIBP.Wsm_eq_zero_outside_A11
#check GreenV8.BSplineIBP.Wsm_eq_zero_outside_1_2
#print axioms GreenV8.BSplineIBP.Wsm_eq_zero_outside_1_2
#check GreenV8.BSplineIBP.phiD1_continuous
#print axioms GreenV8.BSplineIBP.phiD1_continuous
#check GreenV8.BSplineIBP.phiD2_continuous
#print axioms GreenV8.BSplineIBP.phiD2_continuous
#check GreenV8.BSplineIBP.Wsm_continuous
#print axioms GreenV8.BSplineIBP.Wsm_continuous
#check GreenV8.BSplineIBP.phiSmoothC_hasDerivAt
#print axioms GreenV8.BSplineIBP.phiSmoothC_hasDerivAt
#check GreenV8.BSplineIBP.phiD1_hasDerivAt
#print axioms GreenV8.BSplineIBP.phiD1_hasDerivAt
#check GreenV8.BSplineIBP.phiD2_hasDerivAt_on_knot_Ioo
#print axioms GreenV8.BSplineIBP.phiD2_hasDerivAt_on_knot_Ioo
#check GreenV8.BSplineIBP.bspline3_d3_on_Ioo
#print axioms GreenV8.BSplineIBP.bspline3_d3_on_Ioo
#check GreenV8.BSplineIBP.phiD3Reg_hasDerivAt_on_knot_Ioo
#print axioms GreenV8.BSplineIBP.phiD3Reg_hasDerivAt_on_knot_Ioo
#check GreenV8.BSplineIBP.phiD3Seg_continuousOn
#print axioms GreenV8.BSplineIBP.phiD3Seg_continuousOn
#check GreenV8.BSplineIBP.wD2Seg_continuousOn
#print axioms GreenV8.BSplineIBP.wD2Seg_continuousOn
#check GreenV8.BSplineIBP.phiD3Seg_eq_phiD3Reg_on_Ioo
#print axioms GreenV8.BSplineIBP.phiD3Seg_eq_phiD3Reg_on_Ioo
#check GreenV8.BSplineIBP.wD2Seg_eq_wD2Reg_on_Ioo
#print axioms GreenV8.BSplineIBP.wD2Seg_eq_wD2Reg_on_Ioo
#check GreenV8.BSplineIBP.phiD1_integral_zero
#print axioms GreenV8.BSplineIBP.phiD1_integral_zero
#check GreenV8.BSplineIBP.phiD2_integral_zero
#print axioms GreenV8.BSplineIBP.phiD2_integral_zero
#check GreenV8.BSplineIBP.phiD2_first_moment_zero
#print axioms GreenV8.BSplineIBP.phiD2_first_moment_zero
#check GreenV8.BSplineIBP.KHDeriv_eq_sum_moebius_kDeriv
#print axioms GreenV8.BSplineIBP.KHDeriv_eq_sum_moebius_kDeriv
#check GreenV8.BSplineIBP.BwC_eq_sum_moebius_channel
#print axioms GreenV8.BSplineIBP.BwC_eq_sum_moebius_channel
#check GreenV8.BSplineIBP.BwC_eq_sum_moebius_deriv_phi
#print axioms GreenV8.BSplineIBP.BwC_eq_sum_moebius_deriv_phi
#check GreenV8.BSplineIBP.BwC_div_X_eq_prodTW
#print axioms GreenV8.BSplineIBP.BwC_div_X_eq_prodTW
#check GreenV8.BSplineIBP.channel_integral_eq_stieltjes_bspline
#print axioms GreenV8.BSplineIBP.channel_integral_eq_stieltjes_bspline
#check GreenV8.BSplineIBP.tv_wSmoothC_d1_le
#print axioms GreenV8.BSplineIBP.tv_wSmoothC_d1_le
#check GreenV8.BSplineIBP.abs_channel_integral_bspline_le_sq
#print axioms GreenV8.BSplineIBP.abs_channel_integral_bspline_le_sq
#check GreenV8.BSplineIBP.small_divisor_bspline_closure_5_6
#print axioms GreenV8.BSplineIBP.small_divisor_bspline_closure_5_6
#check GreenV8.BSplineIBP.bspline_fourier_cubic_decay
#print axioms GreenV8.BSplineIBP.bspline_fourier_cubic_decay
#check GreenV8.BSplineIBP.abs_channel_integral_poisson_le
#print axioms GreenV8.BSplineIBP.abs_channel_integral_poisson_le
#check GreenV8.BSplineIBP.laplace_bspline3_eq
#print axioms GreenV8.BSplineIBP.laplace_bspline3_eq
#check GreenV8.BSplineIBP.mellin_Wsm_eq_mellinFactorM4
#print axioms GreenV8.BSplineIBP.mellin_Wsm_eq_mellinFactorM4
#check GreenV8.BSplineIBP.mellin_BwC_product_identity
#print axioms GreenV8.BSplineIBP.mellin_BwC_product_identity
#check GreenV8.BSplineIBP.Ew_eq_W_div_s
#print axioms GreenV8.BSplineIBP.Ew_eq_W_div_s

-- 8. SmoothLandauClosure (10 theorems)
#check GreenV8.SmoothLandau.mellinWOf_differentiable
#print axioms GreenV8.SmoothLandau.mellinWOf_differentiable
#check GreenV8.SmoothLandau.smoothQ_differentiableAt
#print axioms GreenV8.SmoothLandau.smoothQ_differentiableAt
#check GreenV8.SmoothLandau.prodTW_exp_aestronglyMeasurable
#print axioms GreenV8.SmoothLandau.prodTW_exp_aestronglyMeasurable
#check GreenV8.SmoothLandau.prodTW_abs_le
#print axioms GreenV8.SmoothLandau.prodTW_abs_le
#check GreenV8.SmoothLandau.laplaceC_prodTW_eq_mellin
#print axioms GreenV8.SmoothLandau.laplaceC_prodTW_eq_mellin
#check GreenV8.SmoothLandau.prodTW_laplace_integrableOn
#print axioms GreenV8.SmoothLandau.prodTW_laplace_integrableOn
#check GreenV8.SmoothLandau.laplaceC_eq_smoothQ_of_re_pos
#print axioms GreenV8.SmoothLandau.laplaceC_eq_smoothQ_of_re_pos
#check GreenV8.SmoothLandau.product_identity_of_smooth_producer
#print axioms GreenV8.SmoothLandau.product_identity_of_smooth_producer
#check GreenV8.SmoothLandau.riemannHypothesis_of_smooth_producer
#print axioms GreenV8.SmoothLandau.riemannHypothesis_of_smooth_producer
#check GreenV8.SmoothLandau.riemannHypothesis_of_bspline_producer
#print axioms GreenV8.SmoothLandau.riemannHypothesis_of_bspline_producer

-- 9. InfiniteConvolutionRealized (52 theorems)
#check GreenV8.InfConvReal.boxDensity_nonneg
#print axioms GreenV8.InfConvReal.boxDensity_nonneg
#check GreenV8.InfConvReal.boxDensity_even
#print axioms GreenV8.InfConvReal.boxDensity_even
#check GreenV8.InfConvReal.boxDensity_le
#print axioms GreenV8.InfConvReal.boxDensity_le
#check GreenV8.InfConvReal.boxDensity_eq_zero_of_gt
#print axioms GreenV8.InfConvReal.boxDensity_eq_zero_of_gt
#check GreenV8.InfConvReal.boxDensity_measurable
#print axioms GreenV8.InfConvReal.boxDensity_measurable
#check GreenV8.InfConvReal.convBox_eq_shift
#print axioms GreenV8.InfConvReal.convBox_eq_shift
#check GreenV8.InfConvReal.convBox_eq_add
#print axioms GreenV8.InfConvReal.convBox_eq_add
#check GreenV8.InfConvReal.convBox_nonneg
#print axioms GreenV8.InfConvReal.convBox_nonneg
#check GreenV8.InfConvReal.convBox_even
#print axioms GreenV8.InfConvReal.convBox_even
#check GreenV8.InfConvReal.convBox_support
#print axioms GreenV8.InfConvReal.convBox_support
#check GreenV8.InfConvReal.convBox_abs_le
#print axioms GreenV8.InfConvReal.convBox_abs_le
#check GreenV8.InfConvReal.convBox_continuous_of_bounded
#print axioms GreenV8.InfConvReal.convBox_continuous_of_bounded
#check GreenV8.InfConvReal.convBox_hasDerivAt_of_continuous
#print axioms GreenV8.InfConvReal.convBox_hasDerivAt_of_continuous
#check GreenV8.InfConvReal.diffBox_abs_le
#print axioms GreenV8.InfConvReal.diffBox_abs_le
#check GreenV8.InfConvReal.diffBox_hasDerivAt
#print axioms GreenV8.InfConvReal.diffBox_hasDerivAt
#check GreenV8.InfConvReal.convBox_hasDerivAt_of_hasDerivAt
#print axioms GreenV8.InfConvReal.convBox_hasDerivAt_of_hasDerivAt
#check GreenV8.InfConvReal.convBox_comm
#print axioms GreenV8.InfConvReal.convBox_comm
#check GreenV8.InfConvReal.convBox_diffBox_comm_of_cont
#print axioms GreenV8.InfConvReal.convBox_diffBox_comm_of_cont
#check GreenV8.InfConvReal.convBox_sub_self_abs_le
#print axioms GreenV8.InfConvReal.convBox_sub_self_abs_le
#check GreenV8.InfConvReal.laplace_convBox
#print axioms GreenV8.InfConvReal.laplace_convBox
#check GreenV8.InfConvReal.psiSuffix_nonneg
#print axioms GreenV8.InfConvReal.psiSuffix_nonneg
#check GreenV8.InfConvReal.psiSuffix_even
#print axioms GreenV8.InfConvReal.psiSuffix_even
#check GreenV8.InfConvReal.psiSuffix_support
#print axioms GreenV8.InfConvReal.psiSuffix_support
#check GreenV8.InfConvReal.psiSuffix_support_ell
#print axioms GreenV8.InfConvReal.psiSuffix_support_ell
#check GreenV8.InfConvReal.psiSuffix_measurable_and_bound
#print axioms GreenV8.InfConvReal.psiSuffix_measurable_and_bound
#check GreenV8.InfConvReal.psiSuffix_continuous
#print axioms GreenV8.InfConvReal.psiSuffix_continuous
#check GreenV8.InfConvReal.psiSuffixDeriv_continuous
#print axioms GreenV8.InfConvReal.psiSuffixDeriv_continuous
#check GreenV8.InfConvReal.psiSuffixDeriv_hasDerivAt
#print axioms GreenV8.InfConvReal.psiSuffixDeriv_hasDerivAt
#check GreenV8.InfConvReal.psiSuffixDeriv_abs_le
#print axioms GreenV8.InfConvReal.psiSuffixDeriv_abs_le
#check GreenV8.InfConvReal.boxDensity_integral_eq_one
#print axioms GreenV8.InfConvReal.boxDensity_integral_eq_one
#check GreenV8.InfConvReal.convBox_integral_eq
#print axioms GreenV8.InfConvReal.convBox_integral_eq
#check GreenV8.InfConvReal.psiSuffix_integral_eq_one
#print axioms GreenV8.InfConvReal.psiSuffix_integral_eq_one
#check GreenV8.InfConvReal.psiSuffix_integrable
#print axioms GreenV8.InfConvReal.psiSuffix_integrable
#check GreenV8.InfConvReal.psiSuffix_abs_le_head
#print axioms GreenV8.InfConvReal.psiSuffix_abs_le_head
#check GreenV8.InfConvReal.psiSuffixDeriv_abs_le_sharp
#print axioms GreenV8.InfConvReal.psiSuffixDeriv_abs_le_sharp
#check GreenV8.InfConvReal.gevreyM_pos
#print axioms GreenV8.InfConvReal.gevreyM_pos
#check GreenV8.InfConvReal.psiSuffixDeriv_abs_le_gevreyM
#print axioms GreenV8.InfConvReal.psiSuffixDeriv_abs_le_gevreyM
#check GreenV8.InfConvReal.psiSuffix_succ_eq_convBox
#print axioms GreenV8.InfConvReal.psiSuffix_succ_eq_convBox
#check GreenV8.InfConvReal.psiSuffixDeriv_succ_eq_convBox
#print axioms GreenV8.InfConvReal.psiSuffixDeriv_succ_eq_convBox
#check GreenV8.InfConvReal.psiSuffixDeriv_step_abs_le
#print axioms GreenV8.InfConvReal.psiSuffixDeriv_step_abs_le
#check GreenV8.InfConvReal.psiSuffixDeriv_tendstoUniformly
#print axioms GreenV8.InfConvReal.psiSuffixDeriv_tendstoUniformly
#check GreenV8.InfConvReal.psiInfDeriv_continuous
#print axioms GreenV8.InfConvReal.psiInfDeriv_continuous
#check GreenV8.InfConvReal.psiInfDeriv_hasDerivAt
#print axioms GreenV8.InfConvReal.psiInfDeriv_hasDerivAt
#check GreenV8.InfConvReal.psiInfDeriv_eq_iteratedDeriv
#print axioms GreenV8.InfConvReal.psiInfDeriv_eq_iteratedDeriv
#check GreenV8.InfConvReal.psiInf_contDiff_top
#print axioms GreenV8.InfConvReal.psiInf_contDiff_top
#check GreenV8.InfConvReal.psiInf_nonneg
#print axioms GreenV8.InfConvReal.psiInf_nonneg
#check GreenV8.InfConvReal.psiInf_even
#print axioms GreenV8.InfConvReal.psiInf_even
#check GreenV8.InfConvReal.psiInf_support
#print axioms GreenV8.InfConvReal.psiInf_support
#check GreenV8.InfConvReal.psiInf_gevrey2_bound
#print axioms GreenV8.InfConvReal.psiInf_gevrey2_bound
#check GreenV8.InfConvReal.laplace_psiSuffix_eq
#print axioms GreenV8.InfConvReal.laplace_psiSuffix_eq
#check GreenV8.InfConvReal.laplace_psiInf_eq_GInf
#print axioms GreenV8.InfConvReal.laplace_psiInf_eq_GInf
#check GreenV8.InfConvReal.psiInf_integral_eq_one
#print axioms GreenV8.InfConvReal.psiInf_integral_eq_one

open Lean in
run_cmd do
  let e ← getEnv
  let isProj (n : Name) : Bool :=
    match n.components with
    | `GreenV8 :: _ => true
    | `GreenV7 :: _ => true
    | `GreenV6 :: _ => true
    | `GreenV5 :: _ => true
    | `RH :: _ => true
    | _ => false
  for (n, ci) in e.constants.toList do
    if n.components.head? == some `GreenV8 then
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter isProj}"
