import SmoothMellinFactorization
import SmallDivisorPowerClosure
import InfiniteConvolutionGevrey
import InfiniteMellinProduct
import ArithmeticPoissonAndLogClosure
import LargeDivisorNoGoAndBridge

/-!
# Revision 8 Axiom, Type, and Dependency Audit

Verifies that every public theorem in the six Revision 8 modules elaborates
cleanly, depends only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and emits its direct intra-project dependency graph (`DEPS`).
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
#check GreenV8.SmallDiv.abs_channel_integral_le_sq
#print axioms GreenV8.SmallDiv.abs_channel_integral_le_sq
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

open Lean in
run_cmd do
  let e ← getEnv
  let isProj (n : Name) : Bool :=
    match n.components with
    | `GreenV8 :: _ => true
    | `GreenV7 :: _ => true
    | `GreenV6 :: _ => true
    | `GreenV5 :: _ => true
    | _ => false
  for (n, ci) in e.constants.toList do
    if n.components.head? == some `GreenV8 then
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter isProj}"
