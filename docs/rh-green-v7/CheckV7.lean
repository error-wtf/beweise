import CoupledKernelCurvature
import TruncatedMoebiusDivisorSeam
import PeriodicBernoulliPrimitive
import PrimeChannelAndGcdCorrelation
import SmoothTwoMomentProducer
import DirectThetaMoebiusInversion

/-!
# Revision 7 Axiom, Type, and Dependency Audit

Verifies that every public theorem in the six Revision 7 modules elaborates
cleanly, depends only on the standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), and emits its direct intra-project dependency graph (`DEPS`).
-/

-- 1. CoupledKernelCurvature
#check GreenV7.Curvature.kCore_eq_bernoulli2
#print axioms GreenV7.Curvature.kCore_eq_bernoulli2
#check GreenV7.Curvature.gCore_eq_neg_half_bernoulli2
#print axioms GreenV7.Curvature.gCore_eq_neg_half_bernoulli2
#check GreenV7.Curvature.kCore_eq_bernoulli2Frac
#print axioms GreenV7.Curvature.kCore_eq_bernoulli2Frac
#check GreenV7.Curvature.KH_eq_coupledKernel
#print axioms GreenV7.Curvature.KH_eq_coupledKernel
#check GreenV7.Curvature.kCore_periodic
#print axioms GreenV7.Curvature.kCore_periodic
#check GreenV7.Curvature.kCore_add_int
#print axioms GreenV7.Curvature.kCore_add_int
#check GreenV7.Curvature.kCore_even
#print axioms GreenV7.Curvature.kCore_even
#check GreenV7.Curvature.kCore_bounds
#print axioms GreenV7.Curvature.kCore_bounds
#check GreenV7.Curvature.kDeriv_eq_kDerivLeft_of_not_int
#print axioms GreenV7.Curvature.kDeriv_eq_kDerivLeft_of_not_int
#check GreenV7.Curvature.kDeriv_jump_at_int
#print axioms GreenV7.Curvature.kDeriv_jump_at_int
#check GreenV7.Curvature.kCore_continuous
#print axioms GreenV7.Curvature.kCore_continuous
#check GreenV7.Curvature.kCore_hasDerivAt_of_not_int
#print axioms GreenV7.Curvature.kCore_hasDerivAt_of_not_int
#check GreenV7.Curvature.mul_kCore_eq_pos_parts
#print axioms GreenV7.Curvature.mul_kCore_eq_pos_parts
#check GreenV7.Curvature.KH_eq_pos_parts
#print axioms GreenV7.Curvature.KH_eq_pos_parts
#check GreenV7.Curvature.KH_hasDerivAt_of_non_int
#print axioms GreenV7.Curvature.KH_hasDerivAt_of_non_int
#check GreenV7.Curvature.KHDeriv_hasDerivAt_of_non_int
#print axioms GreenV7.Curvature.KHDeriv_hasDerivAt_of_non_int
#check GreenV7.Curvature.KHDeriv_jump_at_nat
#print axioms GreenV7.Curvature.KHDeriv_jump_at_nat
#check GreenV7.Curvature.KH_continuous
#print axioms GreenV7.Curvature.KH_continuous
#check GreenV7.Curvature.KHDeriv_eq_left_of_non_int
#print axioms GreenV7.Curvature.KHDeriv_eq_left_of_non_int
#check GreenV7.Curvature.KHDeriv_seam_eq
#print axioms GreenV7.Curvature.KHDeriv_seam_eq

-- 2. TruncatedMoebiusDivisorSeam
#check GreenV7.A11Seam.elem_order_and_geom
#print axioms GreenV7.A11Seam.elem_order_and_geom
#check GreenV7.A11Seam.cH_seam_eq_neg_moebius
#print axioms GreenV7.A11Seam.cH_seam_eq_neg_moebius
#check GreenV7.A11Seam.cH_three_regimes
#print axioms GreenV7.A11Seam.cH_three_regimes
#check GreenV7.A11Seam.a11_index_in_seam
#print axioms GreenV7.A11Seam.a11_index_in_seam
#check GreenV7.A11Seam.elemW_haar_moment_zero
#print axioms GreenV7.A11Seam.elemW_haar_moment_zero
#check GreenV7.A11Seam.a11_background_curvature_cancel
#print axioms GreenV7.A11Seam.a11_background_curvature_cancel
#check GreenV7.A11Seam.elemT_eq_neg_jump_sum
#print axioms GreenV7.A11Seam.elemT_eq_neg_jump_sum
#check GreenV7.A11Seam.jump_sum_eq_boundary_integral
#print axioms GreenV7.A11Seam.jump_sum_eq_boundary_integral
#check GreenV7.A11Seam.elemT_eq_deriv_boundary_integral
#print axioms GreenV7.A11Seam.elemT_eq_deriv_boundary_integral
#check GreenV7.A11Seam.integral_KHDeriv_div_sq
#print axioms GreenV7.A11Seam.integral_KHDeriv_div_sq
#check GreenV7.A11Seam.elemT_eq_potential_boundary_integral
#print axioms GreenV7.A11Seam.elemT_eq_potential_boundary_integral
#check GreenV7.A11Seam.elemT_sub_floor_abs_le
#print axioms GreenV7.A11Seam.elemT_sub_floor_abs_le

-- 3. PeriodicBernoulliPrimitive
#check GreenV7.CenteredRem.primP_periodic
#print axioms GreenV7.CenteredRem.primP_periodic
#check GreenV7.CenteredRem.primP_int
#print axioms GreenV7.CenteredRem.primP_int
#check GreenV7.CenteredRem.abs_primP_le_1_48
#print axioms GreenV7.CenteredRem.abs_primP_le_1_48
#check GreenV7.CenteredRem.primP_hasDerivAt
#print axioms GreenV7.CenteredRem.primP_hasDerivAt
#check GreenV7.CenteredRem.primP_continuous
#print axioms GreenV7.CenteredRem.primP_continuous
#check GreenV7.CenteredRem.QH_hasDerivAt
#print axioms GreenV7.CenteredRem.QH_hasDerivAt
#check GreenV7.CenteredRem.abs_QH_le
#print axioms GreenV7.CenteredRem.abs_QH_le
#check GreenV7.CenteredRem.centered_coupled_rem_bound
#print axioms GreenV7.CenteredRem.centered_coupled_rem_bound
#check GreenV7.CenteredRem.short_boundary_single_le
#print axioms GreenV7.CenteredRem.short_boundary_single_le

-- 4. PrimeChannelAndGcdCorrelation
#check GreenV7.Channels.dyadic_kCore_identity
#print axioms GreenV7.Channels.dyadic_kCore_identity
#check GreenV7.Channels.dyadic_pair_identity
#print axioms GreenV7.Channels.dyadic_pair_identity
#check GreenV7.Channels.KH_dyadic_decomposition
#print axioms GreenV7.Channels.KH_dyadic_decomposition
#check GreenV7.Channels.Dp_eq_quadratic
#print axioms GreenV7.Channels.Dp_eq_quadratic
#check GreenV7.Channels.Dp_nonpos
#print axioms GreenV7.Channels.Dp_nonpos
#check GreenV7.Channels.primeOp_comm
#print axioms GreenV7.Channels.primeOp_comm
#check GreenV7.Channels.multiPrimeOp_list_eq
#print axioms GreenV7.Channels.multiPrimeOp_list_eq
#check GreenV7.Channels.raabe_sawtooth
#print axioms GreenV7.Channels.raabe_sawtooth
#check GreenV7.Channels.raabe_bernoulli2
#print axioms GreenV7.Channels.raabe_bernoulli2
#check GreenV7.Channels.gcd_corr_deriv
#print axioms GreenV7.Channels.gcd_corr_deriv
#check GreenV7.Channels.gcd_corr_centered
#print axioms GreenV7.Channels.gcd_corr_centered
#check GreenV7.Channels.sum_divisors_jordanJ2
#print axioms GreenV7.Channels.sum_divisors_jordanJ2
#check GreenV7.Channels.gcd_gram_factorization
#print axioms GreenV7.Channels.gcd_gram_factorization
#check GreenV7.Channels.gcd_quadratic_upper
#print axioms GreenV7.Channels.gcd_quadratic_upper
#check GreenV7.Channels.gcd_quadratic_lower_single_terms
#print axioms GreenV7.Channels.gcd_quadratic_lower_single_terms
#check GreenV7.Channels.non_localization_lower_bound
#print axioms GreenV7.Channels.non_localization_lower_bound

-- 5. SmoothTwoMomentProducer
#check GreenV7.SmoothProducer.ell_pos
#print axioms GreenV7.SmoothProducer.ell_pos
#check GreenV7.SmoothProducer.delta_pos
#print axioms GreenV7.SmoothProducer.delta_pos
#check GreenV7.SmoothProducer.support_strictly_inside_A11
#print axioms GreenV7.SmoothProducer.support_strictly_inside_A11
#check GreenV7.SmoothProducer.bspline3_even
#print axioms GreenV7.SmoothProducer.bspline3_even
#check GreenV7.SmoothProducer.bspline3_nonneg
#print axioms GreenV7.SmoothProducer.bspline3_nonneg
#check GreenV7.SmoothProducer.bspline3_eq_zero_of_gt_two
#print axioms GreenV7.SmoothProducer.bspline3_eq_zero_of_gt_two
#check GreenV7.SmoothProducer.psiDelta_even
#print axioms GreenV7.SmoothProducer.psiDelta_even
#check GreenV7.SmoothProducer.psiDelta_nonneg
#print axioms GreenV7.SmoothProducer.psiDelta_nonneg
#check GreenV7.SmoothProducer.psiDelta_support
#print axioms GreenV7.SmoothProducer.psiDelta_support
#check GreenV7.SmoothProducer.bspline3_continuous
#print axioms GreenV7.SmoothProducer.bspline3_continuous
#check GreenV7.SmoothProducer.integral_bspline3_eq_one
#print axioms GreenV7.SmoothProducer.integral_bspline3_eq_one
#check GreenV7.SmoothProducer.mellinW_ne_zero
#print axioms GreenV7.SmoothProducer.mellinW_ne_zero
#check GreenV7.SmoothProducer.vanishing_moments_of_compact_support
#print axioms GreenV7.SmoothProducer.vanishing_moments_of_compact_support
#check GreenV7.SmoothProducer.Bw_abs_le_of_local_L2
#print axioms GreenV7.SmoothProducer.Bw_abs_le_of_local_L2
#check GreenV7.SmoothProducer.KHDeriv_seam_abs_le_of_mertens
#print axioms GreenV7.SmoothProducer.KHDeriv_seam_abs_le_of_mertens

-- 6. DirectThetaMoebiusInversion
#check GreenV7.ThetaInversion.rpow_mul_hGen_shift
#print axioms GreenV7.ThetaInversion.rpow_mul_hGen_shift
#check GreenV7.ThetaInversion.abs_hGen_le
#print axioms GreenV7.ThetaInversion.abs_hGen_le
#check GreenV7.ThetaInversion.hGen_shift_summable
#print axioms GreenV7.ThetaInversion.hGen_shift_summable
#check GreenV7.ThetaInversion.thetaR_eq_tsum_hGen
#print axioms GreenV7.ThetaInversion.thetaR_eq_tsum_hGen
#check GreenV7.ThetaInversion.moebius_theta_double_summable
#print axioms GreenV7.ThetaInversion.moebius_theta_double_summable
#check GreenV7.ThetaInversion.hGen_eq_moebius_thetaR
#print axioms GreenV7.ThetaInversion.hGen_eq_moebius_thetaR
#check GreenV7.ThetaInversion.fourier_hGen_eq_gamma
#print axioms GreenV7.ThetaInversion.fourier_hGen_eq_gamma
#check GreenV7.ThetaInversion.fourier_hGen_ne_zero
#print axioms GreenV7.ThetaInversion.fourier_hGen_ne_zero
#check GreenV7.ThetaInversion.fourier_hFinite_eq
#print axioms GreenV7.ThetaInversion.fourier_hFinite_eq
#check GreenV7.ThetaInversion.fourier_rDefect_eq_rescaled
#print axioms GreenV7.ThetaInversion.fourier_rDefect_eq_rescaled
#check GreenV7.ThetaInversion.thetaR_fourier_ne_zero_of_defect_tendsto_zero
#print axioms GreenV7.ThetaInversion.thetaR_fourier_ne_zero_of_defect_tendsto_zero
#check GreenV7.ThetaInversion.negative_control_defect_const
#print axioms GreenV7.ThetaInversion.negative_control_defect_const
#check GreenV7.ThetaInversion.left_tail_hGen_bound
#print axioms GreenV7.ThetaInversion.left_tail_hGen_bound

open Lean in
run_cmd do
  let e ← getEnv
  let isProj (n : Name) : Bool :=
    match n.components with
    | `GreenV7 :: _ => true
    | `GreenV6 :: _ => true
    | `GreenV5 :: _ => true
    | _ => false
  for (n, ci) in e.constants.toList do
    if n.components.head? == some `GreenV7 then
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter isProj}"
