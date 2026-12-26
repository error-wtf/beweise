import MultiplicativeCountermodel
import HankelMoments
import HankelCountermodel

/-!
# CheckV9 — Audit check of all 78 public Revision 9 theorems + project-level `DEPS`

Run via `lean --root=docs/rh-green-v9 -DwarningAsError=true docs/rh-green-v9/CheckV9.lean > docs/rh-green-v9/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` emits `DEPS` for every
`GreenV9.*` declaration to audit anti-circularity.
-/

-- MultiplicativeCountermodel (31 public theorems)
#check GreenV9.MultCounter.muSq_apply
#print axioms GreenV9.MultCounter.muSq_apply
#check GreenV9.MultCounter.muSq_eq_zero_or_one
#print axioms GreenV9.MultCounter.muSq_eq_zero_or_one
#check GreenV9.MultCounter.muSq_eq_one_iff
#print axioms GreenV9.MultCounter.muSq_eq_one_iff
#check GreenV9.MultCounter.muSq_eq_zero_iff
#print axioms GreenV9.MultCounter.muSq_eq_zero_iff
#check GreenV9.MultCounter.muSq_isMultiplicative
#print axioms GreenV9.MultCounter.muSq_isMultiplicative
#check GreenV9.MultCounter.lambdaP_apply_ne_zero
#print axioms GreenV9.MultCounter.lambdaP_apply_ne_zero
#check GreenV9.MultCounter.lambdaP_isMultiplicative
#print axioms GreenV9.MultCounter.lambdaP_isMultiplicative
#check GreenV9.MultCounter.lambdaP_eq_zero_of_not_squarefree
#print axioms GreenV9.MultCounter.lambdaP_eq_zero_of_not_squarefree
#check GreenV9.MultCounter.lambdaP_mem_neg_one_zero_one
#print axioms GreenV9.MultCounter.lambdaP_mem_neg_one_zero_one
#check GreenV9.MultCounter.lambdaP_abs_le_one
#print axioms GreenV9.MultCounter.lambdaP_abs_le_one
#check GreenV9.MultCounter.lambdaP_prime_mem
#print axioms GreenV9.MultCounter.lambdaP_prime_mem
#check GreenV9.MultCounter.lambdaP_prime_not_mem
#print axioms GreenV9.MultCounter.lambdaP_prime_not_mem
#check GreenV9.MultCounter.lambdaP_eq_moebius_of_primeFactors_subset
#print axioms GreenV9.MultCounter.lambdaP_eq_moebius_of_primeFactors_subset
#check GreenV9.MultCounter.hP_isMultiplicative
#print axioms GreenV9.MultCounter.hP_isMultiplicative
#check GreenV9.MultCounter.hP_prime_pow_mem
#print axioms GreenV9.MultCounter.hP_prime_pow_mem
#check GreenV9.MultCounter.hP_prime_pow_not_mem
#print axioms GreenV9.MultCounter.hP_prime_pow_not_mem
#check GreenV9.MultCounter.lambdaP_eq_muSq_mul_hP
#print axioms GreenV9.MultCounter.lambdaP_eq_muSq_mul_hP
#check GreenV9.MultCounter.muSq_eq_sum_moebius_sq_dvd
#print axioms GreenV9.MultCounter.muSq_eq_sum_moebius_sq_dvd
#check GreenV9.MultCounter.moebius_div_sq_tsum
#print axioms GreenV9.MultCounter.moebius_div_sq_tsum
#check GreenV9.MultCounter.tail_inv_sq_le
#print axioms GreenV9.MultCounter.tail_inv_sq_le
#check GreenV9.MultCounter.sqfree_sum_bound
#print axioms GreenV9.MultCounter.sqfree_sum_bound
#check GreenV9.MultCounter.cP_pos
#print axioms GreenV9.MultCounter.cP_pos
#check GreenV9.MultCounter.cP_le_one
#print axioms GreenV9.MultCounter.cP_le_one
#check GreenV9.MultCounter.BP_pos
#print axioms GreenV9.MultCounter.BP_pos
#check GreenV9.MultCounter.tsum_mul_on_primes
#print axioms GreenV9.MultCounter.tsum_mul_on_primes
#check GreenV9.MultCounter.hP_series_eval
#print axioms GreenV9.MultCounter.hP_series_eval
#check GreenV9.MultCounter.lambdaP_sum_bound
#print axioms GreenV9.MultCounter.lambdaP_sum_bound
#check GreenV9.MultCounter.P_dyn_prime
#print axioms GreenV9.MultCounter.P_dyn_prime
#check GreenV9.MultCounter.lambdaP_dyn_eq_moebius_of_ge
#print axioms GreenV9.MultCounter.lambdaP_dyn_eq_moebius_of_ge
#check GreenV9.MultCounter.cP_dyn_lower
#print axioms GreenV9.MultCounter.cP_dyn_lower
#check GreenV9.MultCounter.BP_dyn_upper
#print axioms GreenV9.MultCounter.BP_dyn_upper

-- HankelMoments (28 public theorems)
#check GreenV9.HankelMoments.aStarInf_eq_aStar
#print axioms GreenV9.HankelMoments.aStarInf_eq_aStar
#check GreenV9.HankelMoments.bStarInf_eq_knot4
#print axioms GreenV9.HankelMoments.bStarInf_eq_knot4
#check GreenV9.HankelMoments.aStarInf_pos
#print axioms GreenV9.HankelMoments.aStarInf_pos
#check GreenV9.HankelMoments.bStarInf_pos
#print axioms GreenV9.HankelMoments.bStarInf_pos
#check GreenV9.HankelMoments.aStarInf_lt_bStarInf
#print axioms GreenV9.HankelMoments.aStarInf_lt_bStarInf
#check GreenV9.HankelMoments.bStarInf_lt_two
#print axioms GreenV9.HankelMoments.bStarInf_lt_two
#check GreenV9.HankelMoments.one_lt_aStarInf
#print axioms GreenV9.HankelMoments.one_lt_aStarInf
#check GreenV9.HankelMoments.hankelLimit_pos
#print axioms GreenV9.HankelMoments.hankelLimit_pos
#check GreenV9.HankelMoments.realZeta_summable
#print axioms GreenV9.HankelMoments.realZeta_summable
#check GreenV9.HankelMoments.realZeta_eq_riemannZeta_re
#print axioms GreenV9.HankelMoments.realZeta_eq_riemannZeta_re
#check GreenV9.HankelMoments.tendsto_real_zeta_sub_inv
#print axioms GreenV9.HankelMoments.tendsto_real_zeta_sub_inv
#check GreenV9.HankelMoments.SOf_eq_zero_of_le_zero
#print axioms GreenV9.HankelMoments.SOf_eq_zero_of_le_zero
#check GreenV9.HankelMoments.SOf_eq_zero_of_ge_bStar
#print axioms GreenV9.HankelMoments.SOf_eq_zero_of_ge_bStar
#check GreenV9.HankelMoments.SOf_eq_sum_pos
#print axioms GreenV9.HankelMoments.SOf_eq_sum_pos
#check GreenV9.HankelMoments.mellin_SOf_eq_pos
#print axioms GreenV9.HankelMoments.mellin_SOf_eq_pos
#check GreenV9.HankelMoments.moment0_SOf_eq_neg_one
#print axioms GreenV9.HankelMoments.moment0_SOf_eq_neg_one
#check GreenV9.HankelMoments.moment1_SOf_eq_neg_gamma_sub_log_B
#print axioms GreenV9.HankelMoments.moment1_SOf_eq_neg_gamma_sub_log_B
#check GreenV9.HankelMoments.hankel_double_integral_eq
#print axioms GreenV9.HankelMoments.hankel_double_integral_eq
#check GreenV9.HankelMoments.vaughan_mu_eq_neg_Bf
#print axioms GreenV9.HankelMoments.vaughan_mu_eq_neg_Bf
#check GreenV9.HankelMoments.phiSmoothC_eq_phiOf
#print axioms GreenV9.HankelMoments.phiSmoothC_eq_phiOf
#check GreenV9.HankelMoments.bspline_psi_cont
#print axioms GreenV9.HankelMoments.bspline_psi_cont
#check GreenV9.HankelMoments.bspline_psi_even
#print axioms GreenV9.HankelMoments.bspline_psi_even
#check GreenV9.HankelMoments.bspline_psi_supp
#print axioms GreenV9.HankelMoments.bspline_psi_supp
#check GreenV9.HankelMoments.bspline_psi_int
#print axioms GreenV9.HankelMoments.bspline_psi_int
#check GreenV9.HankelMoments.SBspline_continuousOn_and_bound
#print axioms GreenV9.HankelMoments.SBspline_continuousOn_and_bound
#check GreenV9.HankelMoments.moment0_SBspline_eq_neg_one
#print axioms GreenV9.HankelMoments.moment0_SBspline_eq_neg_one
#check GreenV9.HankelMoments.moment1_SBspline_eq_neg_gamma_sub_log_B
#print axioms GreenV9.HankelMoments.moment1_SBspline_eq_neg_gamma_sub_log_B
#check GreenV9.HankelMoments.hankel_double_integral_SBspline
#print axioms GreenV9.HankelMoments.hankel_double_integral_SBspline

-- HankelCountermodel (19 public theorems)
#check GreenV9.HankelCounter.phiInf_eq_zero_outside
#print axioms GreenV9.HankelCounter.phiInf_eq_zero_outside
#check GreenV9.HankelCounter.phiInf_contDiff_top
#print axioms GreenV9.HankelCounter.phiInf_contDiff_top
#check GreenV9.HankelCounter.fInf_contDiff_top
#print axioms GreenV9.HankelCounter.fInf_contDiff_top
#check GreenV9.HankelCounter.fInf_iteratedDeriv_continuous
#print axioms GreenV9.HankelCounter.fInf_iteratedDeriv_continuous
#check GreenV9.HankelCounter.fInf_iteratedDeriv_hasDerivAt
#print axioms GreenV9.HankelCounter.fInf_iteratedDeriv_hasDerivAt
#check GreenV9.HankelCounter.fInf_iteratedDeriv_supp
#print axioms GreenV9.HankelCounter.fInf_iteratedDeriv_supp
#check GreenV9.HankelCounter.fInf_integral_zero
#print axioms GreenV9.HankelCounter.fInf_integral_zero
#check GreenV9.HankelCounter.fourier_decay_of_Ck_compact
#print axioms GreenV9.HankelCounter.fourier_decay_of_Ck_compact
#check GreenV9.HankelCounter.periodized_decay_of_smooth_zero_int
#print axioms GreenV9.HankelCounter.periodized_decay_of_smooth_zero_int
#check GreenV9.HankelCounter.SInf_C2_regularity
#print axioms GreenV9.HankelCounter.SInf_C2_regularity
#check GreenV9.HankelCounter.moment0_SInf_eq_neg_one
#print axioms GreenV9.HankelCounter.moment0_SInf_eq_neg_one
#check GreenV9.HankelCounter.moment1_SInf_eq_neg_gamma_sub_log_B
#print axioms GreenV9.HankelCounter.moment1_SInf_eq_neg_gamma_sub_log_B
#check GreenV9.HankelCounter.hankel_double_integral_SInf
#print axioms GreenV9.HankelCounter.hankel_double_integral_SInf
#check GreenV9.HankelCounter.abel_sum_eq_integral
#print axioms GreenV9.HankelCounter.abel_sum_eq_integral
#check GreenV9.HankelCounter.general_hankel_double_summation
#print axioms GreenV9.HankelCounter.general_hankel_double_summation
#check GreenV9.HankelCounter.hankel_VP_asymptotic
#print axioms GreenV9.HankelCounter.hankel_VP_asymptotic
#check GreenV9.HankelCounter.hankel_VP_dyn_lower_bound
#print axioms GreenV9.HankelCounter.hankel_VP_dyn_lower_bound
#check GreenV9.HankelCounter.hankel_VP_dyn_not_sqrt_plus_eps
#print axioms GreenV9.HankelCounter.hankel_VP_dyn_not_sqrt_plus_eps
#check GreenV9.HankelCounter.hankel_Vmu_le_mertens_sq
#print axioms GreenV9.HankelCounter.hankel_Vmu_le_mertens_sq

open Lean in
run_cmd do
  let e ← getEnv
  let isProj (n : Name) : Bool :=
    match n.components with
    | `GreenV9 :: _ => true
    | `GreenV8 :: _ => true
    | `GreenV7 :: _ => true
    | `GreenV6 :: _ => true
    | `GreenV5 :: _ => true
    | `RH :: _ => true
    | _ => false
  for (n, ci) in e.constants.toList do
    if n.components.head? == some `GreenV9 then
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter isProj}"
