import RationalProductFormula
import RationalFamilyHeight
import ArithmeticTensorVolume
import RationalTwistedLattice
import ScalarGainCancellation

/-!
# CheckB1 — Audit check of all 89 public Revision 11 (B1) theorems, all GreenV11 constants & DEPS

Run via `lean --root=docs/rh-green-v11-b1 -DwarningAsError=true docs/rh-green-v11-b1/CheckB1.lean > docs/rh-green-v11-b1/lean.txt`.
Every public theorem is `#check`ed and `#print axioms`ed (must be a subset of
`[propext, Classical.choice, Quot.sound]`). The trailing `run_cmd` additionally runs
`Lean.collectAxioms` over EVERY `GreenV11.*` constant (including private theorems and defs)
and emits `DEPS` for anti-circularity verification against `GreenV5..V10`, `RH`, and `New.*`.
-/

-- RationalProductFormula (32 public theorems)
#check GreenV11.B1.ProductFormula.padicAbsRat_zero
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_zero
#check GreenV11.B1.ProductFormula.padicAbsRat_of_ne_zero
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_of_ne_zero
#check GreenV11.B1.ProductFormula.padicAbsRat_pos
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_pos
#check GreenV11.B1.ProductFormula.padicAbsRat_nonneg
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_nonneg
#check GreenV11.B1.ProductFormula.padicAbsRat_one
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_one
#check GreenV11.B1.ProductFormula.padicAbsRat_mul
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_mul
#check GreenV11.B1.ProductFormula.padicAbsRat_inv
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_inv
#check GreenV11.B1.ProductFormula.padicAbsRat_pow
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_pow
#check GreenV11.B1.ProductFormula.padicAbsRat_zpow
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_zpow
#check GreenV11.B1.ProductFormula.padicValRat_zpow_eq
#print axioms GreenV11.B1.ProductFormula.padicValRat_zpow_eq
#check GreenV11.B1.ProductFormula.padicAbsRat_prime_zpow
#print axioms GreenV11.B1.ProductFormula.padicAbsRat_prime_zpow
#check GreenV11.B1.ProductFormula.log_padicAbsRat_eq
#print axioms GreenV11.B1.ProductFormula.log_padicAbsRat_eq
#check GreenV11.B1.ProductFormula.log_nat_eq_sum_padicValNat
#print axioms GreenV11.B1.ProductFormula.log_nat_eq_sum_padicValNat
#check GreenV11.B1.ProductFormula.padicValRat_eq_num_sub_den
#print axioms GreenV11.B1.ProductFormula.padicValRat_eq_num_sub_den
#check GreenV11.B1.ProductFormula.log_abs_rat_eq_sum_padicValRat
#print axioms GreenV11.B1.ProductFormula.log_abs_rat_eq_sum_padicValRat
#check GreenV11.B1.ProductFormula.mem_primeFinset
#print axioms GreenV11.B1.ProductFormula.mem_primeFinset
#check GreenV11.B1.ProductFormula.finite_support_padicValRat
#print axioms GreenV11.B1.ProductFormula.finite_support_padicValRat
#check GreenV11.B1.ProductFormula.log_abs_rat_eq_finsum_padicValRat
#print axioms GreenV11.B1.ProductFormula.log_abs_rat_eq_finsum_padicValRat
#check GreenV11.B1.ProductFormula.rational_product_formula_finset
#print axioms GreenV11.B1.ProductFormula.rational_product_formula_finset
#check GreenV11.B1.ProductFormula.rational_product_formula_finsum
#print axioms GreenV11.B1.ProductFormula.rational_product_formula_finsum
#check GreenV11.B1.ProductFormula.isPIntegral_zero
#print axioms GreenV11.B1.ProductFormula.isPIntegral_zero
#check GreenV11.B1.ProductFormula.isPIntegral_one
#print axioms GreenV11.B1.ProductFormula.isPIntegral_one
#check GreenV11.B1.ProductFormula.isPIntegral_natCast
#print axioms GreenV11.B1.ProductFormula.isPIntegral_natCast
#check GreenV11.B1.ProductFormula.isPIntegral_intCast
#print axioms GreenV11.B1.ProductFormula.isPIntegral_intCast
#check GreenV11.B1.ProductFormula.IsPIntegral.neg
#print axioms GreenV11.B1.ProductFormula.IsPIntegral.neg
#check GreenV11.B1.ProductFormula.IsPIntegral.add
#print axioms GreenV11.B1.ProductFormula.IsPIntegral.add
#check GreenV11.B1.ProductFormula.IsPIntegral.sub
#print axioms GreenV11.B1.ProductFormula.IsPIntegral.sub
#check GreenV11.B1.ProductFormula.IsPIntegral.mul
#print axioms GreenV11.B1.ProductFormula.IsPIntegral.mul
#check GreenV11.B1.ProductFormula.isPIntegral_sum
#print axioms GreenV11.B1.ProductFormula.isPIntegral_sum
#check GreenV11.B1.ProductFormula.isPIntegral_prod
#print axioms GreenV11.B1.ProductFormula.isPIntegral_prod
#check GreenV11.B1.ProductFormula.isPIntegral_det
#print axioms GreenV11.B1.ProductFormula.isPIntegral_det
#check GreenV11.B1.ProductFormula.padicValRat_det_nonneg_of_isPIntegral
#print axioms GreenV11.B1.ProductFormula.padicValRat_det_nonneg_of_isPIntegral

-- RationalFamilyHeight (19 public theorems)
#check GreenV11.B1.FamilyHeight.HeightLe.mono
#print axioms GreenV11.B1.FamilyHeight.HeightLe.mono
#check GreenV11.B1.FamilyHeight.heightLe_one
#print axioms GreenV11.B1.FamilyHeight.heightLe_one
#check GreenV11.B1.FamilyHeight.HeightLe.mul
#print axioms GreenV11.B1.FamilyHeight.HeightLe.mul
#check GreenV11.B1.FamilyHeight.heightLe_prod
#print axioms GreenV11.B1.FamilyHeight.heightLe_prod
#check GreenV11.B1.FamilyHeight.HeightLe.pow
#print axioms GreenV11.B1.FamilyHeight.HeightLe.pow
#check GreenV11.B1.FamilyHeight.optMultiplier_eq_prod
#print axioms GreenV11.B1.FamilyHeight.optMultiplier_eq_prod
#check GreenV11.B1.FamilyHeight.optMultiplier_ne_zero
#print axioms GreenV11.B1.FamilyHeight.optMultiplier_ne_zero
#check GreenV11.B1.FamilyHeight.padicValRat_optMultiplier
#print axioms GreenV11.B1.FamilyHeight.padicValRat_optMultiplier
#check GreenV11.B1.FamilyHeight.padicAbsRat_optMultiplier_mul_eq_one
#print axioms GreenV11.B1.FamilyHeight.padicAbsRat_optMultiplier_mul_eq_one
#check GreenV11.B1.FamilyHeight.log_abs_optMultiplier_eq_familyHeight
#print axioms GreenV11.B1.FamilyHeight.log_abs_optMultiplier_eq_familyHeight
#check GreenV11.B1.FamilyHeight.heightLe_iff_familyHeight_le
#print axioms GreenV11.B1.FamilyHeight.heightLe_iff_familyHeight_le
#check GreenV11.B1.FamilyHeight.familyHeight_one
#print axioms GreenV11.B1.FamilyHeight.familyHeight_one
#check GreenV11.B1.FamilyHeight.familyHeight_mul
#print axioms GreenV11.B1.FamilyHeight.familyHeight_mul
#check GreenV11.B1.FamilyHeight.familyHeight_inv
#print axioms GreenV11.B1.FamilyHeight.familyHeight_inv
#check GreenV11.B1.FamilyHeight.familyHeight_div
#print axioms GreenV11.B1.FamilyHeight.familyHeight_div
#check GreenV11.B1.FamilyHeight.familyHeight_pow
#print axioms GreenV11.B1.FamilyHeight.familyHeight_pow
#check GreenV11.B1.FamilyHeight.familyHeight_const
#print axioms GreenV11.B1.FamilyHeight.familyHeight_const
#check GreenV11.B1.FamilyHeight.familyHeight_neg_example
#print axioms GreenV11.B1.FamilyHeight.familyHeight_neg_example
#check GreenV11.B1.FamilyHeight.familyHeight_can_be_negative
#print axioms GreenV11.B1.FamilyHeight.familyHeight_can_be_negative

-- ArithmeticTensorVolume (14 public theorems)
#check GreenV11.B1.TensorVolume.gramMat_isHermitian
#print axioms GreenV11.B1.TensorVolume.gramMat_isHermitian
#check GreenV11.B1.TensorVolume.gramMat_quadForm_eq
#print axioms GreenV11.B1.TensorVolume.gramMat_quadForm_eq
#check GreenV11.B1.TensorVolume.gramMat_posDef_of_injective
#print axioms GreenV11.B1.TensorVolume.gramMat_posDef_of_injective
#check GreenV11.B1.TensorVolume.volumeZ_pos_of_injective
#print axioms GreenV11.B1.TensorVolume.volumeZ_pos_of_injective
#check GreenV11.B1.TensorVolume.volumeZ_ne_zero_of_injective
#print axioms GreenV11.B1.TensorVolume.volumeZ_ne_zero_of_injective
#check GreenV11.B1.TensorVolume.det_gramMat_basis_change
#print axioms GreenV11.B1.TensorVolume.det_gramMat_basis_change
#check GreenV11.B1.TensorVolume.volume_ratio_eq_Z_ratio
#print axioms GreenV11.B1.TensorVolume.volume_ratio_eq_Z_ratio
#check GreenV11.B1.TensorVolume.gramMat_kronecker
#print axioms GreenV11.B1.TensorVolume.gramMat_kronecker
#check GreenV11.B1.TensorVolume.volumeZ_kronecker
#print axioms GreenV11.B1.TensorVolume.volumeZ_kronecker
#check GreenV11.B1.TensorVolume.padicValRat_volumeZ_kronecker
#print axioms GreenV11.B1.TensorVolume.padicValRat_volumeZ_kronecker
#check GreenV11.B1.TensorVolume.card_chainIn
#print axioms GreenV11.B1.TensorVolume.card_chainIn
#check GreenV11.B1.TensorVolume.volumeZ_chainKron
#print axioms GreenV11.B1.TensorVolume.volumeZ_chainKron
#check GreenV11.B1.TensorVolume.padicValRat_volumeZ_chainKron
#print axioms GreenV11.B1.TensorVolume.padicValRat_volumeZ_chainKron
#check GreenV11.B1.TensorVolume.volumeZ_chainKron_pos
#print axioms GreenV11.B1.TensorVolume.volumeZ_chainKron_pos

-- RationalTwistedLattice (12 public theorems)
#check GreenV11.B1.TwistedLattice.det_blockScale
#print axioms GreenV11.B1.TwistedLattice.det_blockScale
#check GreenV11.B1.TwistedLattice.blockLift_eq_mul_blockScale
#print axioms GreenV11.B1.TwistedLattice.blockLift_eq_mul_blockScale
#check GreenV11.B1.TwistedLattice.det_block_gram_eq
#print axioms GreenV11.B1.TwistedLattice.det_block_gram_eq
#check GreenV11.B1.TwistedLattice.isPIntegral_gramMat_entries
#print axioms GreenV11.B1.TwistedLattice.isPIntegral_gramMat_entries
#check GreenV11.B1.TwistedLattice.det_gram_fromCols_ratio
#print axioms GreenV11.B1.TwistedLattice.det_gram_fromCols_ratio
#check GreenV11.B1.TwistedLattice.local_gram_valuation_ge
#print axioms GreenV11.B1.TwistedLattice.local_gram_valuation_ge
#check GreenV11.B1.TwistedLattice.log_det_gram_lower_bound
#print axioms GreenV11.B1.TwistedLattice.log_det_gram_lower_bound
#check GreenV11.B1.TwistedLattice.det_gram_le_sub_mul_norm_sq
#print axioms GreenV11.B1.TwistedLattice.det_gram_le_sub_mul_norm_sq
#check GreenV11.B1.TwistedLattice.log_det_gram_upper_bound
#print axioms GreenV11.B1.TwistedLattice.log_det_gram_upper_bound
#check GreenV11.B1.TwistedLattice.covolume_add_index_nonneg
#print axioms GreenV11.B1.TwistedLattice.covolume_add_index_nonneg
#check GreenV11.B1.TwistedLattice.volume_height_le_iff_valuation_sum_ge
#print axioms GreenV11.B1.TwistedLattice.volume_height_le_iff_valuation_sum_ge
#check GreenV11.B1.TwistedLattice.lower_bound_from_volume_height
#print axioms GreenV11.B1.TwistedLattice.lower_bound_from_volume_height

-- ScalarGainCancellation (12 public theorems)
#check GreenV11.B1.AntiCircularity.volumeZ_id
#print axioms GreenV11.B1.AntiCircularity.volumeZ_id
#check GreenV11.B1.AntiCircularity.volumeZ_smul_id
#print axioms GreenV11.B1.AntiCircularity.volumeZ_smul_id
#check GreenV11.B1.AntiCircularity.volumeZ_scaledLift_at
#print axioms GreenV11.B1.AntiCircularity.volumeZ_scaledLift_at
#check GreenV11.B1.AntiCircularity.volumeZ_ratio_scaledLift
#print axioms GreenV11.B1.AntiCircularity.volumeZ_ratio_scaledLift
#check GreenV11.B1.AntiCircularity.padicValRat_ratio_scaledLift
#print axioms GreenV11.B1.AntiCircularity.padicValRat_ratio_scaledLift
#check GreenV11.B1.AntiCircularity.scaled_b_volume_eq
#print axioms GreenV11.B1.AntiCircularity.scaled_b_volume_eq
#check GreenV11.B1.AntiCircularity.scaled_minimal_clearer_isPIntegral
#print axioms GreenV11.B1.AntiCircularity.scaled_minimal_clearer_isPIntegral
#check GreenV11.B1.AntiCircularity.scaled_minimal_delta_eq
#print axioms GreenV11.B1.AntiCircularity.scaled_minimal_delta_eq
#check GreenV11.B1.AntiCircularity.scaled_cancellation_exact
#print axioms GreenV11.B1.AntiCircularity.scaled_cancellation_exact
#check GreenV11.B1.AntiCircularity.scaled_any_clearer_index_ge
#print axioms GreenV11.B1.AntiCircularity.scaled_any_clearer_index_ge
#check GreenV11.B1.AntiCircularity.scaled_cancellation_lower_bound
#print axioms GreenV11.B1.AntiCircularity.scaled_cancellation_lower_bound
#check GreenV11.B1.AntiCircularity.general_scalar_rescaling_invariant
#print axioms GreenV11.B1.AntiCircularity.general_scalar_rescaling_invariant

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
    if n.components.contains `GreenV11 then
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
  logInfo m!"ALL_GREEN11_CONSTANTS={total} AXIOM_BAD={bad} DEP_BAD={depBad}"
