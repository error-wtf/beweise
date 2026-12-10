import SSZPaperAll

set_option autoImplicit false

/-! Deliberately fail-closed final gate. The eight imported certificates
    must have precisely the original target types, with no extra premises.
    This file does not create certificates or assert the targets as axioms.
    It cannot elaborate until the actual proof modules are implemented and
    imported by SSZPaperAll.lean. -/

namespace SSZPaper.Analytic

#check (flat_threshold_closed : ∀ p : Parameters, FlatThresholdTarget p)
#check (flat_compactness_closed : ∀ p : Parameters, FlatCompactnessTarget p)
#check (unbounded_gravity_collapse_closed : ∀ p : Parameters, UnboundedGravityCollapseTarget p)
#check (capped_gravity_existence_closed : ∀ p : Parameters, CappedGravityExistenceTarget p)
#check (cap_compactness_closed : ∀ p : Parameters, CapCompactnessTarget p)
#check (quartic_positive_infimum_closed : ∀ p : Parameters, QuarticPositiveInfimumTarget p)
#check (quartic_small_charge_closed : ∀ p : Parameters, QuarticSmallChargeTarget p)
#check (quartic_compactness_closed : ∀ p : Parameters, QuarticCompactnessTarget p)

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.flat_threshold_closed
#print axioms SSZPaper.Analytic.flat_compactness_closed
#print axioms SSZPaper.Analytic.unbounded_gravity_collapse_closed
#print axioms SSZPaper.Analytic.capped_gravity_existence_closed
#print axioms SSZPaper.Analytic.cap_compactness_closed
#print axioms SSZPaper.Analytic.quartic_positive_infimum_closed
#print axioms SSZPaper.Analytic.quartic_small_charge_closed
#print axioms SSZPaper.Analytic.quartic_compactness_closed
