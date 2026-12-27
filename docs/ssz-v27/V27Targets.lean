import korrektur.M1T06Schranke
import korrektur.M1PlateauDeficit
import korrektur.M1T02
import korrektur.M1MorreyMixed
import korrektur.M1CapClosure
import korrektur.M1FlatThreshold
import korrektur.M1FlatClosure
import korrektur.M1T08Closure
import korrektur.M1PlateauAsymptotic
namespace SSZPaper.Korrektur.Analytic
theorem flat_threshold_closed : ∀ p : Parameters, FlatThresholdTarget p :=
  SSZ.M1.flat_threshold_target
theorem flat_compactness_closed : ∀ p : Parameters, FlatCompactnessTarget p :=
  SSZ.M1.flat_compactness_target
theorem unbounded_gravity_collapse_closed : ∀ p : Parameters, UnboundedGravityCollapseTarget p :=
  SSZ.M1.unbounded_gravity_collapse
theorem capped_gravity_existence_closed : ∀ p : Parameters, CappedGravityExistenceTarget p :=
  SSZ.M1.capped_gravity_existence_target
theorem cap_compactness_closed : ∀ p : Parameters, CapCompactnessTarget p :=
  SSZ.M1.cap_compactness_target
theorem quartic_positive_infimum_closed : ∀ p : Parameters, QuarticPositiveInfimumTarget p :=
  SSZ.M1.quartic_positive_infimum
theorem quartic_small_charge_closed : ∀ p : Parameters, QuarticSmallChargeTarget p :=
  SSZ.M1.quartic_small_charge_target
theorem quartic_compactness_closed : ∀ p : Parameters, QuarticCompactnessTarget p :=
  SSZ.M1.quartic_compactness_target
end SSZPaper.Korrektur.Analytic
