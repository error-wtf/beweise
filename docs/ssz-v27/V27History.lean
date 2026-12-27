import M0Collapse
import B02_widerlegung
namespace SSZPaper.Analytic
theorem unbounded_gravity_collapse_closed : ∀ p : Parameters, UnboundedGravityCollapseTarget p :=
  SSZ.M0.unbounded_gravity_collapse

theorem quartic_positive_infimum_refuted : ∀ p : Parameters, ¬ QuarticPositiveInfimumTarget p :=
  quartic_positive_infimum_target_false
end SSZPaper.Analytic
