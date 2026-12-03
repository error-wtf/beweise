import JumpTransport
open MeasureTheory Set Complex JumpTransfer ThetaMellinExchange ThetaMellinConvergence ThetaMellinXi
namespace JumpMoment
/-- The derivative is an absolutely convergent logarithmically weighted integral of the actual source. -/
theorem derivative (s : ℂ) : MellinConvergent (fun t : ℝ => Real.log t • thetaSeries t) s ∧
    HasDerivAt J (mellin (fun t : ℝ => Real.log t • thetaSeries t) s) s := by
  have h := mellin_hasDerivAt_of_isBigO_rpow (s := s) (a := s.re+1) (b := s.re-1)
    (thetaSeries_continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (thetaSeries_atTop_power (-(s.re+1))) (lt_add_one _)
    (thetaSeries_zero_power (-(s.re-1))) (sub_lt_self _ zero_lt_one)
  refine ⟨h.1, ?_⟩
  rw [funext J_eq, ← thetaSeries_mellin_eq_extension]
  exact h.2
#print axioms derivative
end JumpMoment
