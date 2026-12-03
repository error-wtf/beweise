module

public import ThetaMellinConvergence
public import ThetaXiContinuation

/-! # The literal theta Mellin integral equals the entire xi normalization

The endpoint bounds prove holomorphy of the actual integral, not just of its
continuation. Uniqueness then identifies it with the existing regularized
xi normalization. No new interchange of the mode sum and integral is used.
-/

@[expose] public section

namespace ThetaMellinXi

open MeasureTheory Set ThetaMellinConvergence ThetaMellinExchange ThetaXiContinuation

/-- The actual Mellin integral of the full theta series is entire. -/
theorem thetaSeries_mellin_entire : Differentiable ℂ (mellin thetaSeries) := by
  intro s
  exact mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := s.re - 1)
    (thetaSeries_continuousOn.locallyIntegrableOn measurableSet_Ioi)
    (thetaSeries_atTop_power (-(s.re + 1))) (lt_add_one _)
    (thetaSeries_zero_power (-(s.re - 1))) (sub_lt_self _ zero_lt_one)

/-- The entire function given by the literal integral is the previously certified extension. -/
theorem thetaSeries_mellin_eq_extension : mellin thetaSeries = mellinExtension := by
  exact existsUnique_entire_mellin_extension.unique
    (y₁ := mellin thetaSeries) (y₂ := mellinExtension)
    ⟨thetaSeries_mellin_entire, fun s _ => ⟨thetaSeries_mellinConvergent s, rfl⟩⟩
    ⟨mellinExtension_entire, thetaSeries_hasMellin_extension⟩

/-- Absolute convergence and the value `xi(s)/2` hold for every complex parameter. -/
theorem thetaSeries_hasMellin_all (s : ℂ) : HasMellin thetaSeries s (mellinExtension s) :=
  ⟨thetaSeries_mellinConvergent s, congrFun thetaSeries_mellin_eq_extension s⟩

end ThetaMellinXi
