import VolterraCore
import VolterraSourceControl

/-! Composition test for the synthetic source; no statement about Theta or Xi. -/

namespace VolterraSourceControl

open Complex

theorem matched_at_off_axis_zero (x : ℝ) :
    volterraUminus (fun y => (source y : ℂ)) ((Real.pi : ℂ) + I/4) x =
      volterraUplus (fun y => (source y : ℂ)) ((Real.pi : ℂ) + I/4) x :=
  volterra_states_equal_at_zero (weighted_integrable _) off_axis_zero_at x

end VolterraSourceControl

#print axioms VolterraSourceControl.matched_at_off_axis_zero
