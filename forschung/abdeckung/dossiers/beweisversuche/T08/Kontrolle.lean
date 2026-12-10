import SSZPaperAll

/-! Kontrolle.lean - kein Beweisversuch, API-Sonden Runde 6: ENNReal-Norm. -/

open MeasureTheory Filter Real
open scoped ENNReal

namespace T08Kontrolle

abbrev Sp := Fin 3 → ℝ

#check @StronglyMeasurable.comp_continuous
#check @Real.continuous_ofReal
#check @continuous_abs
#check @Filter.eventually_add_right_iff

example : Continuous (fun x : ℝ => ‖x‖ₑ) := by
  exact?

end T08Kontrolle
