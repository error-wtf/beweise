import SSZPaperAll

set_option autoImplicit false

open MeasureTheory

/-! Sondierung, vierte Runde: Namen für die Beschränktheitsrechnung. -/

section Probe
variable (a b c : ℝ) (n : ℕ)

#check @div_le_iff₀
#check @lt_div_iff₀
#check @div_lt_iff₀
#check @div_pos
#check @mul_pos
#check @pow_pos
#check @abs_lt
#check @zero_lt_four
#check @Real.dist_eq
#check @le_max_left
#check @le_max_right
#check @div_nonneg
#check @sq_nonneg
#check @Metric.tendsto_atTop.mp

end Probe
