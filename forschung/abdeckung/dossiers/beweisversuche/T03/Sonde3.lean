import SSZPaperAll

/-! T03 Namenssonde 3: strenge Log-Ungleichung, ENNReal-Produktpositivitaet,
    ContinuousOn.log, Tendsto-Werkzeuge. Kein Beweisversuch. -/

set_option autoImplicit false

namespace T03Sonde3

open MeasureTheory Set Filter Real
open scoped Topology BigOperators

-- Strenge log-Ungleichungen: Kandidaten
#check @Real.log_lt_sub_one_of_pos
#check @Real.log_lt_sub_one_of_one_lt
#check @Real.log_lt_sub_one_of_gt
#check @Real.log_lt_log
#check @Real.strictMonoOn_log
#check @Real.strictMono_log
#check @Real.exp_lt_exp
#check @Real.exp_le_exp
#check @Real.exp_log
#check @Real.log_exp
#check @Real.log_one
#check @Real.one_lt_exp
#check @Real.exp_strict_mono
#check @Real.lt_exp_iff_exp_lt

-- ENNReal-Produkte
#check @Finset.prod_ne_zero_iff
#check @ENNReal.prod_pos
#check @eq_zero_or_pos

-- ContinuousOn.log und Tendsto-Werkzeuge
#check @ContinuousOn.log
#check @ContinuousOn.const_mul
#check @continuousOn_id
#check @continuousOn_univ
#check @Continuous.tendsto
#check @Filter.Tendsto.preimage_mem_nhds

-- OpenPos-Projektor
#check @MeasureTheory.Measure.IsOpenPosMeasure.measure_open_pos
#check @Measure.pos_of_isOpen

end T03Sonde3
