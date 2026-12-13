import SSZPaperAll

/-! T03 Namenssonde 2: Alternativen für Maße offener Mengen, Measurability
    von Offenmengen, Produktmaß-Formel. Kein Beweisversuch. -/

set_option autoImplicit false

namespace T03Sonde2

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open SSZPaper.Analytic

-- Positive Maße: Kandidaten
#check @Measure.pos_of_mem_nhds
#check @MeasureTheory.pos_of_mem_nhds
#check @MeasureTheory.Measure.pos_of_isOpen
#check @MeasureTheory.measure_pos_of_nonempty_interior
#check @MeasureTheory.Measure.pos_of_nonempty_interior
#check @MeasureTheory.measure_pos_of_mem_nhdsOfisOpen

-- Produktmaß / Boxvolumen
#check @MeasureTheory.Measure.pi_pi
#check @MeasureTheory.volume_pi
example : (MeasureTheory.volume : MeasureTheory.Measure (Fin 3 → ℝ))
    = MeasureTheory.Measure.pi (fun _ : Fin 3 => (MeasureTheory.volume : MeasureTheory.Measure ℝ)) := rfl
#check @Real.volume_Icc
#check @Real.volume_Icc_pos
#check @MeasureTheory.measure_Icc_pos
#check @Finset.prod_pos
#check @ENNReal.ofReal_pos

-- Measurability von Obermengen {x | c < f x}
#check @Measurable.const_lt
#check @Measurable.lt_const
#check @MeasurableSet.Icc
#check @MeasurableSet.pi
#check @MeasurableSet.univ_pi

-- Integral-Positivität-Hilfen
#check @MeasureTheory.integral_eq_zero_iff_of_nonneg
#check @MeasureTheory.integral_pos_of_nonneg
#check @MeasureTheory.setIntegral_nonneg
#check @Filter.Eventually.of_forall

-- Sonstiges
#check @Continuous.isOpen_interior
#check @IsOpen.measurableSet
#check @Metric.isOpen_ball
#check @IsOpen.subset_compl_singleton_iff

end T03Sonde2
