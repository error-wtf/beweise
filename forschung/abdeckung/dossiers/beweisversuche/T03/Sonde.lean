import SSZPaperAll

/-! T03 Namenssonde (kein Beweisversuch, keine Aussage). Prueft, welche
    Mathlib-Namen in dieser Bauumgebung existieren und mit welchen Signaturen.
    Fehlermeldungen sind hier erwünscht und informativ. -/

set_option autoImplicit false

namespace T03Sonde

open MeasureTheory Set Filter Real
open scoped Topology BigOperators
open SSZPaper.Analytic

-- Vacuitaet von WeakGradient (analytische Tests mit kompaktem Träger)
#check @contDiff_omega_iff_analyticOnNhd
#check @AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
#check @isPreconnected_univ
#check @image_eq_zero_of_notMem_tsupport
#check @isClosed_tsupport
#check @HasCompactSupport.isCompact
#check @fderiv_const

-- Positive Maße offener Mengen
#check @Measure.pos_of_mem_nhds
#check @MeasureTheory.measure_pos_of_mem_nhds
example : MeasureTheory.Measure.IsOpenPosMeasure
    (MeasureTheory.volume : MeasureTheory.Measure (Fin 3 → ℝ)) := inferInstance

-- Mengenintegrale
#check @MeasureTheory.setIntegral_le_integral
#check @MeasureTheory.setIntegral_mono_on
#check @MeasureTheory.setIntegral_const
#check @MeasureTheory.integral_nonneg
#check @MeasureTheory.integral_sub
#check @MeasureTheory.integral_const_mul
#check @MeasureTheory.integral_mono_ae
#check @MeasureTheory.integral_congr_ae
#check @MeasureTheory.integral_zero

-- Stetigkeit / Messbarkeit
#check @Continuous.isOpen_lt
#check @Continuous.measurable
#check @Continuous.aestronglyMeasurable
#check @Continuous.log
#check @Continuous.const_mul
#check @Continuous.pow
#check @Continuous.abs
#check @continuous_abs
#check @continuous_finsetProd
#check @Continuous.comp
#check @Measurable.comp_continuous

-- Integrierbarkeit
#check @Continuous.integrable_of_hasCompactSupport
#check @HasCompactSupport.intro'
#check @MeasureTheory.Integrable.mono'
#check @MeasureTheory.Integrable.const_mul
#check @MeasureTheory.integrable_const_mul
#check @MeasureTheory.integrable_zero
#check @MeasureTheory.memLp_two_iff_integrable_sq

-- Stuetzen und Produkte
#check @isCompact_univ_pi
#check @isClosed_set_pi
#check @Set.mem_pi
#check @Finset.prod_eq_zero
#check @Finset.prod_const

-- Reelle Analysis
#check @Real.log_le_sub_one_of_pos
#check @Real.log_nonneg
#check @Real.sq_sqrt
#check @Real.sqrt_pos
#check @Real.exp_pos
#check @abs_nonneg
#check @abs_lt
#check @max_eq_left
#check @max_le_iff
#check @le_max_left
#check @le_of_forall_pos_le_add
#check @div_pos
#check @mul_pos

end T03Sonde
