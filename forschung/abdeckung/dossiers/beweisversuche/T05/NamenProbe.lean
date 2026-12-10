import SSZPaperAll

set_option autoImplicit false

open MeasureTheory

/-! Sondierung: existieren die Mathlib-Namen, die fuer einen
    Verschiebungs-Invarianzbeweis von CapAdmissible noetig sind?
    Reine #check-Batterie, kein Beweisfortschritt. -/

-- Maßerhaltung der Rechtsverschiebung
#check @MeasureTheory.measurePreserving_add_right
#check @MeasureTheory.MeasurePreserving.integral_comp
#check @MeasureTheory.MemLp.comp_measurePreserving
#check @MeasureTheory.integral_add_right_eq_self
#check @MeasureTheory.IsAddLeftInvariant.isAddRightInvariant
#check @MeasureTheory.ae_map_iff

example : MeasureTheory.Measure.IsAddRightInvariant
    (MeasureTheory.volume : MeasureTheory.Measure (SSZPaper.Analytic.Space)) := inferInstance

example (a : SSZPaper.Analytic.Space) :
    MeasureTheory.MeasurePreserving (fun x : SSZPaper.Analytic.Space => x + a)
      MeasureTheory.volume MeasureTheory.volume :=
  MeasureTheory.measurePreserving_add_right _ volume

#check @ContDiff.sub_const
#check @HasCompactSupport.comp_tendsto

#check @Filter.Tendsto.add
#check @MeasureTheory.integral_nonneg
#check @MeasureTheory.integral_mono_ae
