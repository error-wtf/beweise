import SSZClosureLogic
import UntereSchranke

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SSZPaper.Analytic

/-! T01 FlatThresholdTarget – Beweisversuch "MinimiererBruecke".
    Reproduktion der vorhandenen order-theoretischen Saetze an der
    konkreten Situation des freien Funktionals: ein Minimierer erreicht
    den Infimumswert, und sein Energiewert liegt oberhalb von mstar*Q.
    Die Aussagen sind Anwendungen von `SSZPaper.minimizer_attains_infimum`
    (Typliste SSZ-GM.txt, Eintrag `SSZPaper.minimizer_attains_infimum`)
    und von `t01_flat_infimum_at_least_mstar` aus diesem Dossier. -/

theorem t01_flat_minimizer_attains_infimum (p : Parameters) (Q e : ℝ)
    (f : FlatDomain p)
    (hi : SSZPaper.InfimumWitness (flatFunctional p Q) e)
    (hm : SSZPaper.GlobalMinimum (flatFunctional p Q) f) :
    flatFunctional p Q f = e :=
  SSZPaper.minimizer_attains_infimum (flatFunctional p Q) e f hi hm

theorem t01_flat_minimizer_above_mstar (p : Parameters) (Q e : ℝ)
    (f : FlatDomain p)
    (hi : SSZPaper.InfimumWitness (flatFunctional p Q) e)
    (hm : SSZPaper.GlobalMinimum (flatFunctional p Q) f) :
    mstar p * Q ≤ flatFunctional p Q f := by
  rw [t01_flat_minimizer_attains_infimum p Q e f hi hm]
  exact t01_flat_infimum_at_least_mstar p Q e hi

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.t01_flat_minimizer_attains_infimum
#print axioms SSZPaper.Analytic.t01_flat_minimizer_above_mstar
