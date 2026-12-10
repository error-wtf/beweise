import SSZPaperAll

set_option autoImplicit false

open SSZPaper.Analytic

-- Kontrollfile: nur #check, keine Beweise. Zaehlt nicht als Beweisversuch.

#check @SSZPaper.Analytic.QuarticPositiveInfimumTarget
#check @SSZPaper.InfimumWitness
#check @SSZPaper.GlobalMinimum
#check @SSZPaper.Analytic.infimum_witness_from_lower_bound
#check @SSZPaper.Analytic.quartic_functional_positive_bound
#check @SSZPaper.Analytic.quartic_functional_gap
#check @SSZPaper.Analytic.quartic_positive_infimum_from_lapse
#check @SSZPaper.Analytic.quartic_positive_infimum_from_morrey
#check @SSZPaper.Analytic.gravity_energy_lower_of_lapse
#check @SSZPaper.Analytic.gravity_energy_strict_positive
#check @SSZPaper.Analytic.W4_nonnegative
#check @SSZPaper.Analytic.matterT_nonnegative
#check @SSZPaper.Analytic.morrey_cube_yields_lapse
#check @SSZPaper.Analytic.LowEnergyLapse
#check @SSZPaper.Analytic.MorreyCubeBound
#check @SSZPaper.Analytic.QuarticDomain
#check @SSZPaper.Analytic.quarticFunctional
#check @SSZPaper.Analytic.flatToQuartic
#check @SSZPaper.Analytic.mstar_positive
#check @SSZPaper.charge_lower_bound
#check @SSZPaper.Plateau.plateau_from_upper_and_lower
#check @SSZPaper.minimizing_sequence_from_witness

-- Ziel-Aussage wortwoertlich:
example (p : SSZPaper.Analytic.Parameters) : Prop :=
  ∀ Q > 0, ∃ e > 0, SSZPaper.InfimumWitness (SSZPaper.Analytic.quarticFunctional p Q) e
