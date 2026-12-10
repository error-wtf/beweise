import SSZPaperAll

set_option autoImplicit false

/-! Positiv- und Negativkontrolle der T09-Dossier-Bauumgebung (kein Beweisfortschritt).
    Prueft, dass die Zielaussage, die Torzeile und die wichtigsten Umgebungssaetze
    mit den erwarteten Typen elaborieren. Diese Datei zaehlt nicht als Beweisversuch. -/

namespace T09Kontrolle

open SSZPaper.Analytic SSZPaper.Plateau

-- Zielaussage, wortgetreu aus SSZQuarticPlateau.lean (Zeile 210):
#check (SSZPaper.Plateau.FinitePlateauTarget :
  SSZPaper.Analytic.Parameters → Prop)

-- Torzeile aus SSZPlateauGate.lean (Zeile 17): Der Schluessel
-- `SSZPaper.Plateau.finite_plateau_closed` existiert in der gebauten
-- Umgebung NICHT (Probe mit aktivem #check lief "unknown identifier",
-- siehe Beweisversuch V06_Torprobe.lean). Daher hier nur als Kommentar:
-- #check (finite_plateau_closed :
--   ∀ p : SSZPaper.Analytic.Parameters, SSZPaper.Plateau.FinitePlateauTarget p)

-- Kernbausteine der Zielaussage:
#check (SSZPaper.InfimumWitness : ∀ {X : Type} (_ : X → ℝ) (_ : ℝ), Prop)
#check (SSZPaper.GlobalMinimum : ∀ {X : Type} (_ : X → ℝ) (_ : X), Prop)
#check (SSZPaper.Analytic.quarticFunctional :
  ∀ (p : SSZPaper.Analytic.Parameters) (_ : ℝ), QuarticDomain p → ℝ)

-- Die allgemeinen Plateau-Saetze, auf die die Zieldatei verweist:
#check (SSZPaper.Plateau.affine_energy)
#check (SSZPaper.Plateau.infimum_monotone)
#check (SSZPaper.Plateau.infimum_concave)
#check (SSZPaper.Plateau.plateau_excludes_attainment)
#check (SSZPaper.Plateau.plateau_from_upper_and_lower)
#check (SSZPaper.Plateau.concrete_energy_identity)
#check (SSZPaper.Plateau.concrete_plateau_no_minimum)

-- Bruecken aus SSZEnergyBridges / SSZVariationalLogic:
#check (SSZPaper.Analytic.infimum_witness_from_lower_bound)
#check (SSZPaper.Analytic.quartic_positive_infimum_from_lapse)
#check (SSZPaper.Analytic.quartic_positive_infimum_from_morrey)
#check (SSZPaper.infimum_witness_unique)
#check (SSZPaper.minimizer_attains_infimum)

-- Der Zielschluessel existiert NICHT als bewiesene Konstante; die Probe
-- muss fehlschlagen und wird hier nur als Kommentar dokumentiert:
-- #check (SSZPaper.Plateau.finite_plateau_closed)  -- erwartet: unknown identifier

end T09Kontrolle
