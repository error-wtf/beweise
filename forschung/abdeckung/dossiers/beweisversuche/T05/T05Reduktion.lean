import T05Basis

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace T05Reduktion

open SSZPaper
open SSZPaper.Analytic

/-! Dossier T05: Reduktionsschicht am Cap-Funktional.
    (a) Minimiererschluss aus Energie <= Infimumswert, instanziiert auf
        capFunctional - genau der Schritt, der nach dem Konvergenzteil des
        Kompaktheitsziels (Limes u mit E u <= e) den globalen Minimierer
        liefert. Beide Bausteine sind neu gegenueber den Typlisten. -/

/-- Minimiererschluss am Cap-Funktional: liegt u unter dem Infimumswert e
    (also insbesondere bei E u = e, wie es der Limes einer minimizing
    sequence bei schwacher Unterhalbstetigkeit liefert), so ist u globaler
    Minimierer. -/
theorem cap_global_minimum_of_energy_le_infimum (p : Parameters) (cap Q e : ℝ)
    (u : CapDomain p cap)
    (he : SSZPaper.InfimumWitness (capFunctional p cap Q) e)
    (hE : capFunctional p cap Q u ≤ e) :
    SSZPaper.GlobalMinimum (capFunctional p cap Q) u :=
  T05Basis.global_minimum_of_le_infimum (capFunctional p cap Q) e u he hE

/-- Bei nichtleerer Cap-Domaene existiert der Infimumswert, liegt oberhalb
    der Koerzivitaetsschranke mstar * e^(-cap) * Q und ist eindeutig: Es
    gibt genau ein e, an dem T05 nicht-vakuum ist. -/
theorem cap_infimum_at_exp_bound (p : Parameters) (cap Q : ℝ)
    (hne : Nonempty (CapDomain p cap)) :
    ∃ e ≥ mstar p * Real.exp (-cap) * Q,
      SSZPaper.InfimumWitness (capFunctional p cap Q) e ∧
      ∀ d, SSZPaper.InfimumWitness (capFunctional p cap Q) d → d = e := by
  obtain ⟨e, he, hi⟩ := capped_infimum_lower p cap Q hne
  exact ⟨e, he, hi, fun d hd => SSZPaper.infimum_witness_unique _ _ _ hd hi⟩

end T05Reduktion

#print axioms T05Reduktion.cap_global_minimum_of_energy_le_infimum
#print axioms T05Reduktion.cap_infimum_at_exp_bound
