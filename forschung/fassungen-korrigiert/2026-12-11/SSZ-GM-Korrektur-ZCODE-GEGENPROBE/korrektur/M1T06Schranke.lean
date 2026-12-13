import korrektur.M1MorreyMixed

/-! T06 in ausdrücklicher quantitativer Fassung (Korollar; D-AUF-08 P0).

    Aus SSZ.M1.morreyMixed (korrektur.M1MorreyMixed) folgt über die Brücke in korrektur.SSZEnergyBridges
    (morrey_cube_yields_lapse, quartic_functional_gap, infimum_witness_from_lower_bound) für alle p, alle Q > 0 und
    jedes admittierte Profil u:  min{ℓ/(288√3·G), m*·Q/4} ≤ quarticFunctional p Q u,  und ein Infimumzeuge
    e ≥ min{…}. Die Zahl ℓ/(288√3·G) ist 1/(8·C) mit C = morreyC p = 36√3·G/ℓ; sie ist nicht scharf
    (direkte Konstanten 81√3G/(32ℓ), 81√3G/(16ℓ) sind eigene Aufgabe).
    Herleitung: HERLEITUNGEN/M1_T06_Schranke.md. Kein sorry, kein Axiom, keine Zusatzvoraussetzung. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology

namespace SSZ.M1

theorem morreyC_pos (p : Parameters) : 0 < morreyC p := by
  have := p.GPos
  have := p.ellPos
  unfold morreyC
  positivity

/-- E₀ = 1/(8·C) mit C = morreyC p = 36√3·G/ℓ, ausdrücklich: ℓ/(288√3·G). -/
theorem eins_durch_acht_morreyC (p : Parameters) : 1/(8*morreyC p) = p.ell/(288*Real.sqrt 3*p.G) := by
  unfold morreyC
  field_simp [p.GPos.ne', p.ellPos.ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 3)).ne']
  norm_num

/-- Die Niedrigenergie-Lapse-Schranke mit der aus morreyMixed gewonnenen Konstante, für jede Ladung Q > 0. -/
theorem lowEnergyLapse_of_morrey (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    LowEnergyLapse p Q (1/(8*morreyC p)) :=
  morrey_cube_yields_lapse p Q (morreyC p) (morreyC_pos p)
    (morreyCubeBound_of_lapse_cube p (morreyC_pos p).le
      (fun u => lapse_cube_estimate_of_morrey p u.1.2 morreyMixed (majorantChainRule u.1.2) u.2.2) Q hQ)

/-- **Ausdrückliche untere Schranke des quartischen Funktionals.** Für alle Parameter, jede Ladung Q > 0 und jedes
    admittierte Profil u ist  min{ℓ/(288√3·G), m*·Q/4} ≤ E_Q⁽⁴⁾(u). -/
theorem quartic_energy_explicit_lower (p : Parameters) {Q : ℝ} (hQ : 0 < Q) (u : QuarticDomain p) :
    min (p.ell/(288*Real.sqrt 3*p.G)) (mstar p*Q/4) ≤ quarticFunctional p Q u := by
  have h := quartic_functional_gap p Q (1/(8*morreyC p)) (lowEnergyLapse_of_morrey p hQ) u
  rw [eins_durch_acht_morreyC] at h
  exact h

/-- **Das Infimum ist durch die ausdrückliche Zahl nach unten beschränkt:** es gibt einen Infimumszeugen
    e ≥ min{ℓ/(288√3·G), m*·Q/4}; die Schranke ist positiv. -/
theorem quartic_infimum_explicit (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    0 < min (p.ell/(288*Real.sqrt 3*p.G)) (mstar p*Q/4) ∧
      ∃ e, min (p.ell/(288*Real.sqrt 3*p.G)) (mstar p*Q/4) ≤ e ∧
        SSZPaper.InfimumWitness (quarticFunctional p Q) e := by
  have hG : 0 < p.ell/(288*Real.sqrt 3*p.G) := by have := p.ellPos; have := p.GPos; positivity
  have hm : 0 < mstar p*Q/4 := by have := mstar_positive p; positivity
  obtain ⟨e, hle, hi⟩ := infimum_witness_from_lower_bound (quarticFunctional p Q) (nonempty_quarticDomain p)
    (min (p.ell/(288*Real.sqrt 3*p.G)) (mstar p*Q/4)) (quartic_energy_explicit_lower p hQ)
  exact ⟨lt_min hG hm, e, hle, hi⟩

end SSZ.M1

#print axioms SSZ.M1.morreyC_pos
#print axioms SSZ.M1.eins_durch_acht_morreyC
#print axioms SSZ.M1.lowEnergyLapse_of_morrey
#print axioms SSZ.M1.quartic_energy_explicit_lower
#print axioms SSZ.M1.quartic_infimum_explicit
