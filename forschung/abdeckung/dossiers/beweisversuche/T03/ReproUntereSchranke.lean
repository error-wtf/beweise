import SSZPaperAll

/-! T03 Beweisversuch 1 (Kategorie b, Reproduktion):
    Eigene Nachbildung der unteren Schrankenkette des Ziels
    `SSZPaper.Analytic.CappedGravityExistenceTarget`:

      mstar p * exp(-cap) * Q <= capFunctional p cap Q u  (jedes u)
      Existenz eines Infimumszeugen e >= mstar p * exp(-cap) * Q.

    Beweisweg wie im vorhandenen `capped_functional_lower` /
    `capped_infimum_lower`, aber eigenstaendig komponiert aus
    `weighted_integrated_lower` und `SSZPaper.charge_lower_bound`.
    Keine Zusatzvoraussetzungen, kein axiom, kein sorry. -/

set_option autoImplicit false

noncomputable section

namespace T03Repro

open SSZPaper.Analytic MeasureTheory

/-- Reproduktion von `SSZPaper.Analytic.capped_functional_lower`. -/
theorem cap_functional_lower_repro (p : Parameters) (cap Q : ℝ)
    (u : CapDomain p cap) :
    mstar p * Real.exp (-cap) * Q + matterT u.1.1 + W2 p u.1.2 ≤
      capFunctional p cap Q u := by
  have hl : ∀ᵐ x ∂volume, Real.exp (-cap) ≤ Real.exp (u.1.2.y x) := by
    filter_upwards [u.2.2] with x hx
    exact Real.exp_le_exp.mpr hx.1
  have hV := weighted_integrated_lower p (Real.exp (-cap)) u.1.1 u.1.2
    u.2.1 (Real.exp_pos _) hl
  have hJ : 0 < weightedNorm u.1.1 u.1.2 := u.2.1.2.1
  have hK := SSZPaper.charge_lower_bound Q (weightedNorm u.1.1 u.1.2)
    (mstar p * Real.exp (-cap)) hJ
  rw [SSZPaper.chargeTerm] at hK
  change mstar p * Real.exp (-cap) * Q + matterT u.1.1 + W2 p u.1.2 ≤
    gravityEnergy p Q u.1.1 u.1.2
  unfold gravityEnergy
  linarith

/-- Reproduktion von `SSZPaper.Analytic.capped_infimum_lower`
    (Existenz des Infimumszeugen samt unterer Schranke). -/
theorem capped_infimum_lower_repro (p : Parameters) (cap Q : ℝ)
    (hne : Nonempty (CapDomain p cap)) :
    ∃ e, mstar p * Real.exp (-cap) * Q ≤ e ∧
      SSZPaper.InfimumWitness (capFunctional p cap Q) e := by
  refine SSZPaper.Analytic.infimum_witness_from_lower_bound
    (capFunctional p cap Q) hne _ ?_
  intro u
  have h0 := cap_functional_lower_repro p cap Q u
  linarith [h0, SSZPaper.Analytic.matterT_nonnegative u.1.1,
    SSZPaper.Analytic.W2_nonnegative p u.1.2]

/-- Direkt dazu: der Infimumszeuge ist positiv (positives Funktional auf
    nichtleerer Domäne). -/
theorem capped_infimum_positive_repro (p : Parameters) (cap Q : ℝ)
    (hQ : 0 < Q) (hne : Nonempty (CapDomain p cap)) :
    ∃ e, 0 < e ∧ SSZPaper.InfimumWitness (capFunctional p cap Q) e := by
  obtain ⟨e, hle, hi⟩ := capped_infimum_lower_repro p cap Q hne
  refine ⟨e, ?_, hi⟩
  obtain ⟨u, hu⟩ := hne
  let U : CapDomain p cap := ⟨u, hu⟩
  have hp := SSZPaper.Analytic.capped_functional_positive p cap Q hQ U
  have hpos : 0 < mstar p * Real.exp (-cap) * Q :=
    mul_pos (mul_pos (SSZPaper.Analytic.mstar_positive p) (Real.exp_pos _)) hQ
  linarith [hle, hpos, hi.1 U, hp]

end T03Repro

#print axioms T03Repro.cap_functional_lower_repro
#print axioms T03Repro.capped_infimum_lower_repro
#print axioms T03Repro.capped_infimum_positive_repro
