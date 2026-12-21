import korrektur.M1PlateauRecovery

/-!
# M1PlateauAsymptotic — Asymptotische Plateauenergie `E* = sup_{Q>0} e(Q)` (T09)

Dieses Modul nutzt die unbedingte gleichmäßige obere Schranke
`M1PlateauRecovery.quarticInfimum_uniform_upper`, um die asymptotische Plateauenergie
`asymptoticPlateau p := sSup { r | ∃ Q > 0, r = quarticInfimum p Q }`
völlig unbedingt zu etablieren:
1. `0 < asymptoticPlateau p ≤ (72 + 2π³)ℓ / (4πG) < ∞`.
2. `∀ Q > 0, quarticInfimum p Q ≤ asymptoticPlateau p` (`hrec` automatisch!).
3. `Tendsto (quarticInfimum p) atTop (𝓝 (asymptoticPlateau p))`.
4. `finite_plateau_target_of_Qbar_and_submin`: reduziert `FinitePlateauTarget p` exakt auf
   die beiden verbleibenden analytischen Schritte (`hQbar` und `hsub_min`).
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau Filter Set
open scoped Topology

namespace SSZ.M1

noncomputable section

/-- Explizite endliche obere Schranke aus der glatten radialen Recovery-Sequenz. -/
def recoveryUpperConst (p : Parameters) : ℝ :=
  (72 + 2 * Real.pi ^ 3) * p.ell / (4 * Real.pi * p.G)

theorem recoveryUpperConst_pos (p : Parameters) : 0 < recoveryUpperConst p := by
  unfold recoveryUpperConst
  have := p.ellPos; have := p.GPos; have := Real.pi_pos
  positivity

/-- Die asymptotische Plateauenergie `E* = sup_{Q > 0} quarticInfimum p Q`. -/
def asymptoticPlateau (p : Parameters) : ℝ :=
  sSup { r : ℝ | ∃ Q > 0, r = quarticInfimum p Q }

private theorem asymptoticPlateau_bddAbove (p : Parameters) :
    BddAbove { r : ℝ | ∃ Q > 0, r = quarticInfimum p Q } :=
  ⟨recoveryUpperConst p, by
    rintro _ ⟨Q, hQ, rfl⟩
    exact quarticInfimum_uniform_upper p hQ⟩

private theorem asymptoticPlateau_nonempty (p : Parameters) :
    { r : ℝ | ∃ Q > 0, r = quarticInfimum p Q }.Nonempty :=
  ⟨quarticInfimum p 1, 1, one_pos, rfl⟩

/-- `hrec`: Für jede Ladung `Q > 0` gilt `quarticInfimum p Q ≤ asymptoticPlateau p`. -/
theorem quarticInfimum_le_asymptoticPlateau (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    quarticInfimum p Q ≤ asymptoticPlateau p :=
  le_csSup (asymptoticPlateau_bddAbove p) ⟨Q, hQ, rfl⟩

/-- Strikte Positivität: `0 < asymptoticPlateau p`. -/
theorem asymptoticPlateau_pos (p : Parameters) : 0 < asymptoticPlateau p :=
  lt_of_lt_of_le (quarticInfimum_pos p one_pos)
    (quarticInfimum_le_asymptoticPlateau p one_pos)

/-- Endliche obere Schranke: `asymptoticPlateau p ≤ (72 + 2π³)ℓ / (4πG)`. -/
theorem asymptoticPlateau_le_recoveryUpper (p : Parameters) :
    asymptoticPlateau p ≤ recoveryUpperConst p :=
  csSup_le (asymptoticPlateau_nonempty p) (by
    rintro _ ⟨Q, hQ, rfl⟩
    exact quarticInfimum_uniform_upper p hQ)

/-- Konvergenz `quarticInfimum p Q → asymptoticPlateau p` für `Q → ∞`. -/
theorem quarticInfimum_tendsto_asymptoticPlateau (p : Parameters) :
    Tendsto (quarticInfimum p) atTop (𝓝 (asymptoticPlateau p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, ⟨Q0, hQ0_pos, rfl⟩, hr_gt⟩ :=
    exists_lt_of_lt_csSup (asymptoticPlateau_nonempty p)
      (by linarith : asymptoticPlateau p - ε < asymptoticPlateau p)
  refine ⟨Q0, fun Q hQ => ?_⟩
  rw [Real.dist_eq]
  have hQ_pos : 0 < Q := lt_of_lt_of_le hQ0_pos hQ
  have h_hi : quarticInfimum p Q ≤ asymptoticPlateau p :=
    quarticInfimum_le_asymptoticPlateau p hQ_pos
  have h_lo : quarticInfimum p Q0 ≤ quarticInfimum p Q :=
    quarticInfimum_mono p hQ0_pos hQ
  rw [abs_of_nonpos (sub_nonpos.mpr h_hi)]
  linarith

/-- Reduktion von `FinitePlateauTarget p` auf genau zwei verbleibende analytische Aussagen
    für die bereits unbedingt etablierte asymptotische Plateauenergie `E* = asymptoticPlateau p`. -/
theorem finite_plateau_target_of_Qbar_and_submin (p : Parameters)
    {Qbar : ℝ} (hQbar_pos : 0 < Qbar)
    (hQbar : asymptoticPlateau p ≤ quarticInfimum p Qbar)
    (hsub_min : ∀ Q > 0, quarticInfimum p Q < asymptoticPlateau p →
      ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u) :
    FinitePlateauTarget p := by
  let EStar := asymptoticPlateau p
  have hE_pos : 0 < EStar := asymptoticPlateau_pos p
  have hrec : ∀ Q > 0, quarticInfimum p Q ≤ EStar :=
    fun Q hQ => quarticInfimum_le_asymptoticPlateau p hQ
  let S : Set ℝ := { Q : ℝ | 0 < Q ∧ quarticInfimum p Q = EStar }
  have hS_ne : S.Nonempty := ⟨Qbar, hQbar_pos, le_antisymm (hrec Qbar hQbar_pos) hQbar⟩
  have hS_bdd : BddBelow S := ⟨EStar / p.m, fun Q ⟨hQ_pos, hQ_eq⟩ => by
    have hlt := quarticInfimum_lt_mQ p hQ_pos
    rw [hQ_eq] at hlt
    exact ((div_lt_iff₀ p.mPos).mpr (by linarith)).le⟩
  let QStar := sInf S
  have hQStar_ge : EStar / p.m ≤ QStar := le_csInf hS_ne fun Q ⟨hQ_pos, hQ_eq⟩ => by
    have hlt := quarticInfimum_lt_mQ p hQ_pos
    rw [hQ_eq] at hlt
    exact ((div_lt_iff₀ p.mPos).mpr (by linarith)).le
  have hQStar_pos : 0 < QStar := lt_of_lt_of_le (div_pos hE_pos p.mPos) hQStar_ge
  have hQStar_eq : quarticInfimum p QStar = EStar := by
    refine le_antisymm (hrec QStar hQStar_pos) ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.mp (quarticInfimum_continuousAt p hQStar_pos) ε hε
    obtain ⟨Q, ⟨_, hQ_eq⟩, hQ_lt⟩ := Real.lt_sInf_add_pos hS_ne hδ
    have hQ_ge : QStar ≤ Q := csInf_le hS_bdd ⟨by linarith, hQ_eq⟩
    have hd : dist Q QStar < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hQ_ge)]; linarith
    have hc := hcont hd
    rw [Real.dist_eq, hQ_eq] at hc
    linarith [(abs_lt.mp hc).2]
  have hQStar_gt : EStar / p.m < QStar := by
    have hlt := quarticInfimum_lt_mQ p hQStar_pos
    rw [hQStar_eq] at hlt
    exact (div_lt_iff₀ p.mPos).mpr (by linarith)
  have h_sub : ∀ Q, 0 < Q → Q < QStar →
      quarticInfimum p Q < EStar ∧ ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u := by
    intro Q hQ hQ_lt
    have hle := hrec Q hQ
    have hne : quarticInfimum p Q ≠ EStar := fun heq =>
      not_lt_of_ge (csInf_le hS_bdd ⟨hQ, heq⟩) hQ_lt
    have hlt : quarticInfimum p Q < EStar := lt_of_le_of_ne hle hne
    exact ⟨hlt, hsub_min Q hQ hlt⟩
  have h_ge : ∀ Q, QStar ≤ Q → quarticInfimum p Q = EStar := fun Q hQ =>
    le_antisymm (hrec Q (lt_of_lt_of_le hQStar_pos hQ))
      (hQStar_eq ▸ quarticInfimum_mono p hQStar_pos hQ)
  have h_no_min : ∀ Q, QStar < Q → ¬ ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u :=
    fun Q hQ =>
      concrete_plateau_no_minimum p QStar Q EStar hQStar_pos hQ
        (hQStar_eq ▸ quarticInfimum_witness p hQStar_pos)
        ((h_ge Q hQ.le) ▸ quarticInfimum_witness p (lt_trans hQStar_pos hQ))
  exact ⟨EStar, hE_pos, QStar, hQStar_pos, quarticInfimum p,
    fun Q hQ => quarticInfimum_witness p hQ,
    hQStar_gt, h_sub, h_ge, h_no_min⟩

end

end SSZ.M1

#print axioms SSZ.M1.quarticInfimum_le_asymptoticPlateau
#print axioms SSZ.M1.asymptoticPlateau_pos
#print axioms SSZ.M1.asymptoticPlateau_le_recoveryUpper
#print axioms SSZ.M1.quarticInfimum_tendsto_asymptoticPlateau
#print axioms SSZ.M1.finite_plateau_target_of_Qbar_and_submin
