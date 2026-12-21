import korrektur.M1PlateauDeficit

/-!
# M1PlateauMatterPos — Strikte Positivität des Materieenergie-Terms `T + V` (T09)

Dieses Modul beweist den im Handover (`beweise-neu-handover.md`) benannten nächsten
kleinen formalen Baustein für T09:
1. `weightedV_pos`: Für jedes `u : QuarticDomain p` ist `0 < weightedV p u.1.1 u.1.2`.
2. `matter_term_pos`: Für jedes `u : QuarticDomain p` ist
   `0 < matterT u.1.1 + weightedV p u.1.1 u.1.2`.
3. `deficit_of_matter_weighted_bound`: Verbindet `matter_term_pos` und `concrete_J_positive`
   direkt mit `M1PlateauDeficit.deficit_of_weighted_bound`.

Hinweis: Dies schließt T09 (`FinitePlateauTarget`) **nicht** ab; die uniforme Defizitschranke
und die uniforme untere Feldschranke für subkritische Folgen bleiben weiterhin offen.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau Filter Set

namespace SSZ.M1

noncomputable section

/-- Strikte Positivität des gewichteten Potentials `weightedV` auf `QuarticDomain p`:
    aus `0 < normSq f` folgt `ρ > 0` auf einer Menge positiven Maßes, und
    `exp(-2y) * potential p ρ ≥ exp(-2y) * mstar² * ρ > 0` punktweise dort. -/
theorem weightedV_pos (p : Parameters) (u : QuarticDomain p) :
    0 < weightedV p u.1.1 u.1.2 := by
  have hpot_nn : ∀ x, 0 ≤ Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x) := fun x =>
    mul_nonneg (Real.exp_nonneg _)
      ((concrete_potential_lower p _ (density_nonnegative _ x)).trans'
        (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))
  have hV_int := u.2.1.2.2.2.1
  have hV_nn : 0 ≤ weightedV p u.1.1 u.1.2 := integral_nonneg hpot_nn
  refine lt_of_le_of_ne hV_nn fun hzero => ?_
  have hae0 : (fun x => Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x)) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg hpot_nn hV_int).mp hzero.symm
  have hms_pos : 0 < mstar p ^ 2 := by
    unfold mstar; rw [Real.sq_sqrt (by linarith [p.lamLt])]; linarith [p.lamLt]
  have hρ_ae0 : density u.1.1 =ᵐ[volume] 0 := by
    filter_upwards [hae0] with x hx
    change Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x) = 0 at hx
    have hpot0 : potential p (density u.1.1 x) = 0 := by
      rcases mul_eq_zero.mp hx with he | hp
      · exact absurd he (Real.exp_pos _).ne'
      · exact hp
    have hlo := concrete_potential_lower p (density u.1.1 x) (density_nonnegative _ x)
    have hle0 : mstar p ^ 2 * density u.1.1 x ≤ 0 := hlo.trans_eq hpot0
    have hnn0 : 0 ≤ density u.1.1 x := density_nonnegative _ x
    have : density u.1.1 x = 0 := by nlinarith
    exact this
  have hnorm0 : normSq u.1.1 = 0 := by
    unfold normSq
    rw [integral_congr_ae hρ_ae0]
    exact integral_zero _ _
  linarith [u.2.1.1.1]

/-- Strikte Positivität des gesamten Materieenergie-Terms `T + V` auf `QuarticDomain p`. -/
theorem matter_term_pos (p : Parameters) (u : QuarticDomain p) :
    0 < matterT u.1.1 + weightedV p u.1.1 u.1.2 := by
  have hT_nn : 0 ≤ matterT u.1.1 := integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact add_pos_of_nonneg_of_pos hT_nn (weightedV_pos p u)

/-- Direkte Anwendung von `M1PlateauDeficit.deficit_of_weighted_bound` auf `T + V`
    ohne zusätzliche Positivitätshypothesen. -/
theorem deficit_of_matter_weighted_bound (p : Parameters) (u : QuarticDomain p) {d B : ℝ}
    (h : J4 p u * d ^ 2 ≤ B * (matterT u.1.1 + weightedV p u.1.1 u.1.2)) :
    4 * J4 p u * (d - (matterT u.1.1 + weightedV p u.1.1 u.1.2)) ≤ B :=
  deficit_of_weighted_bound (concrete_J_positive p u) (matter_term_pos p u) h

end

end SSZ.M1

#print axioms SSZ.M1.weightedV_pos
#print axioms SSZ.M1.matter_term_pos
#print axioms SSZ.M1.deficit_of_matter_weighted_bound
