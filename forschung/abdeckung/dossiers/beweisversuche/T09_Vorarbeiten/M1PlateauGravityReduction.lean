import korrektur.M1PlateauDeficit
import korrektur.M1PlateauMatterPos

/-!
# M1PlateauGravityReduction — Reduktion beider T09-Bedingungen auf eine reine Feldschranke

Dieses Modul beweist unbedingt (0 `sorry`, nur Standardaxiome), dass **beide** offenen
Bedingungen aus `M1PlateauDeficit.finitePlateauTarget_iff` — sowohl
1. die gleichmäßige Defizitschranke `4 * J4 p u * (E* - H4 p u) ≤ C² / m*²`, als auch
2. die gleichmäßige punktweise untere Feldschranke `√(δ / C) ≤ exp(y(x) / 2)` für
   subkritische Minimierungsfolgen (`E_Q(u) ≤ E* - δ`) —

direkt aus **einer einzigen reinen Gravitationsfeldschranke** folgen:
`E* - (W2 p y + W4 p y) ≤ C * exp(y(x))` (bzw. mit `c ≤ exp(y(x))`).

Hinweis: Die reine Gravitationsfeldschranke (CAP-DEFICIT) selbst sowie die obere
Feldschranke und Straffheit für subkritische Folgen bleiben in T09 weiterhin offen.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau

namespace SSZ.M1

noncomputable section

/-- Punktweise `L²`-Schranke: Ist `0 < c ≤ exp (y.y x)` überall, dann gilt
    `J4 p u ≤ weightedV p u.1.1 u.1.2 / (mstar p ^ 2 * c ^ 2)`. -/
theorem J4_le_weightedV_of_exp_lower (p : Parameters) (u : QuarticDomain p) {c : ℝ}
    (hc : 0 < c) (hlow : ∀ x, c ≤ Real.exp (u.1.2.y x)) :
    J4 p u ≤ weightedV p u.1.1 u.1.2 / (mstar p ^ 2 * c ^ 2) := by
  have hms_pos : 0 < mstar p ^ 2 := by
    unfold mstar
    rw [Real.sq_sqrt (by linarith [p.lamLt])]
    linarith [p.lamLt]
  have hden_pos : 0 < mstar p ^ 2 * c ^ 2 := by positivity
  rw [le_div_iff₀ hden_pos]
  have hJ_int : Integrable (fun x => Real.exp (-4 * u.1.2.y x) * density u.1.1 x) :=
    u.2.1.2.2.1
  have hV_int : Integrable (fun x => Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x)) :=
    u.2.1.2.2.2.1
  have hpt : ∀ x, (mstar p ^ 2 * c ^ 2) * (Real.exp (-4 * u.1.2.y x) * density u.1.1 x) ≤
      Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x) := by
    intro x
    have hρ : 0 ≤ density u.1.1 x := density_nonnegative u.1.1 x
    have hexp_pos : 0 < Real.exp (u.1.2.y x) := Real.exp_pos _
    have hsq : c ^ 2 ≤ Real.exp (2 * u.1.2.y x) := by
      have := sq_le_sq' (by linarith) (hlow x)
      rw [← Real.exp_nat_mul] at this
      simpa [mul_comm] using this
    have hmul_exp : c ^ 2 * Real.exp (-4 * u.1.2.y x) ≤ Real.exp (-2 * u.1.2.y x) := by
      calc c ^ 2 * Real.exp (-4 * u.1.2.y x)
          ≤ Real.exp (2 * u.1.2.y x) * Real.exp (-4 * u.1.2.y x) :=
            mul_le_mul_of_nonneg_right hsq (Real.exp_nonneg _)
        _ = Real.exp (2 * u.1.2.y x + (-4 * u.1.2.y x)) := (Real.exp_add _ _).symm
        _ = Real.exp (-2 * u.1.2.y x) := by ring_nf
    have hpot : mstar p ^ 2 * density u.1.1 x ≤ potential p (density u.1.1 x) :=
      concrete_potential_lower p (density u.1.1 x) hρ
    calc (mstar p ^ 2 * c ^ 2) * (Real.exp (-4 * u.1.2.y x) * density u.1.1 x)
        = (c ^ 2 * Real.exp (-4 * u.1.2.y x)) * (mstar p ^ 2 * density u.1.1 x) := by ring
      _ ≤ Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x) :=
          mul_le_mul hmul_exp hpot (mul_nonneg hms_pos.le hρ) (Real.exp_nonneg _)
  have hint := integral_mono (hJ_int.const_mul (mstar p ^ 2 * c ^ 2)) hV_int hpt
  rw [integral_const_mul] at hint
  have heq : (mstar p ^ 2 * c ^ 2) * J4 p u = J4 p u * (mstar p ^ 2 * c ^ 2) := mul_comm _ _
  exact heq.symm.trans_le hint

/-- Aus der reinen Gravitationsfeldschranke `E* - (W₂(y) + W₄(y)) ≤ C * c`
    (mit `0 < c ≤ exp(y)`) folgt die gleichmäßige Defizitschranke mit der
    expliziten Konstante `B = C² / m*²`. -/
theorem deficit_of_gravity_cap_bound (p : Parameters) (u : QuarticDomain p) {C c : ℝ}
    (hc : 0 < c) (hlow : ∀ x, c ≤ Real.exp (u.1.2.y x))
    (hcap : asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2) ≤ C * c) :
    4 * J4 p u * (asymptoticPlateau p - H4 p u) ≤ C ^ 2 / mstar p ^ 2 := by
  let d := asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2)
  let T := matterT u.1.1 + weightedV p u.1.1 u.1.2
  have hH_split : asymptoticPlateau p - H4 p u = d - T := by
    unfold H4; dsimp only [d, T]; ring
  rw [hH_split]
  have hms_pos : 0 < mstar p ^ 2 := by
    unfold mstar
    rw [Real.sq_sqrt (by linarith [p.lamLt])]
    linarith [p.lamLt]
  have hB_nn : 0 ≤ C ^ 2 / mstar p ^ 2 := by positivity
  by_cases hd_pos : d ≤ 0
  · have hT_pos : 0 < T := matter_term_pos p u
    have hJ_pos : 0 < J4 p u := concrete_J_positive p u
    have hneg : 4 * J4 p u * (d - T) ≤ 0 := by
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
    exact hneg.trans hB_nn
  · push Not at hd_pos
    refine deficit_of_matter_weighted_bound p u ?_
    have hCc_pos : 0 < C * c := lt_of_lt_of_le hd_pos hcap
    have hd_sq : d ^ 2 ≤ C ^ 2 * c ^ 2 := by
      have := sq_le_sq' (by linarith) hcap
      simpa [mul_pow] using this
    have hJ_le : J4 p u ≤ weightedV p u.1.1 u.1.2 / (mstar p ^ 2 * c ^ 2) :=
      J4_le_weightedV_of_exp_lower p u hc hlow
    have hT_ge_V : weightedV p u.1.1 u.1.2 ≤ T := by
      dsimp only [T]
      have hT_nn : 0 ≤ matterT u.1.1 := integral_nonneg fun x =>
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    have hJ_le_T : J4 p u ≤ T / (mstar p ^ 2 * c ^ 2) :=
      hJ_le.trans (div_le_div_of_nonneg_right hT_ge_V (by positivity))
    calc J4 p u * d ^ 2
        ≤ (T / (mstar p ^ 2 * c ^ 2)) * (C ^ 2 * c ^ 2) :=
          mul_le_mul hJ_le_T hd_sq (sq_nonneg _) (div_nonneg (matter_term_pos p u).le (by positivity))
      _ = (C ^ 2 / mstar p ^ 2) * T := by
          field_simp [hms_pos.ne', hc.ne']

/-- Aus derselben Gravitationsfeldschranke folgt sofort die gleichmäßige untere
    Feldschranke `√(δ / C) ≤ exp(y(x) / 2)` für jedes subkritische Profil
    `quarticFunctional p Q u ≤ E* - δ`. -/
theorem uniform_exp_half_lower_of_gravity_cap_bound (p : Parameters) {Q C δ c : ℝ}
    (u : QuarticDomain p) (hC : 0 < C)
    (hlow : ∀ x, c ≤ Real.exp (u.1.2.y x))
    (hcap : asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2) ≤ C * c)
    (hsub : quarticFunctional p Q u ≤ asymptoticPlateau p - δ) :
    ∀ x, Real.sqrt (δ / C) ≤ Real.exp (u.1.2.y x / 2) := by
  have hK_nn : 0 ≤ Q ^ 2 / (4 * J4 p u) :=
    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (concrete_J_positive p u).le)
  have hT_nn : 0 ≤ matterT u.1.1 := integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hV_nn : 0 ≤ weightedV p u.1.1 u.1.2 := (weightedV_pos p u).le
  have hW_le : W2 p u.1.2 + W4 p u.1.2 ≤ quarticFunctional p Q u := by
    rw [concrete_energy_identity p Q u]
    unfold energy H4
    linarith
  have hc_ge : δ / C ≤ c := by
    rw [div_le_iff₀ hC]
    linarith
  intro x
  have hsq : δ / C ≤ Real.exp (u.1.2.y x) := hc_ge.trans (hlow x)
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hrhs : Real.sqrt (Real.exp (u.1.2.y x)) = Real.exp (u.1.2.y x / 2) := by
    have : u.1.2.y x = 2 * (u.1.2.y x / 2) := by ring
    conv_lhs => rw [this, show (2 : ℝ) * (u.1.2.y x / 2) = (u.1.2.y x / 2) + (u.1.2.y x / 2) by ring,
      Real.exp_add, ← sq]
    exact Real.sqrt_sq (Real.exp_nonneg _)
  rwa [hrhs] at hsqrt

/-- Gesamtreduktion von `FinitePlateauTarget p`:
    Eine einzige gleichmäßige Gravitationsfeldschranke (CAP-DEFICIT) zusammen mit
    der Existenz subkritischer Minimierer (unter Nutzung der daraus folgenden
    unteren Feldschranke) schließt `FinitePlateauTarget p` vollständig ab. -/
theorem finitePlateauTarget_of_gravity_cap_bound (p : Parameters) {C : ℝ}
    (hcap : ∀ u : QuarticDomain p, ∃ c : ℝ, 0 < c ∧
      (∀ x, c ≤ Real.exp (u.1.2.y x)) ∧
      asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2) ≤ C * c)
    (hsubmin : ∀ Q > 0, quarticInfimum p Q < asymptoticPlateau p →
      ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u) :
    FinitePlateauTarget p := by
  rw [finitePlateauTarget_iff]
  refine ⟨⟨C ^ 2 / mstar p ^ 2, fun u => ?_⟩, hsubmin⟩
  obtain ⟨c, hc, hlow, hbd⟩ := hcap u
  exact deficit_of_gravity_cap_bound p u hc hlow hbd

end

end SSZ.M1
