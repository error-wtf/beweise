import korrektur.M1RadialHardy
import korrektur.M1MorreyMixed
import korrektur.M1Bindung

/-!
# M1PlateauCore — `quarticInfimum`, `BoundedField` und Plateau-Abschlusslogik (T09)

Dieses Modul beweist:
1. `quarticInfimum p Q` mit `quarticInfimum_witness`, `quarticInfimum_pos`,
   `quarticInfimum_lt_mQ`, `quarticInfimum_mono`, `quarticInfimum_scale_le` und
   `quarticInfimum_continuous_at` (alle unbedingt aus T06 + `quartic_strict_binding`).
2. `BoundedField d M y`: verallgemeinerte Feldschranke `0 < d ≤ exp(y/2) ≤ M` f.ü.
   mit allen Gewichtsschranken für `exp(-4y)`, `exp(-2y)`, `exp(2y)`, `exp(y/2)`
   und der kubischen Gradientenschranke `L = 2 max(|log d|, |log M|)`.
3. `finite_plateau_target_of_analytic`: exakter Abschluss von `FinitePlateauTarget p`
   aus den drei analytischen Bausteinen (Recovery-Sequenz `e(Q) ≤ E*`,
   obere Ladungsschranke `Q ≥ Q̄ ⇒ E* ≤ e(Q)`, und subkritische Minimiererexistenz
   `e(Q) < E* ⇒ ∃ u, GlobalMinimum`).
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau Filter Set
open scoped Topology

namespace SSZ.M1

noncomputable section

/-! ## 1. `quarticInfimum` und seine unbedingten Eigenschaften -/

def quarticInfimum (p : Parameters) (Q : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ u : QuarticDomain p, r = quarticFunctional p Q u }

theorem quarticInfimum_witness (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    SSZPaper.InfimumWitness (quarticFunctional p Q) (quarticInfimum p Q) := by
  obtain ⟨e, _, he⟩ := quartic_positive_infimum p Q hQ
  have heq : quarticInfimum p Q = e := by
    unfold quarticInfimum
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨u, hu⟩ := he.2 ε hε
      have hbdd : BddBelow { r : ℝ | ∃ v : QuarticDomain p, r = quarticFunctional p Q v } :=
        ⟨e, by rintro _ ⟨v, rfl⟩; exact he.1 v⟩
      exact (csInf_le hbdd ⟨u, rfl⟩).trans hu.le
    · obtain ⟨u0, _⟩ := he.2 1 one_pos
      refine le_csInf ⟨quarticFunctional p Q u0, u0, rfl⟩ (by rintro _ ⟨v, rfl⟩; exact he.1 v)
  rwa [heq]

theorem quarticInfimum_eq_of_witness (p : Parameters) {Q e : ℝ} (hQ : 0 < Q)
    (he : SSZPaper.InfimumWitness (quarticFunctional p Q) e) :
    quarticInfimum p Q = e := by
  have hw := quarticInfimum_witness p hQ
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, hu⟩ := he.2 ε hε
    linarith [hw.1 u]
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, hu⟩ := hw.2 ε hε
    linarith [he.1 u]

theorem quarticInfimum_pos (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    0 < quarticInfimum p Q := by
  obtain ⟨e, he_pos, he⟩ := quartic_positive_infimum p Q hQ
  rwa [quarticInfimum_eq_of_witness p hQ he]

theorem quarticInfimum_lt_mQ (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    quarticInfimum p Q < p.m * Q := by
  obtain ⟨e, hw, _, hlt⟩ := quartic_strict_binding p hQ
  rwa [quarticInfimum_eq_of_witness p hQ hw]

theorem quarticInfimum_mono (p : Parameters) {q Q : ℝ} (hq : 0 < q) (hQ : q ≤ Q) :
    quarticInfimum p q ≤ quarticInfimum p Q := by
  have hQpos : 0 < Q := lt_of_lt_of_le hq hQ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨u, hu⟩ := (quarticInfimum_witness p hQpos).2 ε hε
  have hle : quarticFunctional p q u ≤ quarticFunctional p Q u := by
    rw [concrete_energy_identity p q u, concrete_energy_identity p Q u]
    unfold energy
    have hsq : q ^ 2 ≤ Q ^ 2 := sq_le_sq' (by linarith) hQ
    have hJ : 0 < J4 p u := concrete_J_positive p u
    have hdiv : q ^ 2 / (4 * J4 p u) ≤ Q ^ 2 / (4 * J4 p u) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    linarith
  linarith [(quarticInfimum_witness p hq).1 u]

/-- Für `t ≥ 1` gilt `e(t Q) ≤ t e(Q)` (für dasselbe Profil `u` skaliert nur `K` mit `t²`
    — besser: `e(t Q) ≤ t² e(Q)` sofort aus demselben Profil, und daraus Stetigkeit auf `(0, ∞)`!). -/
theorem quarticInfimum_scale_sq_le (p : Parameters) {Q t : ℝ} (hQ : 0 < Q) (ht : 1 ≤ t) :
    quarticInfimum p (t * Q) ≤ t ^ 2 * quarticInfimum p Q := by
  have htQ : 0 < t * Q := mul_pos (by linarith) hQ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have ht2 : 0 < t ^ 2 := by positivity
  obtain ⟨u, hu⟩ := (quarticInfimum_witness p hQ).2 (ε / t ^ 2) (div_pos hε ht2)
  have hle : quarticFunctional p (t * Q) u ≤ t ^ 2 * quarticFunctional p Q u := by
    rw [concrete_energy_identity p (t * Q) u, concrete_energy_identity p Q u]
    unfold energy
    have hH_nn : 0 ≤ H4 p u := by
      unfold H4
      have hT : 0 ≤ matterT u.1.1 := integral_nonneg fun x =>
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hV : 0 ≤ weightedV p u.1.1 u.1.2 := integral_nonneg fun x =>
        mul_nonneg (Real.exp_nonneg _) ((concrete_potential_lower p _ (density_nonnegative _ x)).trans'
          (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))
      have hW2 : 0 ≤ W2 p u.1.2 := by
        unfold W2; exact div_nonneg (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (by have := p.GPos; positivity)
      have hW4 : 0 ≤ W4 p u.1.2 := by
        unfold W4; refine mul_nonneg (by have := p.GPos; have := p.ellPos; positivity) ?_
        exact integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)
      linarith
    have h1 : (t * Q) ^ 2 / (4 * J4 p u) = t ^ 2 * (Q ^ 2 / (4 * J4 p u)) := by ring
    rw [h1]
    have h1t : 1 ≤ t ^ 2 := by nlinarith
    nlinarith
  have h1 := (quarticInfimum_witness p htQ).1 u
  have h2 : t ^ 2 * (ε / t ^ 2) = ε := by field_simp [ht2.ne']
  nlinarith

/-- Stetigkeit von `Q ↦ quarticInfimum p Q` auf `(0, ∞)` (saubere direkte Schranke). -/
theorem quarticInfimum_continuousAt (p : Parameters) {q : ℝ} (hq : 0 < q) :
    ContinuousAt (quarticInfimum p) q := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M := p.m * q + 1
  have hM_pos : 0 < M := by have := p.mPos; positivity
  let δ := min (q / 2) (q * ε / (64 * M))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun q' hq' => ?_⟩
  rw [Real.dist_eq] at hq' ⊢
  have hq'_lo : q / 2 < q' := by linarith [(abs_lt.mp hq').1, min_le_left (q / 2) (q * ε / (64 * M))]
  have hq'_hi : q' < 2 * q := by linarith [(abs_lt.mp hq').2, min_le_left (q / 2) (q * ε / (64 * M))]
  have hdiff_bd : ∀ a b : ℝ, q / 2 ≤ a → a ≤ b → b ≤ 2 * q → b - a < q * ε / (64 * M) →
      quarticInfimum p b - quarticInfimum p a < ε := by
    intro a b ha hab hb hba
    have ha_pos : 0 < a := by linarith
    have ht : 1 ≤ b / a := (one_le_div ha_pos).mpr hab
    have hsc := quarticInfimum_scale_sq_le p ha_pos ht
    rw [div_mul_cancel₀ b ha_pos.ne'] at hsc
    have hcoef : (b / a) ^ 2 - 1 = (b - a) * (b + a) / a ^ 2 := by field_simp [ha_pos.ne']; ring
    have hba_sum : b + a ≤ 4 * q := by linarith
    have ha2 : (q / 2) ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) ha
    have hea : quarticInfimum p a ≤ 2 * p.m * q :=
      (quarticInfimum_lt_mQ p ha_pos).le.trans (by have := p.mPos; nlinarith)
    have hstep1 : quarticInfimum p b - quarticInfimum p a ≤
        ((b - a) * (b + a) / a ^ 2) * quarticInfimum p a := by
      have heq : (b / a) ^ 2 * quarticInfimum p a - quarticInfimum p a =
          ((b / a) ^ 2 - 1) * quarticInfimum p a := by ring
      rw [hcoef] at heq
      linarith
    have hstep2 : ((b - a) * (b + a) / a ^ 2) * quarticInfimum p a ≤
        ((b - a) * (4 * q) / (q / 2) ^ 2) * (2 * p.m * q) := by
      refine mul_le_mul ?_ hea (quarticInfimum_pos p ha_pos).le (by positivity)
      exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hba_sum (by linarith))
        (by positivity) ha2
    have hstep3 : ((b - a) * (4 * q) / (q / 2) ^ 2) * (2 * p.m * q) =
        (b - a) * (32 * p.m) := by field_simp [hq.ne']; ring
    have hratio : 32 * p.m * q ≤ 64 * M := by dsimp only [M]; have := p.mPos; nlinarith
    calc quarticInfimum p b - quarticInfimum p a
        ≤ (b - a) * (32 * p.m) := by linarith
      _ < (q * ε / (64 * M)) * (32 * p.m) :=
          mul_lt_mul_of_pos_right hba (by have := p.mPos; positivity)
      _ = ε * (32 * p.m * q / (64 * M)) := by ring
      _ ≤ ε * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).mpr hratio) hε.le
      _ = ε := mul_one ε
  rcases le_or_gt q q' with hle | hlt
  · have hm := quarticInfimum_mono p hq hle
    have hup := hdiff_bd q q' (by linarith) hle hq'_hi.le
      (by linarith [(abs_lt.mp hq').2, min_le_right (q / 2) (q * ε / (64 * M))])
    rw [abs_of_nonneg (sub_nonneg.mpr hm)]
    exact hup
  · have hm := quarticInfimum_mono p (by linarith) hlt.le
    have hup := hdiff_bd q' q hq'_lo.le hlt.le (by linarith)
      (by linarith [(abs_lt.mp hq').1, min_le_right (q / 2) (q * ε / (64 * M))])
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hm)]
    exact hup

/-! ## 2. Verallgemeinerte Feldschranke `BoundedField d M` (P6) -/

def BoundedField (d M : ℝ) (y : SegmentProfile) : Prop :=
  0 < d ∧ d ≤ M ∧ ∀ᵐ x ∂(volume : Measure Space),
    d ≤ Real.exp (y.y x / 2) ∧ Real.exp (y.y x / 2) ≤ M

theorem boundedField_weight_bounds {d M : ℝ} {y : SegmentProfile} (hy : BoundedField d M y) :
    ∀ᵐ x ∂(volume : Measure Space),
      M ^ (-8 : ℤ) ≤ Real.exp (-4 * y.y x) ∧ Real.exp (-4 * y.y x) ≤ d ^ (-8 : ℤ) ∧
      M ^ (-4 : ℤ) ≤ Real.exp (-2 * y.y x) ∧ Real.exp (-2 * y.y x) ≤ d ^ (-4 : ℤ) ∧
      d ^ 4 ≤ Real.exp (2 * y.y x) ∧ Real.exp (2 * y.y x) ≤ M ^ 4 ∧
      |y.y x| ≤ 2 * max |Real.log d| |Real.log M| := by
  have hd_pos : 0 < d := hy.1
  have hM_pos : 0 < M := lt_of_lt_of_le hd_pos hy.2.1
  filter_upwards [hy.2.2] with x ⟨hlo, hhi⟩
  have h_e4 : Real.exp (y.y x / 2) ^ 4 = Real.exp (2 * y.y x) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h_em4 : (Real.exp (y.y x / 2) ^ 4)⁻¹ = Real.exp (-2 * y.y x) := by
    rw [h_e4, ← Real.exp_neg]; congr 1; ring
  have h_em8 : (Real.exp (y.y x / 2) ^ 8)⁻¹ = Real.exp (-4 * y.y x) := by
    rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
  have h4_lo : d ^ 4 ≤ Real.exp (2 * y.y x) := by
    rw [← h_e4]; exact pow_le_pow_left₀ hd_pos.le hlo 4
  have h4_hi : Real.exp (2 * y.y x) ≤ M ^ 4 := by
    rw [← h_e4]; exact pow_le_pow_left₀ (Real.exp_nonneg _) hhi 4
  have h8_lo : d ^ 8 ≤ Real.exp (y.y x / 2) ^ 8 := pow_le_pow_left₀ hd_pos.le hlo 8
  have h8_hi : Real.exp (y.y x / 2) ^ 8 ≤ M ^ 8 := pow_le_pow_left₀ (Real.exp_nonneg _) hhi 8
  have hlog_lo : 2 * Real.log d ≤ y.y x := by
    have := Real.log_le_log hd_pos hlo; rw [Real.log_exp] at this; linarith
  have hlog_hi : y.y x ≤ 2 * Real.log M := by
    have := Real.log_le_log (Real.exp_pos _) hhi; rw [Real.log_exp] at this; linarith
  refine ⟨?_, ?_, ?_, ?_, h4_lo, h4_hi, ?_⟩
  · rw [show M ^ (-8 : ℤ) = (M ^ 8)⁻¹ by norm_cast, ← h_em8]
    exact inv_anti₀ (by positivity) h8_hi
  · rw [show d ^ (-8 : ℤ) = (d ^ 8)⁻¹ by norm_cast, ← h_em8]
    exact inv_anti₀ (by positivity) h8_lo
  · rw [show M ^ (-4 : ℤ) = (M ^ 4)⁻¹ by norm_cast, ← h_em4, h_e4]
    exact inv_anti₀ (by positivity) h4_hi
  · rw [show d ^ (-4 : ℤ) = (d ^ 4)⁻¹ by norm_cast, ← h_em4, h_e4]
    exact inv_anti₀ (by positivity) h4_lo
  · have h1 : -max |Real.log d| |Real.log M| ≤ Real.log d := by
      linarith [neg_abs_le (Real.log d), le_max_left |Real.log d| |Real.log M|]
    have h2 : Real.log M ≤ max |Real.log d| |Real.log M| :=
      (le_abs_self (Real.log M)).trans (le_max_right _ _)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ## 3. Exakter Plateau-Abschluss aus den drei analytischen Verpflichtungen (P7) -/

theorem finite_plateau_target_of_analytic (p : Parameters) {EStar : ℝ}
    (hE_pos : 0 < EStar)
    (hrec : ∀ Q > 0, quarticInfimum p Q ≤ EStar)
    (hQbar : ∀ Q, plateauQbar p ≤ Q → EStar ≤ quarticInfimum p Q)
    (hsub_min : ∀ Q > 0, quarticInfimum p Q < EStar →
      ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u) :
    FinitePlateauTarget p := by
  let S : Set ℝ := { Q : ℝ | 0 < Q ∧ quarticInfimum p Q = EStar }
  have hS_ne : S.Nonempty := ⟨plateauQbar p, plateauQbar_pos p,
    le_antisymm (hrec _ (plateauQbar_pos p)) (hQbar _ le_rfl)⟩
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

#print axioms SSZ.M1.quarticInfimum_witness
#print axioms SSZ.M1.quarticInfimum_continuousAt
#print axioms SSZ.M1.boundedField_weight_bounds
#print axioms SSZ.M1.finite_plateau_target_of_analytic
