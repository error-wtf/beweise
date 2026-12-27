import V27Plateau
open SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau SSZ.M1
namespace SSZ.V28
noncomputable section
variable (p : Parameters)
def gap (u : QuarticDomain p) := 4 * J4 p u * (asymptoticPlateau p - H4 p u)
def ceiling := sSup (Set.range (gap p))
def critical := Real.sqrt (ceiling p)

theorem at_charge {Q : ℝ} (hQ : 0 < Q) :
    quarticInfimum p Q = asymptoticPlateau p ↔ ∀ u, gap p u ≤ Q^2 := by
  apply PlateauCriterion.threshold _ _ (concrete_J_positive p) _ _ _ _
    (quarticInfimum_le_asymptoticPlateau p hQ)
  intro b
  have hw := quarticInfimum_witness p hQ
  constructor
  · exact fun hb u => (hb.trans (hw.1 u)).trans_eq (concrete_energy_identity p Q u)
  · intro h
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u,hu⟩ := hw.2 ε hε
    have hb := (h u).trans_eq (concrete_energy_identity p Q u).symm
    linarith

theorem positive_gap : ∃ u, (asymptoticPlateau p / p.m)^2 < gap p u := by
  have h := div_pos (asymptoticPlateau_pos p) p.mPos
  by_contra! hle
  have he := (at_charge p h).mpr hle
  have ht := quarticInfimum_lt_mQ p h
  rw [he] at ht
  have hm := p.mPos
  field_simp at ht
  linarith

variable (hb : BddAbove (Set.range (gap p)))
include hb
theorem critical_sq : critical p ^ 2 = ceiling p := by
  obtain ⟨u,hu⟩ := positive_gap p
  exact Real.sq_sqrt ((sq_nonneg _).trans (hu.le.trans (le_csSup hb ⟨u,rfl⟩)))

theorem critical_gt : asymptoticPlateau p / p.m < critical p := by
  obtain ⟨u,hu⟩ := positive_gap p
  have h : (asymptoticPlateau p / p.m)^2 < ceiling p := hu.trans_le (le_csSup hb ⟨u,rfl⟩)
  nlinarith [critical_sq p hb, show 0 ≤ critical p from Real.sqrt_nonneg _]

theorem saturated {Q : ℝ} (hQ : 0 < Q) :
    quarticInfimum p Q = asymptoticPlateau p ↔ critical p ≤ Q := by
  rw [at_charge p hQ]
  constructor
  · intro h
    obtain ⟨u,_⟩ := positive_gap p
    have hle : ceiling p ≤ Q^2 := csSup_le ⟨_,u,rfl⟩ (by rintro _ ⟨v,rfl⟩; exact h v)
    nlinarith [critical_sq p hb]
  · intro h u
    have hu : gap p u ≤ ceiling p := le_csSup hb ⟨u,rfl⟩
    rw [← critical_sq p hb] at hu
    exact hu.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)

theorem above {Q : ℝ} (h : critical p < Q) :
    ¬ ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u := by
  have hc := (div_pos (asymptoticPlateau_pos p) p.mPos).trans (critical_gt p hb)
  have he := (saturated p hb hc).mpr le_rfl
  have he' := (saturated p hb (hc.trans h)).mpr h.le
  exact concrete_plateau_no_minimum p _ _ _ hc h
    (he ▸ quarticInfimum_witness p hc) (he' ▸ quarticInfimum_witness p (hc.trans h))

theorem excess (Q : ℝ) (u : QuarticDomain p) :
    Q^2 - critical p ^ 2 ≤ 4 * J4 p u * (quarticFunctional p Q u - asymptoticPlateau p) := by
  have hj := concrete_J_positive p u
  have hu : gap p u ≤ ceiling p := le_csSup hb ⟨u,rfl⟩
  rw [critical_sq p hb, concrete_energy_identity]
  unfold energy
  unfold gap at hu
  field_simp
  nlinarith

theorem endpoint (u : QuarticDomain p) :
    SSZPaper.GlobalMinimum (quarticFunctional p (critical p)) u ↔ gap p u = ceiling p := by
  have hc := (div_pos (asymptoticPlateau_pos p) p.mPos).trans (critical_gt p hb)
  have hw := quarticInfimum_witness p hc
  rw [(saturated p hb hc).mpr le_rfl] at hw
  have hj := concrete_J_positive p u
  have id : 4 * J4 p u * (quarticFunctional p (critical p) u - asymptoticPlateau p) =
      ceiling p - gap p u := by
    rw [concrete_energy_identity]
    unfold gap energy
    rw [critical_sq p hb]
    field_simp
    ring
  constructor
  · intro hm
    have le : quarticFunctional p (critical p) u ≤ asymptoticPlateau p := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨v,hv⟩ := hw.2 ε hε
      exact (hm v).trans hv.le
    rw [le_antisymm le (hw.1 u)] at id
    linarith
  · intro he v
    rw [he, sub_self] at id
    have eq := (mul_eq_zero.mp id).resolve_left (by positivity)
    rw [sub_eq_zero.mp eq]
    exact hw.1 v

open Filter Topology
theorem escape {Q : ℝ} (h : critical p < Q) (u : ℕ → QuarticDomain p)
    (hu : Tendsto (fun n => quarticFunctional p Q (u n)) atTop (𝓝 (quarticInfimum p Q))) :
    Tendsto (fun n => J4 p (u n)) atTop atTop := by
  have hc := (div_pos (asymptoticPlateau_pos p) p.mPos).trans (critical_gt p hb)
  have hQ := hc.trans h
  have hw := quarticInfimum_witness p hQ
  rw [(saturated p hb hQ).mpr h.le] at hu hw
  refine tendsto_atTop.2 fun b => ?_
  have ht := (hu.sub_const (asymptoticPlateau p)).const_mul (4*b)
  rw [sub_self,mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < Q^2 - critical p ^ 2 by nlinarith))] with n hn
  change 4*b*(quarticFunctional p Q (u n) - asymptoticPlateau p) < _ at hn
  by_contra! hlt
  exact (not_lt.mpr ((excess p hb Q (u n)).trans
    (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr (hw.1 (u n)))))) hn
end
open Filter Topology
variable (p : Parameters)
theorem charge_comparison (Q R : ℝ) (u : QuarticDomain p) :
    4 * J4 p u * (quarticFunctional p R u - quarticFunctional p Q u) = R^2 - Q^2 := by
  have hj := concrete_J_positive p u
  rw [concrete_energy_identity, concrete_energy_identity]
  unfold energy
  field_simp
  ring

theorem sublevel_bound {a : ℝ} (ha : a < asymptoticPlateau p) :
    ∃ B : ℝ, ∀ Q : ℝ, ∀ u : QuarticDomain p, quarticFunctional p Q u ≤ a → J4 p u ≤ B := by
  obtain ⟨_,⟨R,hR,rfl⟩,hr⟩ := exists_lt_of_lt_csSup (s := {e : ℝ | ∃ Q > 0, e = quarticInfimum p Q}) ⟨_,1,one_pos,rfl⟩ ha
  refine ⟨R^2 / (4 * (quarticInfimum p R - a)),fun Q u hu => ?_⟩
  have hj := concrete_J_positive p u
  have hl := (quarticInfimum_witness p hR).1 u
  apply (le_div_iff₀ (by linarith : 0 < 4 * (quarticInfimum p R - a))).mpr
  nlinarith [charge_comparison p Q R u, mul_le_mul_of_nonneg_left
    (sub_le_sub hl hu) hj.le, sq_nonneg Q]

theorem escape_forces_plateau {Q : ℝ} (hQ : 0 < Q) (u : ℕ → QuarticDomain p)
    (hu : Tendsto (fun n => quarticFunctional p Q (u n)) atTop (𝓝 (quarticInfimum p Q)))
    (hj : Tendsto (fun n => J4 p (u n)) atTop atTop) :
    quarticInfimum p Q = asymptoticPlateau p := by
  by_contra hn
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_of_le_of_ne (quarticInfimum_le_asymptoticPlateau p hQ) hn)
  obtain ⟨B,hB⟩ := sublevel_bound p ha'
  obtain ⟨n,h1,h2⟩ := ((hu.eventually (gt_mem_nhds ha)).and (hj.eventually (eventually_gt_atTop B))).exists
  exact (not_lt.mpr (hB Q (u n) (le_of_lt h1))) h2
end SSZ.V28
