import korrektur.M1Maskenpaar
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def chargeFloor (Q E : ℝ) := Q^2/(4*E)

theorem mass_floor (p : Parameters) {Q E : ℝ} (hE : 0 < E)
    (s : QuarticDomain p) (h : quarticFunctional p Q s ≤ E) : chargeFloor Q E ≤ massJ s := by
  have hj : 0 < massJ s := s.2.1.2.1
  have hl : 0 ≤ localPart p s := by
    rw [← (site_integral p s).2]
    exact integral_nonneg (site_nn p s)
  rw [energy_parts,SSZPaper.chargeTerm] at h
  have hh := (div_le_iff₀ (by positivity : 0 < 4*massJ s)).mp
    (show Q^2/(4*massJ s) ≤ E by linarith)
  rw [chargeFloor,div_le_iff₀ (by positivity)]
  linarith

theorem charge_loss {Q a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : a/2 ≤ b)
    (hs : a ≤ d) {z : ℝ} (hz : 0 ≤ z) (hj : d-b ≤ z) :
    SSZPaper.chargeTerm Q b - SSZPaper.chargeTerm Q d ≤ Q^2/(2*a^2)*z := by
  have hd0 : 0 < d := ha.trans_le hs
  have hprod : 2*a^2 ≤ 4*b*d := by
    nlinarith only [mul_le_mul hd hs ha.le hb.le]
  calc
    _ = Q^2/(4*b*d)*(d-b) := by unfold SSZPaper.chargeTerm; field_simp
    _ ≤ Q^2/(4*b*d)*z := mul_le_mul_of_nonneg_left hj (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hprod) hz

theorem removal_cost (p : Parameters) {Q e : ℝ} (hQ : 0 < Q)
    (s u : ℕ → QuarticDomain p) (hs : MinimizingSequence (quarticFunctional p Q) e s)
    {z err loss : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 0)) (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 0 ≤ z n ∧ 0 ≤ loss n ∧ massJ (s n)-massJ (u n) ≤ z n ∧
      localPart p (u n)+loss n ≤ localPart p (s n)+err n) :
    Tendsto loss atTop (𝓝 0) := by
  let E := |e|+1
  have hE : 0 < E := by unfold E; positivity
  let a := chargeFloor Q E
  have ha : 0 < a := by unfold a chargeFloor; positivity
  have hu := ((hs.2.sub_const e).add he).add (hz.const_mul (Q^2/(2*a^2)))
  rw [sub_self,add_zero,mul_zero,add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu (h.mono fun _ k => k.2.1) ?_
  filter_upwards [h,hs.2.eventually (gt_mem_nhds (show e < E by unfold E; linarith [le_abs_self e])),
    hz.eventually (gt_mem_nhds (half_pos ha))] with n hn hnE hnz
  have h1 : a ≤ massJ (s n) := mass_floor p hE _ (le_of_lt hnE)
  have h2 : a/2 ≤ massJ (u n) := by
    change z n < a/2 at hnz
    linarith [hn.2.2.1]
  have hc := charge_loss (Q := Q) ha (show 0 < massJ (u n) from (u n).2.1.2.1)
    h2 h1 hn.1 hn.2.2.1
  have hk := hs.1.1 (u n)
  change loss n ≤ quarticFunctional p Q (s n) - e + err n + Q^2/(2*a^2)*z n
  rw [energy_parts] at hk ⊢
  linarith only [hk,hc,hn.2.2.2]

theorem vanishing_charge_piece (p : Parameters) {Q e : ℝ} (hQ : 0 < Q)
    (s u v : ℕ → QuarticDomain p) (hs : MinimizingSequence (quarticFunctional p Q) e s)
    (hv : Tendsto (fun n => massJ (v n)) atTop (𝓝 0))
    {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |massJ (u n)+massJ (v n)-massJ (s n)| ≤ err n ∧
      localPart p (u n)+localPart p (v n) ≤ localPart p (s n)+err n) :
    Tendsto (fun n => localPart p (v n)) atTop (𝓝 0) := by
  have hz := hv.add he
  rw [add_zero] at hz
  apply removal_cost p hQ s u hs hz he
  filter_upwards [h] with n hn
  have hp : 0 < massJ (v n) := (v n).2.1.2.1
  have hl : 0 ≤ localPart p (v n) := by
    rw [← (site_integral p _).2]
    exact integral_nonneg (site_nn p _)
  exact ⟨add_nonneg hp.le ((abs_nonneg _).trans hn.1), hl, by linarith [(abs_le.mp hn.1).1],hn.2⟩

end SSZ.M1
#print axioms SSZ.M1.mass_floor
#print axioms SSZ.M1.charge_loss
#print axioms SSZ.M1.removal_cost
#print axioms SSZ.M1.vanishing_charge_piece
