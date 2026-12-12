import korrektur.M1Subadditivitaet
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

open SSZPaper (chargeTerm InfimumWitness)

def portion (Q a b : ℝ) := Q*a/(a+b)

theorem portion_add (Q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    portion Q a b + portion Q b a = Q := by
  unfold portion
  rw [add_comm b a, ← add_div, ← mul_add, mul_div_cancel_right₀ _ (by positivity)]

theorem charge_remainder (Q q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    chargeTerm q a + chargeTerm (Q-q) b - chargeTerm Q (a+b) =
      (a+b)/(4*a*b)*(q-portion Q a b)^2 := by
  unfold chargeTerm portion
  field_simp
  ring

theorem portion_optimal (Q q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    chargeTerm Q (a+b) ≤ chargeTerm q a + chargeTerm (Q-q) b ∧
    (chargeTerm q a + chargeTerm (Q-q) b = chargeTerm Q (a+b) ↔ q = portion Q a b) := by
  have h := charge_remainder Q q ha hb
  have hc : 0 < (a+b)/(4*a*b) := by positivity
  constructor
  · exact sub_nonneg.mp (h.symm ▸ mul_nonneg hc.le (sq_nonneg _))
  · rw [← sub_eq_zero,h,mul_eq_zero,or_iff_right hc.ne',sq_eq_zero_iff,sub_eq_zero]

theorem charge_split (Q : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    chargeTerm (portion Q a b) a + chargeTerm (portion Q b a) b = chargeTerm Q (a+b) := by
  have h := (portion_optimal Q (portion Q a b) ha hb).2.mpr rfl
  rwa [show Q - portion Q a b = portion Q b a by linarith [portion_add Q ha hb]] at h

def massJ {p : Parameters} (u : QuarticDomain p) := weightedNorm u.1.1 u.1.2

def localPart (p : Parameters) (u : QuarticDomain p) :=
  matterT u.1.1 + weightedV p u.1.1 u.1.2 + W2 p u.1.2 + W4 p u.1.2

theorem energy_parts (p : Parameters) (Q : ℝ) (u : QuarticDomain p) :
    quarticFunctional p Q u = chargeTerm Q (massJ u) + localPart p u := by
  unfold quarticFunctional quarticEnergy gravityEnergy chargeTerm massJ localPart
  ring

theorem charge_limit (Q : ℝ) {a : ℝ} (ha : 0 < a) {f : ℕ → ℝ}
    (h : Tendsto f atTop (𝓝 a)) :
    Tendsto (fun n => chargeTerm Q (f n)) atTop (𝓝 (chargeTerm Q a)) :=
  tendsto_const_nhds.div (h.const_mul 4) (by positivity)

theorem no_local_split (p : Parameters) {Q e a b : ℝ} (hQ : 0 < Q)
    (ha : 0 < a) (hb : 0 < b) (s u v : ℕ → QuarticDomain p)
    (hs : MinimizingSequence (quarticFunctional p Q) e s)
    (hj : Tendsto (fun n => massJ (s n)) atTop (𝓝 (a+b)))
    (hu : Tendsto (fun n => massJ (u n)) atTop (𝓝 a))
    (hv : Tendsto (fun n => massJ (v n)) atTop (𝓝 b))
    {err : ℕ → ℝ} (he : Tendsto err atTop (𝓝 0))
    (hl : ∀ᶠ n in atTop, localPart p (u n) + localPart p (v n) ≤ localPart p (s n) + err n) :
    False := by
  have h1 : 0 < portion Q a b := by unfold portion; positivity
  have h2 : 0 < portion Q b a := by unfold portion; positivity
  obtain ⟨x,hx,_⟩ := quartic_strict_binding p h1
  obtain ⟨y,hy,_⟩ := quartic_strict_binding p h2
  have hi : InfimumWitness (quarticFunctional p (portion Q a b + portion Q b a)) e := by
    rw [portion_add Q ha hb]
    exact hs.1
  have lt := quartic_strict_subadditivity p h1 h2 hx hy hi
  have lim := ((hs.2.sub (charge_limit Q (add_pos ha hb) hj)).add
    ((charge_limit (portion Q a b) ha hu).add (charge_limit (portion Q b a) hb hv))).add he
  rw [charge_split Q ha hb,sub_add_cancel,add_zero] at lim
  apply (not_le.mpr lt)
  apply ge_of_tendsto lim
  filter_upwards [hl] with n hn
  have k := add_le_add (hx.1 (u n)) (hy.1 (v n))
  simp only [energy_parts] at k ⊢
  linarith

end SSZ.M1
#print axioms SSZ.M1.portion_add
#print axioms SSZ.M1.charge_remainder
#print axioms SSZ.M1.portion_optimal
#print axioms SSZ.M1.charge_split
#print axioms SSZ.M1.energy_parts
#print axioms SSZ.M1.charge_limit
#print axioms SSZ.M1.no_local_split
