import korrektur.M1DirekteSchranke
import korrektur.M1T02

noncomputable section
open MeasureTheory Filter SSZPaper.Korrektur.Analytic
open scoped Topology
namespace SSZ.M1

/-- Auf dem kleinen Energieniveau ist auch die ungewichtete vierte Potenz integrierbar. -/
theorem low_energy_fourth (p : Parameters) (Q : ℝ) (u : QuarticDomain p)
    (hu : quarticFunctional p Q u ≤ 1/(8*(2*directC p))) :
    Integrable (fun x => (fieldGradientSq u.1.2 x)^2) ∧
    (∫ x, (fieldGradientSq u.1.2 x)^2) ≤
      16*(8*Real.pi*p.G/p.ell^2)*quarticFunctional p Q u := by
  let y := u.1.2
  have hw : Integrable (fun x => Real.exp (2*y.y x)*(fieldGradientSq y x)^2) := u.2.2
  have I := integral_le_const_mul_of_ae_le (fun x => (fieldGradientSq y x)^2) _ 16
    ((integrable_fieldGradientSq y).aestronglyMeasurable.pow 2) hw
    (Eventually.of_forall fun x => sq_nonneg _) (by
      filter_upwards [direct_low_energy_two_sided p Q u hu] with x hx
      have hl : 1/4 ≤ Real.exp (y.y x) := hx.1
      have h : 1 ≤ 16*Real.exp (2*y.y x) := by
        rw [two_mul, Real.exp_add]
        nlinarith
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg _) h)
  refine ⟨I.1, I.2.trans ?_⟩
  have hG := p.GPos
  have hell := p.ellPos
  have he : (∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2) =
      (8*Real.pi*p.G/p.ell^2)*W4 p y := by unfold W4; field_simp
  rw [he, ← mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (le_add_of_nonneg_left (W2_nonnegative p y)).trans (quartic_energy_ge p Q u)

/-- Eine gemeinsame Schranke für den gesamten Schwanz einer minimierenden Folge. -/
theorem minimizing_tail_fourth (p : Parameters) (Q e : ℝ)
    (he : e < 1/(8*(2*directC p)))
    (seq : ℕ → QuarticDomain p) (hs : MinimizingSequence (quarticFunctional p Q) e seq) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ᵐ x ∂volume, 1/4 ≤ Real.exp ((seq n).1.2.y x) ∧ Real.exp ((seq n).1.2.y x) ≤ 9/4) ∧
      Integrable (fun x => (fieldGradientSq (seq n).1.2 x)^2) ∧
      (∫ x, (fieldGradientSq (seq n).1.2 x)^2) ≤
        16*(8*Real.pi*p.G/p.ell^2)*(1/(8*(2*directC p))) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.2.eventually (gt_mem_nhds he))
  refine ⟨N, fun n hn => ?_⟩
  have hu : quarticFunctional p Q (seq n) ≤ 1/(8*(2*directC p)) := (hN n hn).le
  have I := low_energy_fourth p Q _ hu
  have hG := p.GPos
  exact ⟨direct_low_energy_two_sided p Q _ hu, I.1,
    I.2.trans (mul_le_mul_of_nonneg_left hu (by positivity))⟩

/-- Erst den Radius festlegen, dann die Ladung klein wählen. -/
theorem small_charge_trial (p : Parameters) (E : ℝ) (hE : 0 < E) :
    ∃ Q₀ > 0, ∃ u : QuarticDomain p, ∀ Q : ℝ, 0 < Q → Q < Q₀ → quarticFunctional p Q u < E := by
  let D := kollapsDaten
  let T := ∫ x, gradSq D.h x
  let V := ∫ x, potential p (D.h x ^ 2)
  have hc : Continuous (fun r : ℝ => r*T + r^3*V) := by fun_prop
  have ha := hc.continuousWithinAt (s := Set.Ioi 0) (x := 0)
  obtain ⟨r, hr, h⟩ := (Eventually.and (show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin) (ha.eventually
    (gt_mem_nhds (show (0:ℝ)*T + 0^3*V < E by simpa using hE)))).exists
  have hr0 : 0 < r := hr
  let f : FlatDomain p := ⟨kollapsMatter D r hr0, (kollaps_admissible p D hr0 0).1⟩
  have hv : matterV p f.1 = r^3*V := by
    change matterV p (kollapsMatter D r hr0) = _
    rw [matterV, kollapsMatter_density]
    exact integral_scale hr0 (fun x => potential p (D.h x ^ 2))
  have ht : matterT f.1 = r*T := kollapsMatter_matterT D hr0
  have hf : flatFunctional p 0 f < E := by
    unfold flatFunctional flatEnergy
    rw [hv, ht]
    simpa using h
  have hfc : Continuous (fun q : ℝ => flatFunctional p q f) := by
    unfold flatFunctional flatEnergy
    fun_prop
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp
    (hfc.continuousAt.eventually (gt_mem_nhds hf))
  refine ⟨δ, hδ, flatToQuartic p f, fun Q hQ hQδ => ?_⟩
  rw [flatToQuartic_energy]
  exact hd (y := Q) (by simpa [Real.dist_eq, abs_of_pos hQ] using hQδ)

/-- Die Ladungsschwelle hängt nur von den Parametern ab. Keine Bindungsannahme. -/
theorem small_charge_fourth (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∀ e : ℝ, ∀ seq : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e seq →
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ᵐ x ∂volume, 1/4 ≤ Real.exp ((seq n).1.2.y x) ∧ Real.exp ((seq n).1.2.y x) ≤ 9/4) ∧
      Integrable (fun x => (fieldGradientSq (seq n).1.2 x)^2) ∧
      (∫ x, (fieldGradientSq (seq n).1.2 x)^2) ≤
        16*(8*Real.pi*p.G/p.ell^2)*(1/(8*(2*directC p))) := by
  have hc := directC_pos p
  obtain ⟨q,hq,u,hu⟩ := small_charge_trial p (1/(8*(2*directC p))) (by positivity)
  exact ⟨q,hq,fun Q hQ hQq e seq hs =>
    minimizing_tail_fourth p Q e ((hs.1.1 u).trans_lt (hu Q hQ hQq)) seq hs⟩

end SSZ.M1

#print axioms SSZ.M1.low_energy_fourth
#print axioms SSZ.M1.minimizing_tail_fourth
#print axioms SSZ.M1.small_charge_trial
#print axioms SSZ.M1.small_charge_fourth
