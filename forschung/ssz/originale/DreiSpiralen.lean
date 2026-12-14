import Spirale
import CarmenCore.SpiralRepair
import CarmenCore.OriginalCorrections

/-! Three distinct calibrations of the same logarithmic spiral family.
Angular origin, radius and angular increment are independent inputs. -/
noncomputable section
namespace SSZ.D048
open Real Set Filter Topology
def c : ℝ := log phi / π

theorem matching_models :
    CarmenCore.spiralA = r a π ∧ CarmenCore.spiralB = r b π := by
  constructor
  · ext t
    unfold CarmenCore.spiralA r a phi CarmenCore.golden
    congr 1
    ring
  · ext t
    exact (modelB t).symm

theorem three_slopes : 0 < c ∧ c < a ∧ a < b := by
  have hp : 1 < phi := by linarith [phi_bounds.1]
  have h : 0 < log phi := log_pos hp
  refine ⟨div_pos h pi_pos, ?_, slopes.2⟩
  have he : log phi < phi / 2 := by
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans hp), phi_bounds.2]
  rw [c, a, show phi / (2 * π) = (phi / 2) / π by ring]
  exact div_lt_div_of_pos_right he pi_pos

theorem lower_rate (t : ℝ) : r c π t = phi ^ ((t-π)/π) := by
  rw [r, rpow_def_of_pos (by linarith [phi_bounds.1] : 0 < phi), c]
  congr 1
  ring

theorem quarter_c : exp (c*(π/2)) = √phi := by
  have hp : 0 < phi := by linarith [phi_bounds.1]
  rw [sqrt_eq_rpow, rpow_def_of_pos hp, c]
  congr 1
  field_simp

theorem ordered_factors : 1 < √phi ∧ √phi < exp (phi/4) ∧ exp (phi/4) < phi := by
  have ha : a * (π/2) = phi/4 := by unfold a; field_simp; ring
  rw [← quarter_c, ← ha]
  exact ⟨one_lt_exp_iff.mpr (mul_pos three_slopes.1 (half_pos pi_pos)),
    exp_lt_exp.mpr (mul_lt_mul_of_pos_right three_slopes.2.1 (half_pos pi_pos)),
    by rw [ha]; exact (quarters 0).2.2⟩

def factors (k q h w : ℝ) : Prop :=
  ∀ t o : ℝ, r k o (t+π/2) = q*r k o t ∧ r k o (t+π) = h*r k o t ∧
    r k o (t+2*π) = w*r k o t

theorem factors_eq (k : ℝ) :
    factors k (exp (k*(π/2))) (exp (k*π)) (exp (k*(2*π))) :=
  fun t o => ⟨growth k o t _, growth k o t _, growth k o t _⟩

theorem all_factors :
    factors a (exp (phi/4)) (exp (phi/2)) (exp phi) ∧
    factors b phi (phi^2) (phi^4) ∧ factors c (√phi) phi (phi^2) := by
  have hp : 0 < phi := by linarith [phi_bounds.1]
  have ha1 : a * (π/2) = phi/4 := by unfold a; field_simp; ring
  have ha2 : a * π = phi/2 := by unfold a; field_simp
  have ha4 : a * (2*π) = phi := by unfold a; field_simp
  have hb1 : b * (π/2) = log phi := by unfold b; field_simp
  have hb2 : b * π = 2*log phi := by unfold b; field_simp
  have hb4 : b * (2*π) = 4*log phi := by unfold b; field_simp; ring
  have hc2 : c * π = log phi := by unfold c; field_simp
  have hc4 : c * (2*π) = 2*log phi := by unfold c; field_simp
  have e2 : exp (2*log phi) = phi^2 := by rw [two_mul,exp_add,exp_log hp,pow_two]
  have e4 : exp (4*log phi) = phi^4 := by
    rw [show 4*log phi = 2*log phi + 2*log phi by ring,exp_add,e2]
    ring
  exact ⟨by simpa only [ha1,ha2,ha4] using factors_eq a,
         by simpa only [hb1,hb2,hb4,e4,e2,exp_log hp] using factors_eq b,
         by simpa only [quarter_c,hc2,hc4,e2,exp_log hp] using factors_eq c⟩

variable {k : ℝ} (o t : ℝ)
theorem rate_pos (hk : k ∈ ({a,b,c} : Set ℝ)) : 0 < k := by
  simp only [mem_insert_iff, mem_singleton_iff] at hk
  rcases hk with rfl|rfl|rfl
  · exact slopes.1
  · exact slopes.1.trans slopes.2
  · exact three_slopes.1

theorem ordered_after (ht : o < t) : r c o t < r a o t ∧ r a o t < r b o t :=
  ⟨exp_lt_exp.mpr (mul_lt_mul_of_pos_right three_slopes.2.1 (sub_pos.mpr ht)),
   exp_lt_exp.mpr (mul_lt_mul_of_pos_right slopes.2 (sub_pos.mpr ht))⟩

theorem ordered_before (ht : t < o) : r b o t < r a o t ∧ r a o t < r c o t :=
  ⟨exp_lt_exp.mpr (mul_lt_mul_of_neg_right slopes.2 (sub_neg.mpr ht)),
   exp_lt_exp.mpr (mul_lt_mul_of_neg_right three_slopes.2.1 (sub_neg.mpr ht))⟩

theorem radii_limits (hk : 0 < k) :
    Tendsto (r k o) atBot (𝓝 0) ∧ Tendsto (r k o) atTop atTop ∧
    Tendsto (r k o) (𝓝 0) (𝓝 (exp (-(k*o)))) := by
  have hl : Tendsto (fun x : ℝ => x - o) atBot atBot :=
    tendsto_atBot_add_const_right atBot (-o) tendsto_id
  have hr : Tendsto (fun x : ℝ => x - o) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-o) tendsto_id
  have hc : Continuous (r k o) := by unfold r; fun_prop
  refine ⟨tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hk).mpr hl),
    tendsto_exp_atTop.comp (hr.const_mul_atTop hk), ?_⟩
  have he : r k o 0 = exp (-(k*o)) := by simp [r]
  rw [← he]
  exact hc.tendsto 0

theorem geometry (hk : k ∈ ({a,b,c} : Set ℝ)) :
    StrictMono (r k o) ∧ r k o o = 1 ∧ 0 < r k o t ∧
    HasDerivAt (r k o) (k*r k o t) t ∧ (1 ≤ r k o t ↔ o ≤ t) ∧
    (∀ d, r k (o+d) t = exp (-k*d) * r k o t) ∧
    (∀ u, (∫ x in t..u, speed k o x) = √(1+k^2) / k * (r k o u - r k o t)) ∧
    curvature k o t = (r k o t * √(1+k^2))⁻¹ ∧
    (∀ d u, (∫ x in (t+d)..(u+d), speed k o x) = exp (k*d) * (∫ x in t..u, speed k o x) ∧
      curvature k o (t+d) = curvature k o t / exp (k*d)) := by
  have hp := rate_pos hk
  exact ⟨increasing k o hp, normalized k o, positive k o t, radial k o t,
    (minimum_domain k o t hp).1, origin k o t, fun u => arc k o t u hp.ne',
    curvature_eq k o t, fun d u => scaling k o t d u hp.ne'⟩

end SSZ.D048

#print axioms SSZ.D048.matching_models
#print axioms SSZ.D048.three_slopes
#print axioms SSZ.D048.lower_rate
#print axioms SSZ.D048.quarter_c
#print axioms SSZ.D048.ordered_factors
#print axioms SSZ.D048.factors_eq
#print axioms SSZ.D048.all_factors
#print axioms SSZ.D048.rate_pos
#print axioms SSZ.D048.ordered_after
#print axioms SSZ.D048.ordered_before
#print axioms SSZ.D048.radii_limits
#print axioms SSZ.D048.geometry
