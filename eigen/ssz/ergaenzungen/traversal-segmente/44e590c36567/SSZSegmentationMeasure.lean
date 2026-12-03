import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic

open MeasureTheory Set Filter intervalIntegral
open scoped BigOperators Topology

namespace SSZSegmentation

noncomputable def edge (n i : ℕ) : ℝ := (i : ℝ) / n
noncomputable def node (n i : ℕ) : ℝ := ((i : ℝ) + 1/2) / n
noncomputable def midpoint (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, f (node n i) / n

private theorem cell (n i : ℕ) (hn : 0 < n) (hi : i < n) :
    0 ≤ edge n i ∧ edge n i ≤ node n i ∧ node n i ≤ edge n (i+1) ∧
    edge n (i+1) ≤ 1 ∧ edge n (i+1) - edge n i = 1 / (n : ℝ) := by
  have h : 0 < (n : ℝ) := by exact_mod_cast hn
  have hi' : ((i+1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hi
  simp only [edge, node, Nat.cast_add, Nat.cast_one] at *
  refine ⟨by positivity, ?_, ?_, ?_, ?_⟩
  · exact div_le_div_of_nonneg_right (by linarith) h.le
  · exact div_le_div_of_nonneg_right (by linarith) h.le
  · exact (div_le_one h).mpr hi'
  · ring

/-- A uniform cell-oscillation bound gives the same bound for the unit-mass sum. -/
theorem midpoint_error_of_oscillation (f : ℝ → ℝ) (n : ℕ) (hn : 0 < n)
    (hf : ContinuousOn f (Icc 0 1)) (C : ℝ)
    (osc : ∀ i < n, ∀ t ∈ Icc (edge n i) (edge n (i+1)),
      |f (node n i) - f t| ≤ C) :
    |midpoint f n - ∫ t in (0:ℝ)..1, f t| ≤ C := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have int (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (edge n i) (edge n (i+1)) := by
    obtain ⟨h0, h₁, h₂, h3, _⟩ := cell n i hn hi
    exact (hf.mono (Icc_subset_Icc h0 h3)).intervalIntegrable_of_Icc (h₁.trans h₂)
  have whole := sum_integral_adjacent_intervals int
  have e0 : edge n 0 = 0 := by simp [edge]
  have e1 : edge n n = 1 := by simp [edge, hn']
  rw [e0, e1] at whole
  rw [midpoint, ← whole, ← Finset.sum_sub_distrib]
  calc
    |∑ i ∈ Finset.range n, (f (node n i) / ↑n - ∫ x in edge n i..edge n (i+1), f x)|
      ≤ ∑ i ∈ Finset.range n, |f (node n i) / ↑n - ∫ x in edge n i..edge n (i+1), f x| := by
        simpa only [Real.norm_eq_abs] using
          norm_sum_le (Finset.range n) (fun i => f (node n i) / ↑n - ∫ x in edge n i..edge n (i+1), f x)
    _ ≤ ∑ _i ∈ Finset.range n, C / ↑n := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      obtain ⟨_, h₁, h₂, _, hw⟩ := cell n i hn hi'
      have hle := h₁.trans h₂
      have heq : (∫ _x in edge n i..edge n (i+1), f (node n i)) = f (node n i) / ↑n := by
        rw [intervalIntegral.integral_const, hw, smul_eq_mul]
        ring
      rw [← heq, ← integral_sub (intervalIntegrable_const) (int i hi')]
      have hbound := norm_integral_le_of_norm_le_const (a := edge n i) (b := edge n (i+1))
        (f := fun x => f (node n i) - f x) (C := C) (fun t ht => by
        rw [Set.uIoc_of_le hle] at ht
        simpa only [Real.norm_eq_abs] using osc i hi' t ⟨ht.1.le, ht.2⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), hw] at hbound
      simpa only [div_eq_mul_inv, one_mul] using hbound
    _ = C := by simp [nsmul_eq_mul, hn', mul_div_cancel₀]

/-- Exact midpoint sums converge for every continuous test function on the compact interval. -/
theorem midpoint_tendsto (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (midpoint f) atTop (𝓝 (∫ t in (0:ℝ)..1, f t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hud⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  refine ⟨N, fun n hn => ?_⟩
  have nn : 1/δ < (n : ℝ) := hN.trans_le (by exact_mod_cast hn)
  have p : 0 < (n : ℝ) := lt_trans (by positivity) nn
  have pn : 0 < n := by exact_mod_cast p
  have hw : 1 / (n : ℝ) < δ := (div_lt_iff₀ p).mpr (by
    have := (div_lt_iff₀ hδ).mp nn
    rwa [mul_comm] at this)
  rw [Real.dist_eq]
  refine (midpoint_error_of_oscillation f n pn hf (ε/2) ?_).trans_lt (by linarith)
  intro i hi t ht
  obtain ⟨h0, h₁, h₂, h3, hd⟩ := cell n i pn hi
  have hm : node n i ∈ Icc (0:ℝ) 1 := ⟨h0.trans h₁, h₂.trans h3⟩
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨h0.trans ht.1, ht.2.trans h3⟩
  have hdist : dist (node n i) t < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hs := hud (node n i) hm t ht' hdist
  simpa only [Real.dist_eq] using hs.le

noncomputable def lin (a b t : ℝ) : ℝ := a + (b-a)*t
noncomputable def geo (a b t : ℝ) : ℝ := Real.exp (Real.log a + (Real.log b - Real.log a)*t)

private theorem lin_maps {a b : ℝ} (hab : a ≤ b) : MapsTo (lin a b) (Icc 0 1) (Icc a b) := by
  intro t ht
  have hlo := mul_nonneg (sub_nonneg.mpr hab) ht.1
  have hhi := mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hab)
  constructor <;> dsimp [lin] <;> linarith

private theorem geo_maps {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    MapsTo (geo a b) (Icc 0 1) (Icc a b) := by
  have hlogs := (Real.log_le_log ha hab.le)
  intro t ht
  have h := lin_maps hlogs ht
  change Real.log a ≤ Real.log a + (Real.log b - Real.log a) * t ∧
    Real.log a + (Real.log b - Real.log a) * t ≤ Real.log b at h
  change a ≤ geo a b t ∧ geo a b t ≤ b
  simpa only [geo, Real.exp_log ha, Real.exp_log (ha.trans hab)] using
    And.intro (Real.exp_le_exp.mpr h.1) (Real.exp_le_exp.mpr h.2)

/-- Linear spacing yields the constant-density integral. -/
theorem linear_limit {a b m : ℝ} (hab : a < b) (e : ℝ → ℝ)
    (he : ContinuousOn e (Icc a b)) :
    Tendsto (fun n => m * midpoint (e ∘ lin a b) n) atTop
      (𝓝 (m / (b-a) * ∫ r in a..b, e r)) := by
  have hlin : Continuous (lin a b) := by unfold lin; fun_prop
  have ht := midpoint_tendsto _ (he.comp hlin.continuousOn (lin_maps hab.le))
  have heq := integral_comp_add_mul (a := (0:ℝ)) (b := (1:ℝ)) e (sub_ne_zero.mpr hab.ne') a
  have hab' : a + (b-a) = b := by ring
  simp only [mul_zero, add_zero, mul_one, hab', smul_eq_mul] at heq
  have hscaled := ht.const_mul m
  change Tendsto (fun n => m * midpoint (e ∘ lin a b) n) atTop
    (𝓝 (m * ∫ t in (0:ℝ)..1, e (a+(b-a)*t))) at hscaled
  rw [heq] at hscaled
  simpa only [div_eq_mul_inv, mul_assoc] using hscaled

/-- Geometric spacing yields the logarithmic-density integral, on the same radial interval. -/
theorem geometric_limit {a b m : ℝ} (ha : 0 < a) (hab : a < b) (e : ℝ → ℝ)
    (he : ContinuousOn e (Icc a b)) :
    Tendsto (fun n => m * midpoint (e ∘ geo a b) n) atTop
      (𝓝 (m / Real.log (b/a) * ∫ r in a..b, e r / r)) := by
  let d := Real.log b - Real.log a
  have hb := ha.trans hab
  have hp : 0 < d := sub_pos.mpr (Real.log_lt_log ha hab)
  have hlog : Real.log (b/a) = d := Real.log_div hb.ne' ha.ne'
  have hg : Continuous (geo a b) := by unfold geo; fun_prop
  have hd (t : ℝ) : HasDerivAt (geo a b) (geo a b t * d) t := by
    have h : HasDerivAt (fun y => Real.log a + d*y) d t := by
      simpa using (((hasDerivAt_id t).const_mul d).const_add (Real.log a))
    exact (Real.hasDerivAt_exp _).comp t h
  have hcont : ContinuousOn (fun r => e r / r) (Icc a b) :=
    he.div continuous_id.continuousOn fun r hr => (ha.trans_le hr.1).ne'
  have hmap := geo_maps ha hab
  have hsub := integral_comp_mul_deriv' (a := (0:ℝ)) (b := (1:ℝ))
    (f := geo a b) (f' := fun t => geo a b t * d) (g := fun r => e r / r)
    (fun t _ => hd t) (hg.mul continuous_const).continuousOn
    (hcont.mono (by rw [uIcc_of_le zero_le_one]; exact hmap.image_subset))
  have ga : geo a b 0 = a := by simp [geo, Real.exp_log ha]
  have gb : geo a b 1 = b := by
    have h : Real.log a + (Real.log b - Real.log a) = Real.log b := by ring
    simp [geo, h, Real.exp_log hb]
  rw [ga, gb] at hsub
  have hmul : (∫ t in (0:ℝ)..1, e (geo a b t) * d) = ∫ r in a..b, e r / r := by
    refine (integral_congr (fun t _ => ?_)).trans hsub
    have hn : geo a b t ≠ 0 := (Real.exp_pos _).ne'
    change e (geo a b t) * d = e (geo a b t) / geo a b t * (geo a b t * d)
    field_simp [hn]
  rw [intervalIntegral.integral_mul_const] at hmul
  have heq := (eq_div_iff hp.ne').mpr hmul
  have ht := (midpoint_tendsto _ (he.comp hg.continuousOn hmap)).const_mul m
  change Tendsto (fun n => m * midpoint (e ∘ geo a b) n) atTop
    (𝓝 (m * ∫ t in (0:ℝ)..1, e (geo a b t))) at ht
  rw [heq] at ht
  rw [hlog]
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using ht

/-- Constant test function: no change of total mass even at n=1. -/
theorem mass_preserved (m : ℝ) (n : ℕ) (hn : 0 < n) :
    m * midpoint (fun _ => 1) n = m := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [midpoint, nsmul_eq_mul, h]

end SSZSegmentation

#print axioms SSZSegmentation.midpoint_error_of_oscillation
#print axioms SSZSegmentation.midpoint_tendsto
#print axioms SSZSegmentation.linear_limit
#print axioms SSZSegmentation.geometric_limit
#print axioms SSZSegmentation.mass_preserved
