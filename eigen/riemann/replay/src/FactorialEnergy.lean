import FactorialKernel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Analysis.InnerProductSpace.l2Space

open MeasureTheory Filter Real
open scoped Topology

namespace RHResearch.FactorialKernel

private theorem weightIntegrable (p : ℕ) :
    IntegrableOn (fun t : ℝ => t^p * exp (-t)) (Set.Ioi 0) := by
  have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul, one_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := (p : ℝ)) (b := 1)
      (by linarith) (by norm_num) (by norm_num))

private theorem weightLimit (p : ℕ) : Tendsto (fun t : ℝ => t^p * exp (-t)) atTop (𝓝 0) := by
  simpa only [Real.rpow_natCast, neg_mul, one_mul] using
    tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (p : ℝ) 1 one_pos

private theorem majorant_integrable :
    IntegrableOn (fun t : ℝ => (1+t/2)^2 * exp (-t)) (Set.Ioi 0) := by
  have h := ((weightIntegrable 0).add (weightIntegrable 1)).add ((weightIntegrable 2).const_mul (1/4))
  convert h using 1
  ext t
  simp only [Pi.add_apply, pow_zero, pow_one]
  ring

/-- The improper tail integral, evaluated at the explicit antiderivative. -/
theorem majorant_integral {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Set.Ioi T, (1+t/2)^2 * exp (-t)) = exp (-T) * (T^2+6*T+10)/4 := by
  let P : ℝ → ℝ := fun t => -((t^2+6*t+10)/4) * exp (-t)
  have hd (t : ℝ) : HasDerivAt P ((1+t/2)^2 * exp (-t)) t := by
    have H := hasDerivAt_id t
    have H₂ := (((H.pow 2).add (H.const_mul 6)).add_const 10).div_const 4
    convert H₂.neg.mul H.neg.exp using 1 <;> first | rfl | simp [id]; ring
  have hl : Tendsto P atTop (𝓝 0) := by
    have h := (((weightLimit 2).add ((weightLimit 1).const_mul 6)).add
      ((weightLimit 0).const_mul 10)).const_mul (-(1/4 : ℝ))
    simp only [add_zero, mul_zero] at h
    convert h using 1
    ext t
    simp only [pow_zero, pow_one]
    dsimp [P]
    ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t)
    (majorant_integrable.mono_set (Set.Ioi_subset_Ioi hT)) hl]
  dsimp [P]
  ring

/-- Squared tail on the real source side, with its integrability obligation discharged. -/
theorem kernel_weighted_tail {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ => kernel t ^ 2 * exp (-t)) (Set.Ioi T) ∧
    (1/2 : ℝ) * (∫ t in Set.Ioi T, kernel t ^ 2 * exp (-t)) ≤
      exp (-T) * (T^2+6*T+10)/8 := by
  have hm : Measurable kernel := by
    have hf : Measurable (fun t : ℝ => ⌊exp t⌋₊) := Nat.measurable_floor.comp continuous_exp.measurable
    have hj : Measurable (fun j : ℕ => log (j.factorial : ℝ)) := measurable_of_countable _
    have hc : Measurable (fun j : ℕ => (j : ℝ)) := measurable_of_countable _
    exact ((hc.comp hf).mul (measurable_const.sub measurable_id)).add (hj.comp hf)
  have hw := majorant_integrable.mono_set (Set.Ioi_subset_Ioi hT)
  have hn : ∀ t : ℝ, 0 ≤ kernel t ^ 2 * exp (-t) := fun _ => by positivity
  have hp : ∀ t ∈ Set.Ioi T, kernel t ^ 2 * exp (-t) ≤ (1+t/2)^2 * exp (-t) := by
    intro t ht
    have h := kernel_bounds (hT.trans (show T < t from ht).le)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.1.le h.2 2) (exp_pos _).le
  have hi : IntegrableOn (fun t : ℝ => kernel t ^ 2 * exp (-t)) (Set.Ioi T) := by
    apply Integrable.mono' hw ((hm.pow_const 2).mul (continuous_exp.comp continuous_neg).measurable).aestronglyMeasurable
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := T))] with t ht
    change ‖kernel t ^ 2 * exp (-t)‖ ≤ _
    rw [Real.norm_of_nonneg (hn t)]
    exact hp t ht
  have h := setIntegral_mono_on hi hw measurableSet_Ioi hp
  rw [majorant_integral hT] at h
  exact ⟨hi, by linarith⟩

/-- Generic real Hilbert-basis Parseval; no assumption about a particular polynomial basis here. -/
theorem hilbertBasis_parseval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : HilbertBasis ℕ ℝ E) (x : E) :
    HasSum (fun k => (@inner ℝ E _ (B k) x)^2) (@inner ℝ E _ x x) := by
  convert B.hasSum_inner_mul_inner x x using 1
  ext k
  rw [real_inner_comm x (B k), pow_two]

/-- Formal convolution identity, at all orders, including the constant term. -/
theorem formal_inverse {K : Type*} [Field K] (B : PowerSeries K)
    (hB : PowerSeries.constantCoeff B ≠ 0) : B * B⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel B hB

theorem formal_inverse_coeff {K : Type*} [Field K] (b : ℕ → K) (n : ℕ) :
    let D : PowerSeries K := (PowerSeries.mk b)⁻¹
    PowerSeries.coeff n D = if n = 0 then (b 0)⁻¹ else
      -(b 0)⁻¹ * ∑ x ∈ Finset.antidiagonal n,
        if x.2 < n then b x.1 * PowerSeries.coeff x.2 D else 0 := by
  classical
  simpa only [PowerSeries.constantCoeff_mk, PowerSeries.coeff_mk] using
    (PowerSeries.coeff_inv n (PowerSeries.mk b))

#print axioms majorant_integral
#print axioms kernel_weighted_tail
#print axioms hilbertBasis_parseval
#print axioms formal_inverse
#print axioms formal_inverse_coeff

end RHResearch.FactorialKernel
