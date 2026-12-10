import Mathlib
open Filter Topology
namespace TraversalClock

theorem clockDerivative {θ : ℝ → ℝ} {a : ℝ} (h : HasDerivAt θ a 0) :
    HasDerivAt (fun s => Real.exp s * θ s) (θ 0 + a) 0 := by
  have d := (Real.hasDerivAt_exp 0).mul h
  convert d using 1 <;> simp [Pi.mul_def]

theorem requiredSlope (θ a b : ℝ) (hb : b ≠ 0) :
    b*(θ+a) = b*Real.tan θ ↔ a = Real.tan θ - θ := by
  rw [mul_right_inj' hb]; constructor <;> intro h <;> linarith

theorem continuumRatio : Tendsto (fun x : ℝ => x * Real.cos x / Real.sin x) (𝓝[≠] 0) (𝓝 1) := by
  have h : Tendsto Real.cos (𝓝[≠] (0:ℝ)) (𝓝 (Real.cos 0)) := Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h' := h.div Real.tendsto_sin_div_nhdsNE_zero (by norm_num : (1:ℝ) ≠ 0)
  simpa [Pi.div_def, div_div_eq_mul_div, mul_comm] using h'

theorem virial (T V : ℝ) (h : deriv (fun l : ℝ => l^2*T+l*V) 1 = 0) :
    2*T+V = 0 ∧ T+V = -T := by
  have d := (((hasDerivAt_pow 2 (1:ℝ)).mul_const T).add ((hasDerivAt_id (1:ℝ)).mul_const V)).deriv
  simp at d
  change deriv (fun l : ℝ => l^2*T+l*V) 1 = 2*T+V at d
  change deriv (fun l : ℝ => l^2*T+l*V) 1 = 0 at h
  constructor <;> linarith
end TraversalClock
#print axioms TraversalClock.clockDerivative
#print axioms TraversalClock.requiredSlope
#print axioms TraversalClock.continuumRatio
#print axioms TraversalClock.virial
