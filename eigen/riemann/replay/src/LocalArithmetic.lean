import FactorialKernel
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Finset Real MeasureTheory Filter
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

namespace RHResearch.LocalArithmetic

noncomputable def hCell (n : ℕ) (t : ℝ) : ℝ :=
  exp t * ∑ d ∈ Icc 1 n, (μ d : ℝ) / d

noncomputable def hKernel (t : ℝ) : ℝ := hCell ⌊exp t⌋₊ t

/-- A common exact cell; these are the actual floor-dependent functions. -/
theorem cell_slopes {t : ℝ} {n : ℕ}
    (hl : (n : ℝ) < exp t) (hu : exp t < (n : ℝ) + 1) :
    HasDerivAt FactorialKernel.kernel (-(n : ℝ)) t ∧
    HasDerivAt hKernel (hKernel t) t := by
  have hL : ∀ᶠ u in 𝓝 t, (n : ℝ) < exp u :=
    ContinuousAt.eventually_lt (f := fun _ : ℝ => (n : ℝ)) continuousAt_const continuous_exp.continuousAt hl
  have hU : ∀ᶠ u in 𝓝 t, exp u < (n : ℝ) + 1 :=
    ContinuousAt.eventually_lt (g := fun _ : ℝ => (n : ℝ)+1) continuous_exp.continuousAt continuousAt_const hu
  have hFloor : ∀ᶠ u in 𝓝 t, ⌊exp u⌋₊ = n := by
    filter_upwards [hL, hU] with u hu₁ hu₂
    exact (Nat.floor_eq_iff (exp_pos u).le).2 ⟨hu₁.le, hu₂⟩
  have df : HasDerivAt (FactorialKernel.cell n) (-(n : ℝ)) t := by
    change HasDerivAt (fun u : ℝ => n * (1-u) + log (n.factorial : ℝ)) (-(n : ℝ)) t
    convert (((hasDerivAt_id t).const_sub (1 : ℝ)).const_mul (n : ℝ)).add_const
      (log (n.factorial : ℝ)) using 1 <;> first | rfl | ring
  have hg : hKernel t = hCell n t := by
    unfold hKernel
    rw [hFloor.self_of_nhds]
  constructor
  · apply df.congr_of_eventuallyEq
    filter_upwards [hFloor] with u hu'
    simp [FactorialKernel.kernel, hu']
  · rw [hg]
    apply ((hasDerivAt_exp t).mul_const (∑ d ∈ Icc 1 n, (μ d : ℝ) / d)).congr_of_eventuallyEq
    filter_upwards [hFloor] with u hu'
    simp [hKernel, hCell, hu']

/-- Difference of the two continuous branch values at their common endpoint. -/
theorem h_cell_jump (n : ℕ) :
    hCell (n+1) (log ((n+1 : ℕ) : ℝ)) - hCell n (log ((n+1 : ℕ) : ℝ)) = μ (n+1) := by
  have hn : (0 : ℝ) < ((n+1 : ℕ) : ℝ) := by positivity
  have hs : insert (n+1) (Icc 1 n) = Icc 1 (n+1) := by
    ext d
    simp only [mem_insert, mem_Icc]
    omega
  unfold hCell
  rw [exp_log hn, ← hs, sum_insert (by simp)]
  have he : ((↑(n+1) : ℝ) * ((μ (n+1) : ℝ) / ↑(n+1))) = μ (n+1) := by field_simp
  linear_combination he

/-- The single translated-ramp/exponential convolution, before the divisor sum. -/
theorem elementary_convolution (v : ℝ) :
    (∫ u in (0 : ℝ)..v, (1-u) * exp (v-u)) = v := by
  let P := fun u : ℝ => u * exp (v-u)
  have hd (u : ℝ) : HasDerivAt P ((1-u) * exp (v-u)) u := by
    convert (hasDerivAt_id u).mul (((hasDerivAt_id u).const_sub v).exp) using 1 <;>
      first | rfl | simp only [id_eq]; ring
  have hc : Continuous (fun u : ℝ => (1-u) * exp (v-u)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u) (hc.intervalIntegrable 0 v)]
  simp [P]

/-- Exact arithmetic cancellation after grouping by the common product. -/
theorem collapsed_finite_convolution (t : ℝ) {K : ℕ} (hK : 0 < K) :
    ∑ k ∈ Icc 1 K, (∑ d ∈ k.divisors, (μ d : ℝ)) * (t - log (k : ℝ)) = t := by
  have hm (k : ℕ) : (∑ d ∈ k.divisors, (μ d : ℝ)) = if k = 1 then 1 else 0 := by
    change (∑ d ∈ k.divisors, (μ : ArithmeticFunction ℝ) d) = _
    rw [← ArithmeticFunction.coe_zeta_mul_apply (f := (μ : ArithmeticFunction ℝ)),
      ArithmeticFunction.coe_zeta_mul_coe_moebius]
    simp [ArithmeticFunction.one_apply]
  simp_rw [hm, ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq']
  simp [Nat.one_le_of_lt hK]


/-- The squared-energy pairing used at each dyadic block and for Laplace damping. -/
theorem energy_pairing {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    (∫ x, |f x * g x| ∂m) ≤
      sqrt (∫ x, (f x)^2 ∂m) * sqrt (∫ x, (g x)^2 ∂m) := by
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) m := by simpa using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) m := by simpa using hg
  simpa only [Real.norm_eq_abs, ← abs_mul, Real.rpow_two, sq_abs,
    Real.sqrt_eq_rpow] using integral_mul_norm_le_Lp_mul_Lq h2 hf' hg'

#print axioms cell_slopes
#print axioms h_cell_jump
#print axioms elementary_convolution
#print axioms collapsed_finite_convolution

#print axioms energy_pairing

end RHResearch.LocalArithmetic
