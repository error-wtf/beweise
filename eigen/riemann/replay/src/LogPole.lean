import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.LogDeriv

open Complex Filter Set
open scoped Topology

namespace RHResearch

/-- Along its left horizontal ray, a positive-residue pole cannot have a lower bound.
The remainder is only required to be continuous at the center. -/
theorem noLowerBoundOnLeftOfPole {r : ℝ → ℝ} (hr : ContinuousAt r 0)
    {m : ℝ} (hm : 0 < m) (b : ℝ) :
    ¬ ∀ᶠ t : ℝ in 𝓝[<] 0, b ≤ m / t + r t := by
  intro hb
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh : Tendsto (fun t : ℝ => m + t * r t) (𝓝[<] 0) (𝓝 m) := by
    simpa using tendsto_const_nhds.add (ht.mul (hr.tendsto.mono_left nhdsWithin_le_nhds))
  have hz : Tendsto (fun t : ℝ => t * b) (𝓝[<] 0) (𝓝 0) := by
    simpa using ht.mul tendsto_const_nhds
  have hle : ∀ᶠ t : ℝ in 𝓝[<] 0, m + t * r t ≤ t * b := by
    filter_upwards [hb, eventually_mem_nhdsWithin (s := Iio (0 : ℝ))] with t ht' hneg
    have htneg : t < 0 := hneg
    have h := mul_le_mul_of_nonpos_left ht' htneg.le
    rw [mul_add, show t * (m / t) = m by field_simp [htneg.ne]] at h
    exact h
  exact hm.not_ge (le_of_tendsto_of_tendsto hh hz hle)

/-- At a zero of a locally nontrivial holomorphic function, its log derivative
fails every lower bound on the punctured neighborhood. Values at zero are never used. -/
theorem nonzeroOfLocalLogDerivFloor {f : ℂ → ℂ} {ρ : ℂ}
    (hf : AnalyticAt ℂ f ρ) (hntriv : ¬ ∀ᶠ z in 𝓝 ρ, f z = 0)
    (b : ℝ) (hb : ∀ᶠ z in 𝓝 ρ, f z ≠ 0 → b ≤ (logDeriv f z).re) : f ρ ≠ 0 := by
  intro hzero
  obtain ⟨m, g, hg, hg₀, hfactor⟩ := hf.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hntriv
  have hfG : f =ᶠ[𝓝 ρ] (fun z => (z-ρ)^m * g z) := by
    filter_upwards [hfactor] with z hz
    simpa [smul_eq_mul] using hz
  have hm : 0 < m := by
    by_contra! h
    have hm0 : m = 0 := Nat.eq_zero_of_le_zero h
    have hval := hfG.eq_of_nhds
    simp [hm0, hzero] at hval
    exact hg₀ hval.symm
  have hgn : ∀ᶠ z in 𝓝 ρ, g z ≠ 0 := hg.continuousAt.eventually_ne hg₀
  let shift (t : ℝ) : ℂ := ρ + (t : ℂ)
  have ht0 : ContinuousAt shift 0 := by fun_prop
  have hshift : Tendsto shift (𝓝[<] (0 : ℝ)) (𝓝 ρ) := by
    simpa [shift] using ht0.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))
  let r (t : ℝ) : ℝ := (logDeriv g (shift t)).re
  have hgd : ContinuousAt (deriv g) ρ := hg.deriv.continuousAt
  have hr : ContinuousAt r 0 := by
    have hcont : ContinuousAt (fun z : ℂ => (logDeriv g z).re) ρ :=
      continuous_re.continuousAt.comp (hgd.div hg.continuousAt hg₀)
    apply hcont.comp_of_eq ht0
    simp [shift]
  apply noLowerBoundOnLeftOfPole hr (show (0 : ℝ) < (m : ℝ) by exact_mod_cast hm) b
  filter_upwards [hshift.eventually hb, hshift.eventually hgn, hshift.eventually hg.eventually_analyticAt,
    hshift.eventually hfG, hshift.eventually (logDeriv_congr_nhds hfG),
    eventually_mem_nhdsWithin (s := Iio (0 : ℝ))] with t hb' hg' hga hfac hl hneg
  have htneg : t < 0 := hneg
  have hsub : shift t - ρ = (t : ℂ) := by dsimp [shift]; ring
  have hsub0 : shift t - ρ ≠ 0 := hsub ▸ ofReal_ne_zero.mpr htneg.ne
  have hz0 : f (shift t) ≠ 0 := by rw [hfac]; exact mul_ne_zero (pow_ne_zero _ hsub0) hg'
  have hcomp : logDeriv (fun z : ℂ => (z-ρ)^m) (shift t) = (m : ℂ) / (shift t - ρ) := by
    rw [logDeriv_fun_pow (by fun_prop), logDeriv_apply]
    have hder : deriv (fun z : ℂ => z - ρ) (shift t) = 1 := ((hasDerivAt_id' _).sub_const ρ).deriv
    rw [hder, mul_one_div]
  have he : logDeriv f (shift t) = (m : ℂ) / (shift t - ρ) + logDeriv g (shift t) := by
    have hmul := logDeriv_fun_mul (f := fun z : ℂ => (z-ρ)^m) (g := g)
      (shift t) (pow_ne_zero m hsub0) hg' (by fun_prop) hga.differentiableAt
    rw [hl, hmul, hcomp]
  have hh := hb' hz0
  rw [he, hsub, add_re] at hh
  simpa [r, ← ofReal_natCast, ← ofReal_div] using hh

#print axioms noLowerBoundOnLeftOfPole
#print axioms nonzeroOfLocalLogDerivFloor
end RHResearch
