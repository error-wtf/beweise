import Mathlib
open Filter Real Topology
namespace BandLimit
private theorem halfSq (u : ℝ) : 2*(1-cos u) = u^2*(sinc (u/2))^2 := by
  by_cases hu : u=0
  · simp [hu]
  rw [sinc_of_ne_zero (by exact div_ne_zero hu (by norm_num))]
  have h := cos_two_mul (u/2)
  rw [show 2*(u/2)=u by ring] at h
  have j := sin_sq_add_cos_sq (u/2)
  field_simp
  nlinarith [h,j]

/-- Principal positive phase per step under finite physical mass scaling. -/
theorem dispersion (a b : ℝ) : Tendsto
    (fun t : ℝ => arccos (cos (a*t)*cos (b*t))/t) (𝓝[>] 0) (𝓝 (√(a^2+b^2))) := by
  let w := fun t : ℝ => arccos (cos (a*t)*cos (b*t))
  let F := fun t : ℝ => a^2*sinc (a*t/2)^2 + cos (a*t)*b^2*sinc (b*t/2)^2
  let g := fun t : ℝ => √(F t) / sinc (w t/2)
  have cw : Continuous w := by dsimp [w]; fun_prop
  have cf : Continuous F := by dsimp [F]; fun_prop
  have w0 : w 0=0 := by simp [w]
  have cg : ContinuousAt g 0 := by
    apply ContinuousAt.div (Real.continuous_sqrt.comp cf).continuousAt
    · fun_prop
    · simp [w0]
  have g0 : g 0=√(a^2+b^2) := by simp [g,F,w0]
  rw [← g0]; apply (cg.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hw : 0 ≤ w t := arccos_nonneg _
  have hwπ : w t ≤ π := arccos_le_pi _
  have hs : 0 < sinc (w t/2) := sinc_pos (by rw [abs_of_nonneg (by positivity : 0 ≤ w t/2)]; linarith [Real.pi_pos])
  have bound : |cos (a*t)*cos (b*t)| ≤ 1 := by
    rw [abs_mul]; simpa using mul_le_mul (abs_cos_le_one (a*t)) (abs_cos_le_one (b*t)) (abs_nonneg _) zero_le_one
  have hc : cos (w t)=cos (a*t)*cos (b*t) := by
    apply cos_arccos
    · exact (abs_le.mp bound).1
    · exact (abs_le.mp bound).2
  have h1 := halfSq (a*t); have h2 := halfSq (b*t); have h3 := halfSq (w t)
  rw [hc] at h3
  have eq : F t=(w t/t*sinc (w t/2))^2 := by
    dsimp [F]; field_simp; simp only [mul_comm t a, mul_comm t b]; linear_combination h3 - h1 - cos (a*t)*h2
  change √(F t)/sinc (w t/2)=w t/t
  rw [eq, Real.sqrt_sq (by positivity)]; field_simp
end BandLimit
#print axioms BandLimit.dispersion
