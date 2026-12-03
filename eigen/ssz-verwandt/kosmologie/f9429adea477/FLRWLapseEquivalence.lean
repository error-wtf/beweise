import Mathlib

/-! Pointwise FLRW time-reparametrization and distance conventions. The
scale factor is the same scalar field pulled back along proper time. This
module does not assume or prove SSZ field equations. -/
namespace FLRWLapse

/-- A positive lapse on the full time chart implies injective proper time. -/
theorem strictMono_time (τ N : ℝ → ℝ)
    (hτ : ∀ t, HasDerivAt τ (N t) t) (hN : ∀ t, 0 < N t) : StrictMono τ := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(hτ t).deriv]
  exact hN t

/-- Hubble rate per unit proper time is unchanged by rewriting the chart. -/
theorem proper_hubble (a τ : ℝ → ℝ) (t N v : ℝ) (hN : 0 < N)
    (ha : 0 < a (τ t)) (hτ : HasDerivAt τ N t) (hv : HasDerivAt a v (τ t)) :
    deriv (a ∘ τ) t / (N * a (τ t)) = v / a (τ t) := by
  rw [(hv.comp t hτ).deriv]
  field_simp [hN.ne', ha.ne']

/-- Pulling back the FLRW quadratic form replaces only its temporal rate. -/
theorem flrw_quadratic_pullback (a τ : ℝ → ℝ) (t N : ℝ)
    (hτ : HasDerivAt τ N t) (dt spatialSq : ℝ) :
    -(deriv τ t * dt)^2 + (a (τ t))^2 * spatialSq =
      -N^2 * dt^2 + (a (τ t))^2 * spatialSq := by
  rw [hτ.deriv]
  ring

/-- For the scaffold's GR polynomial, E(0)=1 iff all densities sum to one. -/
theorem normalization (om rad ol : ℝ) :
    Real.sqrt (rad * (1 + 0)^4 + om * (1 + 0)^3 + ol) = 1 ↔ rad + om + ol = 1 := by
  simp only [add_zero, one_pow, mul_one]
  constructor
  · intro h
    have hs : 0 ≤ rad + om + ol := by
      by_contra! hneg
      rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at h
      norm_num at h
    have he := Real.sq_sqrt hs
    rw [h] at he
    simpa using he.symm
  · intro h
    rw [h, Real.sqrt_one]

/-- In a spatially flat chart an angular ratio is independent of whether
both lengths are physical or both are comoving. -/
theorem acoustic_angle (a rs chi : ℝ) (ha : 0 < a) (hc : 0 < chi) :
    (a * rs) / (a * chi) = rs / chi := by
  field_simp [ha.ne', hc.ne']

/-- The mixed-convention ratio has an extra factor of 1+z. -/
theorem wrong_angle_factor (z rs chi : ℝ) (hz : 0 ≤ z) (hc : 0 < chi) :
    rs / (chi / (1 + z)) = (1 + z) * (rs / chi) := by
  have hn : (1 + z : ℝ) ≠ 0 := by linarith
  field_simp [hn, hc.ne']

#print axioms strictMono_time
#print axioms proper_hubble
#print axioms flrw_quadratic_pullback
#print axioms normalization
#print axioms acoustic_angle
#print axioms wrong_angle_factor
end FLRWLapse
