import Mathlib

namespace SSZP0CircularOrbits

noncomputable def lapse (l r : ℝ) := r^2/(r+l)^2
noncomputable def potential (l L r : ℝ) := (r^2+L^2)/(r+l)^2
noncomputable def nullPotential (l L r : ℝ) := L^2/(r+l)^2
noncomputable def flightPrimitive (l r : ℝ) := r+2*l*Real.log r-l^2/r

private theorem hden {l r : ℝ} (hl : 0 < l) (hr : 0 < r) : (r+l)^2 ≠ 0 :=
  pow_ne_zero _ (add_pos hr hl).ne'

theorem potential_derivative (l L r : ℝ) (hs : r+l ≠ 0) :
    HasDerivAt (potential l L) (2*(r*l-L^2)/(r+l)^3) r := by
  have hd := ((hasDerivAt_pow 2 r).add_const (L^2)).div
    (((hasDerivAt_id r).add_const l).pow 2) (pow_ne_zero 2 hs)
  convert hd using 1
  · rfl
  · simp [Pi.pow_apply]
    field_simp [hs]; ring

theorem p0_no_positive_photon_sphere (l r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    r * deriv (lapse l) r ≠ 2 * lapse l r := by
  have hd : deriv (lapse l) r = 2*(r*l)/(r+l)^3 := by
    have hfun : potential l 0 = lapse l := by funext x; simp [potential, lapse]
    simpa only [hfun, zero_pow (by decide : 2 ≠ 0), sub_zero] using
      (potential_derivative l 0 r (add_pos hr hl).ne').deriv
  rw [hd]
  unfold lapse
  intro he
  have hh : 0 < r+l := add_pos hr hl
  field_simp [hh.ne'] at he
  have h3 : 0 < r^3 := pow_pos hr 3
  nlinarith [he]

theorem p0_null_potential_derivative (l L r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    HasDerivAt (nullPotential l L) (-2*L^2/(r+l)^3) r := by
  have hd := (hasDerivAt_const r (L^2)).div (((hasDerivAt_id r).add_const l).pow 2) (hden hl hr)
  convert hd using 1
  · rfl
  · simp [Pi.pow_apply]
    field_simp [(add_pos hr hl).ne']

theorem circular_orbit_angular_momentum (l L r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    deriv (potential l L) r = 0 ↔ L^2 = r*l := by
  rw [(potential_derivative l L r (add_pos hr hl).ne').deriv, div_eq_zero_iff]
  simp only [pow_eq_zero_iff (by decide : 3 ≠ 0), (add_pos hr hl).ne', or_false]
  constructor <;> intro h <;> linarith

theorem circular_orbit_energy (l L r : ℝ) (hl : 0 < l) (hr : 0 < r) (h : L^2 = r*l) :
    potential l L r = r/(r+l) := by
  unfold potential
  rw [h]
  field_simp [(add_pos hr hl).ne']

/-- At fixed L, the exact potential difference from the circular radius is a positive square. -/
theorem circular_orbit_stability (l L r x : ℝ) (hl : 0 < l) (hr : 0 < r) (hx : 0 < x)
    (h : L^2 = r*l) :
    potential l L x - potential l L r = l*(x-r)^2/((x+l)^2*(r+l)) := by
  rw [circular_orbit_energy l L r hl hr h, potential, h]
  field_simp [(add_pos hr hl).ne', (add_pos hx hl).ne']; ring

theorem coordinate_time_antiderivative (l r : ℝ) (hr : 0 < r) :
    HasDerivAt (flightPrimitive l) ((1+l/r)^2) r := by
  have hl := (Real.hasDerivAt_log hr.ne').const_mul (2*l)
  have hp := (hasDerivAt_const r (l^2)).div (hasDerivAt_id r) hr.ne'
  have h := ((hasDerivAt_id r).add hl).sub hp
  convert h using 1
  · rfl
  · simp
    field_simp [hr.ne']; ring

end SSZP0CircularOrbits
