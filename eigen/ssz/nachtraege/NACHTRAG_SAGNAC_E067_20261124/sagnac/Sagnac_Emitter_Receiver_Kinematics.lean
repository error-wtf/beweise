import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # Sagnac kinematics for an ideal guided ring

`L` is the circumference measured at fixed inertial laboratory time. Two
signals are launched at the detector at `t = 0` and guided with inertial
speeds `+c` and `-c` along the unfolded circle. The detector moves at signed
speed `v`. Thus the relative advances, oriented along each signal, are
`(c - v)t` and `(c + v)t`. Coincidence on the ring is equality modulo `L`.

This models the imposed optical path, not a freely orbiting photon in vacuum.
The detector clock factor is the flat-spacetime factor at its constant speed;
no optical-medium or SSZ dynamics is assumed or derived.
-/

namespace SagnacKinematics

/-- Coincidence modulo the circumference in lifted arc-length coordinates. -/
def ReturnAt (L speed t : ℝ) : Prop := ∃ n : ℤ, speed * t = (n : ℝ) * L

/-- First coincidence after launch, excluding the trivial `t = 0` meeting. -/
def FirstReturn (L speed t : ℝ) : Prop :=
  0 < t ∧ ReturnAt L speed t ∧ ∀ u : ℝ, 0 < u → ReturnAt L speed u → t ≤ u

/-- The first positive return is one relative winding when the advance is positive. -/
theorem first_return {L speed : ℝ} (hL : 0 < L) (hh : 0 < speed) :
    FirstReturn L speed (L / speed) := by
  refine ⟨div_pos hL hh, ⟨1, ?_⟩, ?_⟩
  · simpa only [Int.cast_one, one_mul, mul_comm speed] using
      (div_mul_cancel₀ L hh.ne')
  · intro u hu h
    obtain ⟨n, hn⟩ := h
    have hp : 0 < (n : ℝ) * L := hn ▸ mul_pos hh hu
    have hn0 : 0 < (n : ℝ) := pos_of_mul_pos_left hp hL.le
    have hn0' : (0 : ℤ) < n := by exact_mod_cast hn0
    have hn1 : (1 : ℤ) ≤ n := by omega
    have hn1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    apply (div_le_iff₀ hh).2
    rw [mul_comm u, hn]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hn1' hL.le

/-- Uniqueness selects the physically relevant times without assuming their formula. -/
theorem first_return_eq {L speed t : ℝ} (hL : 0 < L) (hh : 0 < speed)
    (ht : FirstReturn L speed t) : t = L / speed := by
  have h0 := first_return hL hh
  exact le_antisymm (ht.2.2 _ h0.1 h0.2.1) (h0.2.2 _ ht.1 ht.2.1)

theorem first_returns {L c v : ℝ} (hL : 0 < L) (hm : -c < v) (hp : v < c) :
    FirstReturn L (c - v) (L / (c - v)) ∧ FirstReturn L (c + v) (L / (c + v)) :=
  ⟨first_return hL (sub_pos.mpr hp), first_return hL (by linarith)⟩

/-- The difference of the first reception times in the inertial lab coordinates. -/
theorem coordinate_delay {L c v tp tm : ℝ} (hL : 0 < L) (hm : -c < v) (hp : v < c)
    (htp : FirstReturn L (c - v) tp) (htm : FirstReturn L (c + v) tm) :
    tp - tm = 2 * L * v / (c ^ 2 - v ^ 2) := by
  have hp' : 0 < c - v := sub_pos.mpr hp
  have hm' : 0 < c + v := by linarith
  rw [first_return_eq hL hp' htp, first_return_eq hL hm' htm,
    show c ^ 2 - v ^ 2 = (c - v) * (c + v) by ring]
  field_simp [hp'.ne', hm'.ne']
  ring

/-- `dτ/dt` along the rotating detector worldline in flat spacetime. -/
noncomputable def detectorFactor (c v : ℝ) : ℝ := Real.sqrt (1 - (v / c) ^ 2)

/-- Conversion to one detector's proper-time difference at constant `v`. -/
theorem detector_delay {L c v tp tm : ℝ} (hL : 0 < L) (hm : -c < v) (hp : v < c)
    (htp : FirstReturn L (c - v) tp) (htm : FirstReturn L (c + v) tm) :
    detectorFactor c v * (tp - tm) = detectorFactor c v * (2 * L * v / (c ^ 2 - v ^ 2)) := by
  rw [coordinate_delay hL hm hp htp htm]

/-- A freely moving tangent ray at positive time has left the circle. -/
theorem tangent_ray_not_on_ring {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (R : ℝ) :
    R ^ 2 + (c * t) ^ 2 ≠ R ^ 2 := by
  have h : 0 < (c * t) ^ 2 := pow_pos (mul_pos hc ht) 2
  linarith

end SagnacKinematics

#print axioms SagnacKinematics.first_return
#print axioms SagnacKinematics.first_return_eq
#print axioms SagnacKinematics.first_returns
#print axioms SagnacKinematics.coordinate_delay
#print axioms SagnacKinematics.detector_delay
#print axioms SagnacKinematics.tangent_ray_not_on_ring
