import SSZP0ExactIsotropic
import SSZP0CircularOrbits

open SSZP0ExactIsotropic SSZP0CircularOrbits

example (l r : ℝ) (hr : 0 < r) :
    HasDerivAt (radius l) (Real.exp (-l/r) * (1+l/r)) r :=
  isotropic_radius_derivative l r hr

example (l r : ℝ) (hl : 0 < l) (hr : 0 < r) :
    r * deriv (lapse l) r ≠ 2 * lapse l r := p0_no_positive_photon_sphere l r hl hr

#print axioms isotropic_radius_derivative
#print axioms isotropic_metric_pullback
#print axioms isotropic_radius_strictMono
#print axioms asymptotic_normalization
#print axioms potential_derivative
#print axioms p0_no_positive_photon_sphere
#print axioms p0_null_potential_derivative
#print axioms circular_orbit_angular_momentum
#print axioms circular_orbit_energy
#print axioms circular_orbit_stability
#print axioms coordinate_time_antiderivative
