import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Fixed-charge estimates and exact scaling of the reduced energy.
    This file does not claim existence of minimizers of a PDE. -/
theorem cap_energy_lower (Q J T V W m d : ℝ)
    (hJ : 0 < J) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hV : (m*d)^2*J ≤ V) :
    m*d*Q ≤ Q^2/(4*J)+T+V+W := by
  have hp : 0 ≤ (Q-2*(m*d)*J)^2/(4*J) := by positivity
  have hh : (Q-2*(m*d)*J)^2/(4*J) =
      Q^2/(4*J)+(m*d)^2*J-m*d*Q := by
    field_simp [ne_of_gt hJ]
    ring
  linarith

theorem cap_energy_positive (Q J T V W m d : ℝ)
    (hQ : 0 < Q) (hm : 0 < m) (hd : 0 < d)
    (hJ : 0 < J) (hT : 0 ≤ T) (hW : 0 ≤ W)
    (hV : (m*d)^2*J ≤ V) :
    0 < Q^2/(4*J)+T+V+W := by
  have hp : 0 < m*d*Q := by positivity
  exact lt_of_lt_of_le hp (cap_energy_lower Q J T V W m d hJ hT hW hV)

theorem weighted_potential_pointwise (chi d m u P : ℝ)
    (hc : 0 < chi) (hd : 0 < d) (hcd : d ≤ chi)
    (hu : 0 ≤ u) (hp : m^2*u ≤ P) :
    (m*d)^2*(u/chi^4) ≤ P/chi^2 := by
  have hh : 0 ≤ (chi-d)*(chi+d) := mul_nonneg (sub_nonneg.mpr hcd) (by linarith)
  have hs : d^2 ≤ chi^2 := by nlinarith
  have hmu : 0 ≤ m^2*u := by positivity
  have h1 := mul_le_mul_of_nonneg_right hs hmu
  have h2 := mul_le_mul_of_nonneg_right hp (sq_nonneg chi)
  apply (le_div_iff₀ (show 0 < chi^2 by positivity)).2
  calc
    (m*d)^2*(u/chi^4)*chi^2 = (d^2*(m^2*u))/chi^2 := by
      field_simp [ne_of_gt hc] <;> ring
    _ ≤ P := by
      apply (div_le_iff₀ (show 0 < chi^2 by positivity)).2
      nlinarith only [h1,h2]

theorem collapse_charge_scaling (Q m a : ℝ)
    (hQ : 0 < Q) (hm : 0 < m) (ha : 0 < a) :
    Q^2/(4*(a^4*(Q/(2*m)/a^3))) = m*Q/(2*a) := by
  field_simp [ne_of_gt hQ,ne_of_gt hm,ne_of_gt ha] <;> ring

theorem collapse_potential_scaling (Q m a : ℝ)
    (hm : 0 < m) (ha : 0 < a) :
    a^2*m^2*(Q/(2*m)/a^3)=m*Q/(2*a) := by
  field_simp [ne_of_gt hm,ne_of_gt ha] <;> ring

theorem cap_scaling_energy (K T V W L : ℝ) :
    L^3*K+L*T+L^3*V+L*W =
      L^3*(K+T+V+W)-(L^3-L)*(T+W) := by ring

theorem quartic_scaling_energy (K T V W2 W4 L : ℝ) :
    L^3*K+L*T+L^3*V+L*W2+W4/L =
      L^3*(K+T+V+W2+W4)-
        (L^3-L)*(T+W2)-(L^3-1/L)*W4 := by ring

theorem scaling_strict_gain (L X W : ℝ)
    (hL : 1 < L) (hX : 0 < X) (hW : 0 ≤ W) :
    0 < (L^3-L)*X+(L^3-1/L)*W := by
  have hp : 0 < L := by linarith
  have h1 : 0 < L^3-L := by
    have h := mul_pos hp (mul_pos (sub_pos.mpr hL) (show 0 < L+1 by linarith))
    nlinarith
  have h2 : 1/L ≤ 1 := by
    apply (div_le_iff₀ hp).2
    linarith
  have h3 : 0 ≤ L^3-1/L := by linarith
  exact add_pos_of_pos_of_nonneg (mul_pos h1 hX) (mul_nonneg h3 hW)

theorem quartic_gap_from_small_energy (E E0 m Q : ℝ)
    (h : E ≤ E0 → m*Q/4 ≤ E) :
    min E0 (m*Q/4) ≤ E := by
  by_cases hE : E ≤ E0
  · exact le_trans (min_le_right _ _) (h hE)
  · exact le_trans (min_le_left _ _) (le_of_lt (lt_of_not_ge hE))

theorem small_energy_gap_positive (E E0 m Q : ℝ)
    (he : 0 < E0) (hm : 0 < m) (hq : 0 < Q)
    (h : E ≤ E0 → m*Q/4 ≤ E) :
    0 < E := by
  have hp : 0 < m*Q/4 := by positivity
  exact lt_of_lt_of_le (lt_min he hp) (quartic_gap_from_small_energy E E0 m Q h)

theorem gradient_characteristic_excess (ell w g k : ℝ)
    (hl : 0 < ell) (hw : 0 < w) (hg : 0 < g) :
    1 < 1+2*ell^2*w*g+4*ell^2*w*k^2 := by
  have h1 : 0 < 2*ell^2*w*g := by positivity
  have h2 : 0 ≤ 4*ell^2*w*k^2 := by positivity
  linarith

theorem positive_principal_matrix_direction (ell w g k normk : ℝ)
    (hw : 0 ≤ w) (hg : 0 ≤ g) (hn : 0 < normk) :
    0 < (1+2*ell^2*w*g)*normk+4*ell^2*w*k^2 := by
  have h1 : 0 ≤ 2*ell^2*w*g := by positivity
  have h2 : 0 ≤ 4*ell^2*w*k^2 := by positivity
  have h3 : 0 < (1+2*ell^2*w*g)*normk := mul_pos (by linarith) hn
  linarith

end SSZPaper

#print axioms SSZPaper.cap_energy_lower
#print axioms SSZPaper.cap_energy_positive
#print axioms SSZPaper.weighted_potential_pointwise
#print axioms SSZPaper.collapse_charge_scaling
#print axioms SSZPaper.collapse_potential_scaling
#print axioms SSZPaper.cap_scaling_energy
#print axioms SSZPaper.quartic_scaling_energy
#print axioms SSZPaper.scaling_strict_gain
#print axioms SSZPaper.quartic_gap_from_small_energy
#print axioms SSZPaper.small_energy_gap_positive
#print axioms SSZPaper.gradient_characteristic_excess
#print axioms SSZPaper.positive_principal_matrix_direction
