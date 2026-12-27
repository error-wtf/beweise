import V27Bounds
open SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau SSZ.M1
namespace SSZ.V27
theorem old_envelope_impossible {k d : ℝ} (hk : 0 < k) (hd : 0 < d) :
    ¬ ∀ r : ℝ, 0 < r → k*r*d ≤ 1 := by
  intro h
  have hh := h (2/(k*d)) (by positivity)
  field_simp at hh
  linarith

theorem inner_patch {G L r d z : ℝ} (hg : 0 < G) (hr : 0 < r)
    (hs : r ≤ G*d) (h : d ≤ (r + L^2*z^4/r)/(2*G)) :
    G*r*d ≤ L^2*z^4 := by
  field_simp at h
  nlinarith [mul_le_mul_of_nonneg_right hs hr.le]

theorem inner_hardy {G L r d z : ℝ} (hg : 0 < G) (hr : 0 < r)
    (hd : 0 < d) (hz : 0 < z) (h : G*r*d ≤ L^2*z^4) :
    d^2/z^8 ≤ (L^4/G^2)/r^2 := by
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  field_simp
  nlinarith

theorem outer_mass {G L d z : ℝ} (hg : 0 < G) (hz : 0 < z)
    (h : G*(G*d)*d ≤ L^2*z^4) :
    d^2/z^8 ≤ (L^2/G^2)/z^4 := by
  field_simp
  nlinarith

theorem no_split {a b e t : ℝ} (ha : t*e < a) (hb : (1-t)*e ≤ b) :
    ¬ a+b ≤ e := by linarith

theorem plateau_of_mixed_estimate (p : Parameters) {C : ℝ} (hc : 0 ≤ C)
    (hm : ∀ u : QuarticDomain p,
      let d := asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2)
      0 < d → J4 p u * d^2 ≤ C * (matterT u.1.1 + weightedV p u.1.1 u.1.2))
    (hsub : ∀ Q > 0, quarticInfimum p Q < asymptoticPlateau p →
      ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u) :
    FinitePlateauTarget p := by
  refine (finitePlateauTarget_iff p).mpr ⟨⟨C, fun u => ?_⟩, hsub⟩
  let d := asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2)
  let t := matterT u.1.1 + weightedV p u.1.1 u.1.2
  have ht : 0 ≤ t := add_nonneg (matterT_nonnegative _) (weightedV_nonnegative _ _ _)
  have hj := concrete_J_positive p u
  rw [show asymptoticPlateau p - H4 p u = d - t by unfold d t H4; ring]
  by_cases hd : 0 < d
  · have hh : J4 p u * d^2 ≤ C*t := hm u hd
    have hp : 0 < t := by
      by_contra! h
      exact (not_lt.mpr (hh.trans (mul_nonpos_of_nonneg_of_nonpos hc h))) (by positivity)
    exact deficit_of_weighted_bound hj hp hh
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith : d-t ≤ 0)).trans hc
end SSZ.V27
