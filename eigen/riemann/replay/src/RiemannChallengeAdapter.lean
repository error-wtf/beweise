module

public import RiemannChallenge
public import ThetaMellinExplicitBand

/-! # Compare the existing proof chain against a Mathlib-only specification -/

public section

namespace RiemannChallengeAdapter

open RiemannChallenge ThetaMellinExchange ThetaMellinExplicitBand ThetaMellinXi

/-- Compare the functions themselves, not only their zeros. -/
theorem literal_mellin_eq_halfXi : mellin thetaSeries = halfXi :=
  thetaSeries_mellin_eq_extension

/-- Certify the stated reduction without supplying its right-hand premise. -/
theorem rh_iff_halfXi_above_one_fifth : Statement := by
  simpa only [Statement, literal_mellin_eq_halfXi] using rh_iff_theta_mellin_above_one_fifth

end RiemannChallengeAdapter
