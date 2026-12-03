import CanonicalJets

open SSZCanonicalModel CanonicalJets HermiteBridgeExact

private theorem hscale {a : ℝ} (h : a ≠ 0) : width*a ≠ a ∧ width^2*a ≠ a := by
  norm_num [width]
  exact ⟨by intro e; apply h; linarith, by intro e; apply h; linarith⟩

/-- At the actual left seam the first and second normalized jets are not the physical jets. -/
theorem rejects_unscaled_strong :
    deriv (value width leftJet rightJet) 0 ≠ leftJet.slope ∧
      deriv (deriv (value width leftJet rightJet)) 0 ≠ leftJet.curvature := by
  have hp : 0 < phi := by unfold phi; positivity
  have hx : 0 < x0 := by norm_num [x0]
  have hs : Real.sqrt (5:ℝ) < 3 := by
    have hh := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (Real.sqrt_nonneg 5)]
  have he : phi < 2*x0 := by unfold phi x0; linarith
  have hsn : leftJet.slope ≠ 0 := by
    change -phi * Real.exp (-phi/x0) / x0^2 ≠ 0
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hp.ne') (Real.exp_ne_zero _)) (pow_ne_zero _ hx.ne')
  have hcn : leftJet.curvature ≠ 0 := by
    change Real.exp (-phi/x0)*(2*phi/x0^3-phi^2/x0^4) ≠ 0
    have h : 2*phi/x0^3-phi^2/x0^4 = phi*(2*x0-phi)/x0^4 := by field_simp [hx.ne']
    rw [h]
    exact mul_ne_zero (Real.exp_ne_zero _) (div_ne_zero (mul_ne_zero hp.ne' (sub_pos.mpr he).ne') (pow_ne_zero _ hx.ne'))
  have HD : deriv (value width leftJet rightJet) = slope width leftJet rightJet :=
    funext fun x => (hermite_d width leftJet rightJet x).deriv
  rw [HD, (hermite_dd width leftJet rightJet 0).deriv]
  rcases algebraic_endpoint_jets width leftJet rightJet with ⟨_,j1,j2,_,_,_⟩
  rw [j1,j2]
  exact ⟨(hscale hsn).1,(hscale hcn).2⟩

theorem rejects_unscaled_weak :
    deriv (value width leftJet rightJet) 1 ≠ rightJet.slope ∧
      deriv (deriv (value width leftJet rightJet)) 1 ≠ rightJet.curvature := by
  have HD : deriv (value width leftJet rightJet) = slope width leftJet rightJet :=
    funext fun x => (hermite_d width leftJet rightJet x).deriv
  rw [HD, (hermite_dd width leftJet rightJet 1).deriv]
  rcases algebraic_endpoint_jets width leftJet rightJet with ⟨_,_,_,_,j1,j2⟩
  rw [j1,j2]
  norm_num [width,rightJet,x1]

#print axioms rejects_unscaled_strong
#print axioms rejects_unscaled_weak
