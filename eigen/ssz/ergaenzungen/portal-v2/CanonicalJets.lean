import SSZCanonicalModel

namespace CanonicalJets
open SSZCanonicalModel HermiteBridgeExact

noncomputable def sp (x : ℝ) := -phi*Real.exp (-phi/x)/x^2
noncomputable def ss (x : ℝ) := Real.exp (-phi/x)*(2*phi/x^3-phi^2/x^4)
noncomputable def wp (x : ℝ) := -1/(2*x^2)
noncomputable def ws (x : ℝ) := 1/x^3
noncomputable def bp (x : ℝ) := slope width leftJet rightJet ((x-x0)/width)/width
noncomputable def bs (x : ℝ) := curvature width leftJet rightJet ((x-x0)/width)/width^2

theorem strong_d (x : ℝ) (hx : x ≠ 0) : HasDerivAt strong (sp x) x := by
  have A := (hasDerivAt_const x (-phi)).div (hasDerivAt_id x) hx
  have B := A.exp.const_sub 1
  convert B using 1
  · rfl
  · simp [sp, Pi.div_apply]
    ring

theorem strong_dd (x : ℝ) (hx : x ≠ 0) : HasDerivAt sp (ss x) x := by
  have A := (hasDerivAt_const x (-phi)).div (hasDerivAt_id x) hx
  have B := (A.exp.const_mul (-phi)).div ((hasDerivAt_id x).pow 2) (pow_ne_zero _ hx)
  convert B using 1
  · rfl
  · simp [ss, Pi.div_apply]
    field_simp [hx]
    ring

theorem weak_d (x : ℝ) (hx : x ≠ 0) : HasDerivAt weak (wp x) x := by
  have H := (hasDerivAt_const x (1:ℝ)).div ((hasDerivAt_id x).const_mul 2) (mul_ne_zero (by norm_num) hx)
  convert H using 1
  · rfl
  · simp [wp]
    field_simp [hx]

theorem weak_dd (x : ℝ) (hx : x ≠ 0) : HasDerivAt wp (ws x) x := by
  have H := (hasDerivAt_const x (-1:ℝ)).div (((hasDerivAt_id x).pow 2).const_mul 2)
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
  convert H using 1
  · rfl
  · norm_num [ws]
    field_simp [hx]

theorem hermite_d (h : ℝ) (l r : Jet) (t : ℝ) : HasDerivAt (value h l r) (slope h l r t) t := by
  rcases he : coeff h l r with ⟨a,b,c⟩
  simp only [HermiteBridgeExact.slope, he]
  have T := hasDerivAt_id t
  have H := ((((hasDerivAt_const t l.value).add (T.const_mul (h*l.slope))).add
    ((T.pow 2).const_mul (h^2*l.curvature/2))).add ((T.pow 3).const_mul a)).add
    ((T.pow 4).const_mul b) |>.add ((T.pow 5).const_mul c)
  convert H using 1
  · funext y
    simp only [value, he, Pi.add_apply, Pi.pow_apply, id_eq]
  · norm_num
    ring

theorem hermite_dd (h : ℝ) (l r : Jet) (t : ℝ) : HasDerivAt (slope h l r) (curvature h l r t) t := by
  rcases he : coeff h l r with ⟨a,b,c⟩
  simp only [curvature, he]
  have T := hasDerivAt_id t
  have H := (((hasDerivAt_const t (h*l.slope)).add (T.const_mul (h^2*l.curvature))).add
    ((T.pow 2).const_mul (3*a))).add ((T.pow 3).const_mul (4*b)) |>.add ((T.pow 4).const_mul (5*c))
  convert H using 1
  · funext y
    simp only [HermiteBridgeExact.slope, he, Pi.add_apply, Pi.pow_apply, id_eq]
  · norm_num
    ring

theorem bridge_d (x : ℝ) : HasDerivAt bridge (bp x) x := by
  have H := ((hasDerivAt_id x).sub_const x0).div_const width
  have K := (hermite_d width leftJet rightJet ((x-x0)/width)).scomp x H
  change HasDerivAt bridge ((1/width)*slope width leftJet rightJet ((x-x0)/width)) x at K
  convert K using 1
  unfold bp
  ring

theorem bridge_dd (x : ℝ) : HasDerivAt bp (bs x) x := by
  have H := ((hasDerivAt_id x).sub_const x0).div_const width
  have K := ((hermite_dd width leftJet rightJet ((x-x0)/width)).scomp x H).div_const width
  convert K using 1
  · rfl
  · simp [bs, div_eq_mul_inv, pow_two]
    ring

theorem seams : strong x0 = bridge x0 ∧ sp x0 = bp x0 ∧ ss x0 = bs x0 ∧
    bridge x1 = weak x1 ∧ bp x1 = wp x1 ∧ bs x1 = ws x1 := by
  rcases algebraic_endpoint_jets width leftJet rightJet with ⟨a,b,c,d,e,f⟩
  have h0 : (x0-x0)/width=0 := by simp
  have h1 : (x1-x0)/width=1 := by norm_num [x0,x1,width]
  have hn : width ≠ 0 := by norm_num [width]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa only [bridge,h0,leftJet] using a.symm
  · rw [bp,h0,b]; change sp x0 = width*sp x0/width; exact (mul_div_cancel_left₀ _ hn).symm
  · rw [bs,h0,c]; change ss x0 = width^2*ss x0/width^2; exact (mul_div_cancel_left₀ _ (pow_ne_zero _ hn)).symm
  · simpa only [bridge,h1,rightJet] using d
  · rw [bp,h1,e]; change width*wp x1/width = wp x1; exact mul_div_cancel_left₀ _ hn
  · rw [bs,h1,f]; change width^2*ws x1/width^2 = ws x1; exact mul_div_cancel_left₀ _ (pow_ne_zero _ hn)

end CanonicalJets
#print axioms CanonicalJets.strong_dd
#print axioms CanonicalJets.weak_dd
#print axioms CanonicalJets.bridge_dd
#print axioms CanonicalJets.seams
