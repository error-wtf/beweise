import Mathlib

/-! Ein monotoner Streuast, ohne Mehrfachbilder. κ > 0 bezeichnet die
abstoßende Coulomb-Kopplung. Alle Winkel sind im Bogenmaß. -/
set_option autoImplicit false
namespace CarmenCore.V25.Scattering
open Real

noncomputable def impact (κ E θ : ℝ) : ℝ :=
  κ / (2*E) * (cos (θ/2) / sin (θ/2))

theorem impact_derivative (κ E θ : ℝ) (hs : sin (θ/2) ≠ 0) :
    HasDerivAt (impact κ E) (-(κ/(4*E))/sin (θ/2)^2) θ := by
  have t := (hasDerivAt_id' θ).div_const 2
  have h := ((t.cos).div t.sin hs).const_mul (κ/(2*E))
  unfold impact
  convert h using 1
  have htr := sin_sq_add_cos_sq (θ/2)
  rw [show -(κ/(4*E))/sin (θ/2)^2 =
      -(κ/(4*E)) * (sin (θ/2)^2 + cos (θ/2)^2)/sin (θ/2)^2 by rw [htr,mul_one]]
  ring

theorem rutherford {κ E θ : ℝ} (hk : 0 < κ) (he : 0 < E)
    (ht : 0 < θ) (hu : θ < π) :
    impact κ E θ / sin θ * |deriv (impact κ E) θ| =
      (κ/(4*E))^2 / sin (θ/2)^4 := by
  have hs : 0 < sin (θ/2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hc : 0 < cos (θ/2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h2 : sin θ = 2*sin (θ/2)*cos (θ/2) := by
    simpa only [mul_div_cancel₀ θ (two_ne_zero : (2:ℝ) ≠ 0)] using sin_two_mul (θ/2)
  rw [(impact_derivative κ E θ hs.ne').deriv, neg_div, abs_neg, abs_of_pos (by positivity), h2]
  unfold impact
  field_simp
  ring

/-- Der Querschnitt liefert die Ableitung von b² auf einem fallenden Ast. -/
theorem inverse_slope {b : ℝ → ℝ} {θ u σ : ℝ} (hb : HasDerivAt b u θ)
    (hu : u ≤ 0) (hs : sin θ ≠ 0) (hσ : σ = b θ / sin θ * |u|) :
    HasDerivAt (fun t => b t ^ 2) (-2*sin θ*σ) θ := by
  rw [hσ,abs_of_nonpos hu]
  convert hb.pow 2 using 1
  norm_num
  field_simp

/-- Ein gemeinsamer positiver konformer Faktor lässt den optischen Quotienten unverändert. -/
theorem conformal_ambiguity (A B w : ℝ) (hw : 0 < w) :
    w*B/(w*A) = B/A := mul_div_mul_left _ _ hw.ne'

end CarmenCore.V25.Scattering
#print axioms CarmenCore.V25.Scattering.impact_derivative
#print axioms CarmenCore.V25.Scattering.rutherford
#print axioms CarmenCore.V25.Scattering.inverse_slope
#print axioms CarmenCore.V25.Scattering.conformal_ambiguity
