import Mathlib

/-!
# RH-Audit P0: Entladung der Profil-Ursprungs-Pflicht (Freeze-Register Q5)

Das Freeze-Register (rh-second-formal-closure.3mizz8_l/CLOSURE_REGISTER.md, Zeile 14)
markiert Q5 "Profile P,T" als **offen im Lean-Kernel** mit der Teilverpflichtung:
p(0) = 0 und Φ'''(0) = 0 bei geradem C³-Profil; T(0) = 0 bei P(0) > 0.

Diese Datei entlaedt genau diese Teilverpflichtung gegen die Doc-Definitionen
§1 (RH_PROOF_CANDIDATE_COMPLETE.md, Zeile 44-45):
P = Φ'',  T = (2Φ'Φ'' − Φ''')/Φ''.

Konsequenz fuer die operative Kette: das Hypothesenpaar
(hk : k 0 = 0, hT : T 0 = 0) in `RHRiccatiCorrection.correction_boundary_necessary`
(Freeze-Replay) ist fuer gerade Profile keine freie Annahme, sondern eine
bewiesene Eigenschaft des Profils am Ursprung. Keine RH-Aussage, kein Import
aus SSZ, kein Fit.
-/

namespace RHAuditProfileOrigin

/-- Gerade Funktion, in 0 differenzierbar ⇒ Ableitung in 0 verschwindet. -/
theorem even_deriv_at_zero {g : ℝ → ℝ} (heven : ∀ x, g (-x) = g x)
    (hd : DifferentiableAt ℝ g 0) : deriv g 0 = 0 := by
  have h0 : HasDerivAt g (deriv g 0) (-(0:ℝ)) := by
    rw [neg_zero]
    exact hd.hasDerivAt
  have hfun : HasDerivAt (fun w => g (-w)) (-(deriv g 0)) 0 := by
    simpa [Function.comp_def] using h0.comp (0:ℝ) (hasDerivAt_id (0:ℝ)).neg
  have hrefl : HasDerivAt g (deriv g 0) 0 := hd.hasDerivAt
  have heq : (fun x => g (-x)) = g := funext heven
  rw [heq] at hfun
  have hu := HasDerivAt.unique hfun hrefl
  linarith

/-- Gerades C²-Profil: die zweite Ableitung ist gerade. -/
theorem even_second_deriv {f : ℝ → ℝ} (heven : ∀ x, f (-x) = f x)
    (h1 : Differentiable ℝ f) (h2 : Differentiable ℝ (deriv f)) (x : ℝ) :
    deriv (deriv f) (-x) = deriv (deriv f) x := by
  have key : ∀ y : ℝ, deriv f y = -(deriv f (-y)) := by
    intro y
    have hcomp : HasDerivAt (fun w => f (-w)) (-(deriv f (-y))) y := by
      simpa [Function.comp_def] using (h1 (-y)).hasDerivAt.comp y (hasDerivAt_id y).neg
    have hfun : HasDerivAt f (deriv f y) y := (h1 y).hasDerivAt
    have heq : (fun w => f (-w)) = f := funext heven
    rw [heq] at hcomp
    have hu := HasDerivAt.unique hcomp hfun
    linarith
  have hR : HasDerivAt (fun y => -(deriv f (-y))) (deriv (deriv f) (-x)) x := by
    have hinner : HasDerivAt (fun w => deriv f (-w)) (-(deriv (deriv f) (-x))) x := by
      simpa [Function.comp_def] using (h2 (-x)).hasDerivAt.comp x (hasDerivAt_id x).neg
    refine hinner.neg.congr_deriv ?_
    rw [neg_neg]
  have hcongr : (fun y => deriv f y) = (fun y => -(deriv f (-y))) := funext key
  have hL : HasDerivAt (fun y => -(deriv f (-y))) (deriv (deriv f) x) x := by
    rw [← hcongr]
    exact (h2 x).hasDerivAt
  exact (hL.unique hR).symm

/-- Register Q5, erste Teilverpflichtung: gerades C³-Profil ⇒
p(0) = Φ'(0) = 0 und Φ'''(0) = 0. -/
theorem profile_origin_odd_moments {Φ : ℝ → ℝ} (heven : ∀ x, Φ (-x) = Φ x)
    (h1 : Differentiable ℝ Φ) (h2 : Differentiable ℝ (deriv Φ))
    (h3 : Differentiable ℝ (deriv (deriv Φ))) :
    deriv Φ 0 = 0 ∧ deriv (deriv (deriv Φ)) 0 = 0 :=
  ⟨even_deriv_at_zero heven (h1 0),
   even_deriv_at_zero (even_second_deriv heven h1 h2) (h3 0)⟩

/-- Doc §1: P = Φ''. -/
noncomputable def bigP (Φ : ℝ → ℝ) : ℝ → ℝ := fun x => deriv (deriv Φ) x

/-- Doc §1: T = (2Φ'Φ'' − Φ''')/Φ''. -/
noncomputable def bigT (Φ : ℝ → ℝ) : ℝ → ℝ :=
  fun x => (2 * deriv Φ x * deriv (deriv Φ) x - deriv (deriv (deriv Φ)) x) / deriv (deriv Φ) x

/-- Register Q5, zweite Teilverpflichtung: T(0) = 0 bei P(0) > 0.
Zusaetzlich wird P(0) ≠ 0 mitgeliefert, d.h. der Quotient ist genuin definiert. -/
theorem bigT_origin_zero {Φ : ℝ → ℝ} (heven : ∀ x, Φ (-x) = Φ x)
    (h1 : Differentiable ℝ Φ) (h2 : Differentiable ℝ (deriv Φ))
    (h3 : Differentiable ℝ (deriv (deriv Φ)))
    (hP : 0 < deriv (deriv Φ) 0) :
    deriv Φ 0 = 0 ∧ deriv (deriv (deriv Φ)) 0 = 0 ∧ bigT Φ 0 = 0 ∧ deriv (deriv Φ) 0 ≠ 0 := by
  have hodd := profile_origin_odd_moments heven h1 h2 h3
  refine ⟨hodd.1, hodd.2, ?_, hP.ne'⟩
  have hnum : (2:ℝ) * deriv Φ 0 * deriv (deriv Φ) 0 - deriv (deriv (deriv Φ)) 0 = 0 := by
    rw [hodd.1, hodd.2]
    ring
  simp only [bigT]
  rw [hnum, zero_div]

end RHAuditProfileOrigin

#print axioms RHAuditProfileOrigin.even_deriv_at_zero
#print axioms RHAuditProfileOrigin.even_second_deriv
#print axioms RHAuditProfileOrigin.profile_origin_odd_moments
#print axioms RHAuditProfileOrigin.bigT_origin_zero
