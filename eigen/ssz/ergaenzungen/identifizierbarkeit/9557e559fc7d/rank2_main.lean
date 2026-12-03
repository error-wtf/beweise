import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

open ContinuousLinearMap

noncomputable def prodCovector (r φ : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  φ • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ

noncomputable def wCovector (r φ : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  (-(φ / (r * r))) • ContinuousLinearMap.fst ℝ ℝ ℝ + (r⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Determinanten-Kern (mini80): Matrix [[φ, r], [-φ/(r*r), 1/r]], det = 2φ/r ≠ 0. -/
theorem kernels_apply (r φ : ℝ) (hr : r ≠ 0) (hφ : φ ≠ 0) (a b : ℝ)
    (h₁ : φ * a + r * b = 0)
    (h₂ : -(φ / (r * r) * a) + r⁻¹ * b = 0) :
    a = 0 ∧ b = 0 := by
  have e2 : r⁻¹ * b = φ / (r * r) * a := by linarith
  have m2 : b * r = φ * a := by
    have e3 : r⁻¹ * b * (r * r) = φ * a := by
      rw [e2]
      field_simp
    rw [← e3]
    field_simp
  have hsum : φ * a + φ * a = 0 := by
    rw [← h₁, ← m2]
    ring
  have ha : φ * a = 0 := by linarith
  rcases mul_eq_zero.mp ha with hp | ha'
  · exact absurd hp hφ
  · refine ⟨ha', ?_⟩
    rw [ha'] at m2
    simp at m2
    rcases m2 with hb | hx
    · exact hb
    · exact absurd hx hr

/-- fderiv des u-Kanals: p ↦ p.2 * p.1 hat fderiv prodCovector (mini87). -/
theorem fderiv_prod (r φ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 * p.1) (prodCovector r φ) (r, φ) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, φ) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, φ) := hasFDerivAt_snd
  have hmul := hsnd.mul hfst
  convert hmul using 2
  simp [prodCovector]

/-- fderiv des w-Kanals: p ↦ p.2 * (p.1)⁻¹ hat fderiv wCovector (mini102). -/
theorem fderiv_div_direct (r φ : ℝ) (hr : r ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 * (p.1)⁻¹) (wCovector r φ) (r, φ) := by
  have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, φ) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2)
      (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, φ) := hasFDerivAt_snd
  have hinv : HasFDerivAt (fun p : ℝ × ℝ => (p.1)⁻¹)
      ((-((mulLeftRight ℝ ℝ) r⁻¹) r⁻¹).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) (r, φ) := by
    have h0 := hasFDerivAt_inv' (𝕜 := ℝ) (R := ℝ) hr
    exact h0.comp (r, φ) hfst
  have hprod := hsnd.mul hinv
  -- mulLeftRight_apply: mulLeftRight 𝕜 R x y z = x * z * y (@[simp])
  have key : ((-((mulLeftRight ℝ ℝ) r⁻¹) r⁻¹).comp (ContinuousLinearMap.fst ℝ ℝ ℝ))
      = (-((r : ℝ)⁻¹ * (r : ℝ)⁻¹)) • (ContinuousLinearMap.fst ℝ ℝ ℝ) :=
    ContinuousLinearMap.ext (fun p => by
      simp [ContinuousLinearMap.mulLeftRight_apply]
      ring)
  rw [key] at hprod
  rw [show (r, φ).2 = φ from rfl, show (r, φ).1 = r from rfl] at hprod
  have hprod2 : φ * -((r:ℝ)⁻¹ * (r:ℝ)⁻¹) = -(φ / (r * r)) := by
    field_simp
  have heq : (φ • (-((r : ℝ)⁻¹ * (r : ℝ)⁻¹) • (ContinuousLinearMap.fst ℝ ℝ ℝ))
      + (r⁻¹) • (ContinuousLinearMap.snd ℝ ℝ ℝ)) = wCovector r φ := by
    rw [wCovector]
    simp only [smul_smul]
    rw [hprod2]
  rw [← heq]
  exact hprod

/-- HAUPTTHEOREM (Rang 2): Die kombinierte Observable (u, w) = (φ·r_s, φ/r_s) ist
    im Punkt (r, φ) voll flächenspannend: der fderiv ist injektiv, also hat die
    Beobachtungsabbildung J_{u,w} den vollen Rang 2 (det J = 2φ/r ≠ 0). -/
theorem rank2_main (r φ : ℝ) (hr : r ≠ 0) (hφ : φ ≠ 0) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => (p.2 * p.1, p.2 * (p.1)⁻¹)) (r, φ)) := by
  have hu : HasFDerivAt (fun p : ℝ × ℝ => (p.2 * p.1, p.2 * (p.1)⁻¹))
      ((prodCovector r φ).prod (wCovector r φ)) (r, φ) :=
    HasFDerivAt.prodMk (fderiv_prod r φ) (fderiv_div_direct r φ hr)
  have hfd : fderiv ℝ (fun p : ℝ × ℝ => (p.2 * p.1, p.2 * (p.1)⁻¹)) (r, φ)
      = (prodCovector r φ).prod (wCovector r φ) :=
    hu.fderiv
  rw [hfd]
  rw [injective_iff_map_eq_zero ((prodCovector r φ).prod (wCovector r φ))]
  intro x hx
  obtain ⟨a, b⟩ := x
  have hprod0 : ((prodCovector r φ).prod (wCovector r φ)) (a, b) = 0 := hx
  have hw : (prodCovector r φ) (a, b) = 0 ∧ (wCovector r φ) (a, b) = 0 := by
    simpa [ContinuousLinearMap.prod_apply] using hprod0
  have h10 : φ * a + r * b = 0 := by
    simpa [prodCovector, smul_eq_mul] using hw.1
  have h20 : -(φ / (r * r) * a) + r⁻¹ * b = 0 := by
    simpa [wCovector, smul_eq_mul] using hw.2
  obtain ⟨ha, hb⟩ := kernels_apply r φ hr hφ a b h10 h20
  exact Prod.ext ha hb

-- Axiom-Check: nur propext, Classical.choice, Quot.sound erwartet.
#print axioms rank2_main
