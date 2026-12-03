import rank2_main
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SSZ D,N-Verkettung V1 (Stufe 1) — HAUPTTEIL

Verkettungssatz: die zusammengesetzte Modellabbildung
  F(r_s, phi) = (D(r; u), N(r; w)),  u = phi*r_s,  w = phi/r_s
hat fuer positive Parameter und Messradien vollen Rang 2:
  det J_{D,N} = (2 phi / r_s) * cD * cN  != 0  mit
  cD = -e^(-u/r) / (r (2 - e^(-u/r))^2),  cN = r e^(-w r).

Aufbauend auf dem eingefrorenen rank2_main V1 (fderiv_prod,
fderiv_div_direct, kernels_apply). Struktur wie im Freeze:
HasFDerivAt-Bausteine, fderiv-Eindeutigkeit, dann
injective_iff_map_eq_zero + kernels_apply mit diagonal skalierten Zeilen.
-/

noncomputable def bigD (u r : ℝ) : ℝ := (2 - Real.exp (-u / r))⁻¹

noncomputable def bigN (w r : ℝ) : ℝ := 1 - Real.exp (-w * r)

/-- **D-Kanal:** d/du [1/(2 - e^(-u/r))] = -e^(-u/r) / (r (2 - e^(-u/r))^2),
    gültig für u/r > 0 (physikalischer Bereich). -/
theorem bigD_deriv_u (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) :
    HasDerivAt (fun t => bigD t r)
      (-Real.exp (-u / r) / (r * (2 - Real.exp (-u / r)) ^ 2)) u := by
  have h : HasDerivAt (fun t => -t / r) (-1 / r) u :=
    (hasDerivAt_id u).neg.div_const r
  have hex : HasDerivAt (fun t => Real.exp (-t / r))
      (Real.exp (-u / r) * (-1 / r)) u := HasDerivAt.exp h
  have h2 : HasDerivAt (fun t => 2 - Real.exp (-t / r))
      (0 - Real.exp (-u / r) * (-1 / r)) u := (hasDerivAt_const u 2).sub hex
  have hneg : -u / r < 0 := by
    have h1 : -u / r = -(u / r) := by ring
    rw [h1]
    linarith
  have hlt : Real.exp (-u / r) < Real.exp 0 := Real.exp_lt_exp.mpr hneg
  have hlt1 : Real.exp (-u / r) < 2 := by
    have h0 : Real.exp 0 = 1 := by simp
    rw [h0] at hlt
    linarith
  have hne : (fun t => 2 - Real.exp (-t / r)) u ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt hlt1)
  have hinv : HasDerivAt (fun t => bigD t r)
      (-(0 - Real.exp (-u / r) * (-1 / r)) / (2 - Real.exp (-u / r)) ^ 2) u :=
    h2.inv hne
  have hnorm : -(0 - Real.exp (-u / r) * (-1 / r)) / (2 - Real.exp (-u / r)) ^ 2
      = -Real.exp (-u / r) / (r * (2 - Real.exp (-u / r)) ^ 2) := by
    field_simp
    ring
  exact hinv.congr_deriv hnorm

/-- **N-Kanal:** d/dw [1 - e^(-w r)] = r e^(-w r). -/
theorem bigN_deriv_w (w r : ℝ) :
    HasDerivAt (fun t => bigN t r) (r * Real.exp (-w * r)) w := by
  have hw : HasDerivAt (fun t => -t * r) (-1 * r) w :=
    (hasDerivAt_id w).neg.mul_const r
  have hexp : HasDerivAt (fun t => Real.exp (-t * r))
      (Real.exp (-w * r) * (-1 * r)) w := HasDerivAt.exp hw
  have hfin : HasDerivAt (fun t => 1 - Real.exp (-t * r))
      (0 - Real.exp (-w * r) * (-1 * r)) w := (hasDerivAt_const w 1).sub hexp
  have hnorm : 0 - Real.exp (-w * r) * (-1 * r) = r * Real.exp (-w * r) := by ring
  exact hfin.congr_deriv hnorm

/-- Diagonalfaktor des D-Kanals: cD = dD/du am Punkt (u/r > 0). -/
noncomputable def cD (u r : ℝ) : ℝ :=
  -Real.exp (-u / r) / (r * (2 - Real.exp (-u / r)) ^ 2)

/-- Diagonalfaktor des N-Kanals: cN = dN/dw am Punkt. -/
noncomputable def cN (w r : ℝ) : ℝ :=
  r * Real.exp (-w * r)

/-- cD ≠ 0 im physikalischen Bereich (u/r > 0, r ≠ 0). -/
theorem cD_ne_zero (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) : cD u r ≠ 0 := by
  have hneg : -u / r < 0 := by
    have h1 : -u / r = -(u / r) := by ring
    rw [h1]
    linarith
  have hlt : Real.exp (-u / r) < Real.exp 0 := Real.exp_lt_exp.mpr hneg
  have hlt1 : Real.exp (-u / r) < 2 := by
    have h0 : Real.exp 0 = 1 := by simp
    rw [h0] at hlt
    linarith
  have hgt : (0:ℝ) < 2 - Real.exp (-u / r) := by linarith
  have hne : (2 - Real.exp (-u / r)) ≠ 0 := ne_of_gt hgt
  unfold cD
  exact div_ne_zero (neg_ne_zero.mpr (Real.exp_ne_zero _))
    (mul_ne_zero hr (pow_ne_zero 2 hne))

/-- cN ≠ 0 (r ≠ 0). -/
theorem cN_ne_zero (w r : ℝ) (hr : r ≠ 0) : cN w r ≠ 0 := by
  unfold cN
  exact mul_ne_zero hr (Real.exp_ne_zero _)

open ContinuousLinearMap in
/-- D-Kanal als HasFDerivAt: bigD ∘ (p.2 * p.1), Kettenregel über
    toSpanSingleton-Komposition und `smul_comp` (rfl-Umformung). -/
theorem fderiv_D (rs φ r : ℝ) (hr : r ≠ 0) (hpos : 0 < φ * rs / r) :
    HasFDerivAt (fun p : ℝ × ℝ => bigD (p.2 * p.1) r)
      ((cD (φ * rs) r) • (prodCovector rs φ)) (rs, φ) := by
  have hc : HasDerivAt (fun t => bigD t r) (cD (φ * rs) r) (φ * rs) :=
    bigD_deriv_u _ _ hr hpos
  -- Kettenregel: (toSpanSingleton cD) ∘SL prodCovector = cD • prodCovector
  have hcomp := hc.hasFDerivAt.comp (rs, φ) (fderiv_prod rs φ)
  have hsmul : (toSpanSingleton ℝ (cD (φ * rs) r)).comp (prodCovector rs φ)
      = (cD (φ * rs) r) • (prodCovector rs φ) := by
    ext (v1 v2)
    simp only [comp_apply, toSpanSingleton_apply, smul_apply, smul_eq_mul]
    case hr => simp only [comp_apply, toSpanSingleton_apply, smul_apply, smul_eq_mul]; ring
    case hl => ring
  exact hcomp.congr_fderiv hsmul

open ContinuousLinearMap in
/-- N-Kanal als HasFDerivAt: bigN ∘ (p.2 / p.1). -/
theorem fderiv_N (rs φ r : ℝ) (hrs : rs ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ => bigN (p.2 / p.1) r)
      ((cN (φ / rs) r) • (wCovector rs φ)) (rs, φ) := by
  have hc : HasDerivAt (fun t => bigN t r) (cN (φ / rs) r) (φ / rs) :=
    bigN_deriv_w _ r
  have hcomp := hc.hasFDerivAt.comp (rs, φ) (fderiv_div_direct rs φ hrs)
  have hsmul : (toSpanSingleton ℝ (cN (φ / rs) r)).comp (wCovector rs φ)
      = (cN (φ / rs) r) • (wCovector rs φ) := by
    ext (v1 v2)
    simp only [comp_apply, toSpanSingleton_apply, smul_apply, smul_eq_mul]
    case hr => simp only [comp_apply, toSpanSingleton_apply, smul_apply, smul_eq_mul]; ring
    case hl => ring
  exact hcomp.congr_fderiv hsmul

open ContinuousLinearMap in
/-- Verkettetes fderiv gesamt: J_{D,N} = diag(cD, cN) · J_{u,w}. -/
theorem fderiv_DN (rs φ r : ℝ) (hrs : rs ≠ 0) (hr : r ≠ 0) (hpos : 0 < φ * rs / r) :
    HasFDerivAt (fun p : ℝ × ℝ => (bigD (p.2 * p.1) r, bigN (p.2 / p.1) r))
      (((cD (φ * rs) r) • (prodCovector rs φ)).prod
       ((cN (φ / rs) r) • (wCovector rs φ)))
      (rs, φ) :=
  HasFDerivAt.prodMk (fderiv_D rs φ r hr hpos) (fderiv_N rs φ r hrs)

/-- **HAUPTTHEOREM (Verkettung):** Für positive endliche Parameter
    (rs ≠ 0, φ ≠ 0, r ≠ 0, φ·rs/r > 0) ist der fderiv von
    (r_s, φ) ↦ (D, N) = (1/(2-e^(-u/r)), 1-e^(-w r)) injektiv —
    det J_{D,N} = (2φ/r_s) · cD · cN ≠ 0. -/
theorem rank2_DN_main (rs φ r : ℝ) (hrs : rs ≠ 0) (hφ : φ ≠ 0) (hr : r ≠ 0)
    (hpos : 0 < φ * rs / r) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => (bigD (p.2 * p.1) r, bigN (p.2 / p.1) r)) (rs, φ)) := by
  have hu : HasFDerivAt (fun p : ℝ × ℝ => (bigD (p.2 * p.1) r, bigN (p.2 / p.1) r))
      (((cD (φ * rs) r) • (prodCovector rs φ)).prod
       ((cN (φ / rs) r) • (wCovector rs φ))) (rs, φ) :=
    fderiv_DN rs φ r hrs hr hpos
  have hfd : fderiv ℝ (fun p : ℝ × ℝ => (bigD (p.2 * p.1) r, bigN (p.2 / p.1) r)) (rs, φ)
      = ((cD (φ * rs) r) • (prodCovector rs φ)).prod
        ((cN (φ / rs) r) • (wCovector rs φ)) := hu.fderiv
  rw [hfd]
  rw [injective_iff_map_eq_zero (((cD (φ * rs) r) • (prodCovector rs φ)).prod
        ((cN (φ / rs) r) • (wCovector rs φ)))]
  intro x hx
  obtain ⟨a, b⟩ := x
  have hprod0 : (((cD (φ * rs) r) • (prodCovector rs φ)).prod
        ((cN (φ / rs) r) • (wCovector rs φ))) (a, b) = 0 := hx
  have hw : ((cD (φ * rs) r) • (prodCovector rs φ)) (a, b) = 0
      ∧ ((cN (φ / rs) r) • (wCovector rs φ)) (a, b) = 0 := by
    simpa [ContinuousLinearMap.prod_apply] using hprod0
  have h10 : φ * a + rs * b = 0 := by
    have hq := hw.1
    simp only [smul_apply, prodCovector, smul_eq_mul] at hq
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (cD_ne_zero _ _ hr hpos)
    · exact h
  have h20 : -(φ / (rs * rs)) * a + rs⁻¹ * b = 0 := by
    have hq := hw.2
    simp only [smul_apply, wCovector, smul_eq_mul] at hq
    rcases mul_eq_zero.mp hq with h | h
    · exact absurd h (cN_ne_zero _ _ hr)
    · exact h
  have h20' : -(φ / (rs * rs) * a) + rs⁻¹ * b = 0 := by
    have hring : -(φ / (rs * rs)) * a = -(φ / (rs * rs) * a) := by ring
    rw [hring] at h20
    exact h20
  obtain ⟨ha, hb⟩ := kernels_apply rs φ hrs hφ a b h10 h20'
  exact Prod.ext ha hb
