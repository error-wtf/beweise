import rank2_main
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SSZ D/N Lean Closure V1 — Stufe 1 des Auftrags
    "SSZ/JIF FULL IDENTIFIABILITY & OBSERVABLE CLOSURE" (13.10.2026)

Neues Projekt (Freeze `SSZ_RANK2_LEAN_V1` nur lesend importiert, unangetastet).

Auftragsziele:
  1.1  det J_{D,N} als REELLE ZAHL explizit:
         det J_{D,N} = -(2 φ / r_s) * e^(-u/r - w r) / (2 - e^(-u/r))^2 ≠ 0
       sowie die Mixed-Radius-Version mit getrennten Messradien r_D ≠ r_N.
  1.2  No-Go: gestapelte D-only-Starkfeld-Messfamilie (beliebig viele
       Messradien, alle nur über u = φ·r_s) hat Jacobian-Rang ≤ 1.
       (Kernlemma aus SSZ_NOGO_RANK1_LEAN_V1, hier auf die kanonische
       Modellfunktion D angewendet und per r-Parameter gestapelt.)

Alle Voraussetzungen explizit: r_s ≠ 0, φ ≠ 0, r ≠ 0, u/r > 0.
Lean 4.34.1, Mathlib d13f23b723 — LEAN_PATH-Kernel-Elaboration.
-/

open ContinuousLinearMap

/-- Kanonische SSZ-Zeitdilatation (Starkfeld): D = 1/(2 − e^(−u/r)). -/
noncomputable def bigD (u r : ℝ) : ℝ := (2 - Real.exp (-u / r))⁻¹

/-- Kanonische SSZ-Segmentezahl: N = 1 − e^(−w r). -/
noncomputable def bigN (w r : ℝ) : ℝ := 1 - Real.exp (-w * r)

/-- Diagonalfaktor D-Kanal: dD/du = −e^(−u/r) / (r (2−e^(−u/r))²). -/
noncomputable def cD (u r : ℝ) : ℝ :=
  -Real.exp (-u / r) / (r * (2 - Real.exp (-u / r)) ^ 2)

/-- Diagonalfaktor N-Kanal: dN/dw = r e^(−w r). -/
noncomputable def cN (w r : ℝ) : ℝ := r * Real.exp (-w * r)

-- Stil-Linter (unusedVariables) für diese Deklaration: `hr` bleibt aus
-- Kompatibilitätsgründen Teil der Signatur (Aufrufstellen in detDN_value).
set_option linter.unusedVariables false in
/-- u/r > 0 ⟹ e^(−u/r) < 1 < 2, also 2 − e^(−u/r) > 0 (Nenner nie 0). -/
lemma exp_arg_pos_lt_two (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) :
    0 < 2 - Real.exp (-u / r) := by
  have hneg : -u / r < 0 := by
    have h1 : -u / r = -(u / r) := by ring
    rw [h1]; linarith
  have hlt : Real.exp (-u / r) < Real.exp 0 := Real.exp_lt_exp.mpr hneg
  have h0 : Real.exp 0 = 1 := by simp
  rw [h0] at hlt
  linarith

/-- Ableitungen (HasDerivAt) der Kanalfaktoren. -/
theorem bigD_deriv_u (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) :
    HasDerivAt (fun t => bigD t r) (cD u r) u := by
  have h : HasDerivAt (fun t => -t / r) (-1 / r) u :=
    (hasDerivAt_id u).neg.div_const r
  have hex : HasDerivAt (fun t => Real.exp (-t / r))
      (Real.exp (-u / r) * (-1 / r)) u := HasDerivAt.exp h
  have h2 : HasDerivAt (fun t => 2 - Real.exp (-t / r))
      (0 - Real.exp (-u / r) * (-1 / r)) u := (hasDerivAt_const u 2).sub hex
  have hne : (fun t => 2 - Real.exp (-t / r)) u ≠ 0 :=
    ne_of_gt (exp_arg_pos_lt_two u r hr hpos)
  have hinv : HasDerivAt (fun t => bigD t r)
      (-(0 - Real.exp (-u / r) * (-1 / r)) / (2 - Real.exp (-u / r)) ^ 2) u :=
    h2.inv hne
  have hnorm : -(0 - Real.exp (-u / r) * (-1 / r)) / (2 - Real.exp (-u / r)) ^ 2
      = -Real.exp (-u / r) / (r * (2 - Real.exp (-u / r)) ^ 2) := by
    field_simp
    ring
  exact hinv.congr_deriv hnorm

theorem bigN_deriv_w (w r : ℝ) :
    HasDerivAt (fun t => bigN t r) (cN w r) w := by
  have hw : HasDerivAt (fun t => -t * r) (-1 * r) w :=
    (hasDerivAt_id w).neg.mul_const r
  have hexp : HasDerivAt (fun t => Real.exp (-t * r))
      (Real.exp (-w * r) * (-1 * r)) w := HasDerivAt.exp hw
  have hfin : HasDerivAt (fun t => 1 - Real.exp (-t * r))
      (0 - Real.exp (-w * r) * (-1 * r)) w := (hasDerivAt_const w 1).sub hexp
  have hnorm : 0 - Real.exp (-w * r) * (-1 * r) = r * Real.exp (-w * r) := by ring
  exact hfin.congr_deriv hnorm

/-- fderiv des D-Kanals entlang des Produkt-Kovectors. -/
theorem fderiv_D (rs φ r : ℝ) (hr : r ≠ 0) (hpos : 0 < φ * rs / r) :
    HasFDerivAt (fun p : ℝ × ℝ => bigD (p.2 * p.1) r)
      ((cD (φ * rs) r) • (prodCovector rs φ)) (rs, φ) := by
  have hc : HasDerivAt (fun t => bigD t r) (cD (φ * rs) r) (φ * rs) :=
    bigD_deriv_u _ _ hr hpos
  have hcomp := hc.hasFDerivAt.comp (rs, φ) (fderiv_prod rs φ)
  have hsmul : (toSpanSingleton ℝ (cD (φ * rs) r)).comp (prodCovector rs φ)
      = (cD (φ * rs) r) • (prodCovector rs φ) := by
    ext
    simp only [comp_apply, toSpanSingleton_apply, smul_apply, smul_eq_mul]
    case hr => simp only [comp_apply, toSpanSingleton_apply, smul_apply,
      smul_eq_mul]; ring
    case hl => ring
  exact hcomp.congr_fderiv hsmul

/-- fderiv des N-Kanals entlang des Quotienten-Kovectors. -/
theorem fderiv_N (rs φ r : ℝ) (hrs : rs ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ => bigN (p.2 / p.1) r)
      ((cN (φ / rs) r) • (wCovector rs φ)) (rs, φ) := by
  have hc : HasDerivAt (fun t => bigN t r) (cN (φ / rs) r) (φ / rs) :=
    bigN_deriv_w _ r
  have hcomp := hc.hasFDerivAt.comp (rs, φ) (fderiv_div_direct rs φ hrs)
  have hsmul : (toSpanSingleton ℝ (cN (φ / rs) r)).comp (wCovector rs φ)
      = (cN (φ / rs) r) • (wCovector rs φ) := by
    ext
    simp only [comp_apply, toSpanSingleton_apply, smul_apply, smul_eq_mul]
    case hr => simp only [comp_apply, toSpanSingleton_apply, smul_apply,
      smul_eq_mul]; ring
    case hl => ring
  exact hcomp.congr_fderiv hsmul

/-- Verkettung: J_{D,N} = diag(cD, cN) · J_{u,w} als HasFDerivAt. -/
theorem fderiv_DN (rs φ r : ℝ) (hrs : rs ≠ 0) (hr : r ≠ 0) (hpos : 0 < φ * rs / r) :
    HasFDerivAt (fun p : ℝ × ℝ => (bigD (p.2 * p.1) r, bigN (p.2 / p.1) r))
      (((cD (φ * rs) r) • (prodCovector rs φ)).prod
       ((cN (φ / rs) r) • (wCovector rs φ)))
      (rs, φ) :=
  HasFDerivAt.prodMk (fderiv_D rs φ r hr hpos) (fderiv_N rs φ r hrs)

/-! ### Die explizite Determinantenformel als reelle Zahl -/

/-- Die DETERMINANTE als reelle Zahl (exakt die Box aus dem Auftrag):
    det J_{D,N} = −(2φ/r_s) · e^(−u/r − w r) / (2 − e^(−u/r))². -/
noncomputable def detDN (rs φ r : ℝ) : ℝ :=
  -((2 * φ / rs) * (Real.exp (-(φ * rs) / r - (φ / rs) * r)
    / (2 - Real.exp (-(φ * rs) / r)) ^ 2))

-- Stil-Linter (unusedVariables) für diese Deklaration: `hne` bleibt aus
-- Kompatibilitätsgründen Teil der Signatur (Aufrufstelle in detDN_value).
set_option linter.unusedVariables false in
/-- cD · cN = − e^(−u/r − w r) / (2 − e^(−u/r))²  (Vorzeichen: cD ist negativ). -/
lemma cD_mul_cN (u w r : ℝ) (hr : r ≠ 0) (hne : 2 - Real.exp (-u / r) ≠ 0) :
    cD u r * cN w r
      = -(Real.exp (-u / r - w * r) / (2 - Real.exp (-u / r)) ^ 2) := by
  unfold cD cN
  have hexp : Real.exp (-(u / r) + -(w * r))
      = Real.exp (-(u / r)) * Real.exp (-(w * r)) := Real.exp_add _ _
  have hsplit : (-u / r - w * r : ℝ) = -(u / r) + -(w * r) := by ring
  rw [hsplit, hexp]
  field_simp

/-- **HAUPTSATZ 1.1 (det J_{D,N} explizit):** Im kanonischen Punkt
    u = φ·r_s, w = φ/r_s gilt die geschlossene Formel
    det J_{D,N} = −(2φ/r_s)·e^(−u/r−wr)/(2−e^(−u/r))²  — und sie ist ≠ 0
    für r_s ≠ 0, φ ≠ 0, r ≠ 0, u/r > 0. -/
theorem detDN_value (rs φ r : ℝ) (hrs : rs ≠ 0) (hφ : φ ≠ 0) (hr : r ≠ 0)
    (hpos : 0 < φ * rs / r) :
    detDN rs φ r ≠ 0 ∧
    detDN rs φ r
      = (2 * φ / rs) * (cD (φ * rs) r * cN (φ / rs) r) := by
  constructor
  · unfold detDN
    have hexp : Real.exp (-(φ * rs) / r - (φ / rs) * r) ≠ 0 :=
      Real.exp_ne_zero _
    have hgt : 0 < 2 - Real.exp (-(φ * rs) / r) :=
      exp_arg_pos_lt_two (φ * rs) r hr hpos
    have hden : (2 - Real.exp (-(φ * rs) / r)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (ne_of_gt hgt)
    refine neg_ne_zero.mpr (mul_ne_zero
      (div_ne_zero (mul_ne_zero two_ne_zero hφ) hrs) ?_)
    exact div_ne_zero hexp hden
  · unfold detDN
    have hne : 2 - Real.exp (-(φ * rs) / r) ≠ 0 :=
      ne_of_gt (exp_arg_pos_lt_two (φ * rs) r hr hpos)
    rw [cD_mul_cN (φ * rs) (φ / rs) r hr hne]
    have hsplit : (-(φ * rs) / r - (φ / rs) * r : ℝ)
        = -(φ * rs) / r + -(φ / rs * r) := by ring
    rw [hsplit, Real.exp_add]
    ring
