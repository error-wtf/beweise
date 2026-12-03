import rank2_main
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SSZ D,N-Verkettung V1 (Stufe 1)

Formale Jacobi-Determinante der zusammengesetzten Modellabbildung
  (r_s, phi) ↦ (D(r), N(r))  mit  D(r) = 1/(2 - e^(-u/r)),  N(r) = 1 - e^(-w r),
  u = phi*r_s,  w = phi/r_s  (auf dem eingefrorenen rank2_main V1 aufbauend).

Kernableitungen (Carmen, 13.10.):
  dD/du = -e^(-u/r) / (r (2 - e^(-u/r))^2)
  dN/dw = r e^(-w r)

Hypothese 0 < u/r: physikalisch u = phi*r_s > 0 (positive Parameter) und
r > 0; sie stellt sicher, dass 2 - e^(-u/r) nie verschwindet
(e^(-u/r) < 1 < 2). Der Sattelpunkt e^(-u/r) = 2 (u/r = -ln 2) liegt
ausserhalb des physikalischen Bereichs.
-/

noncomputable def bigD (u r : ℝ) : ℝ := (2 - Real.exp (-u / r))⁻¹

noncomputable def bigN (w r : ℝ) : ℝ := 1 - Real.exp (-w * r)

/-- **D-Kanal:** d/du [1/(2 - e^(-u/r))] = -e^(-u/r) / (r (2 - e^(-u/r))^2),
    gültig für u/r > 0 (physikalischer Bereich). -/
theorem bigD_deriv_u (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) :
    HasDerivAt (fun t => bigD t r)
      (-Real.exp (-u / r) / (r * (2 - Real.exp (-u / r)) ^ 2)) u := by
  -- innere Funktion g(u) = -u/r, g' = -1/r
  have h : HasDerivAt (fun t => -t / r) (-1 / r) u :=
    (hasDerivAt_id u).neg.div_const r
  -- exp-Kette: d/du e^(-u/r) = e^(-u/r) * (-1/r)
  have hex : HasDerivAt (fun t => Real.exp (-t / r))
      (Real.exp (-u / r) * (-1 / r)) u := HasDerivAt.exp h
  -- 2 - e^(-u/r)
  have h2 : HasDerivAt (fun t => 2 - Real.exp (-t / r))
      (0 - Real.exp (-u / r) * (-1 / r)) u := (hasDerivAt_const u 2).sub hex
  -- Nichtverschwinden: e^(-u/r) < 1 < 2, also 2 - e^(-u/r) > 0
  have hneg : -u / r < 0 := by
    have : -u / r = -(u / r) := by ring
    rw [this]
    linarith
  have hlt : Real.exp (-u / r) < Real.exp 0 := Real.exp_lt_exp.mpr hneg
  have hlt1 : Real.exp (-u / r) < 2 := by
    have : Real.exp 0 = 1 := by simp
    rw [this] at hlt
    linarith
  have hne : (fun t => 2 - Real.exp (-t / r)) u ≠ 0 := by
    exact sub_ne_zero.mpr (ne_of_gt hlt1)
  -- Kehrwert-Kette
  have hinv : HasDerivAt (fun t => bigD t r)
      (-(0 - Real.exp (-u / r) * (-1 / r)) / (2 - Real.exp (-u / r)) ^ 2) u :=
    h2.inv hne
  -- Normalisierung auf Zielform
  have hnorm : -(0 - Real.exp (-u / r) * (-1 / r)) / (2 - Real.exp (-u / r)) ^ 2
      = -Real.exp (-u / r) / (r * (2 - Real.exp (-u / r)) ^ 2) := by
    field_simp
    ring
  exact hinv.congr_deriv hnorm

/-- **N-Kanal:** d/dw [1 - e^(-w r)] = r e^(-w r). -/
theorem bigN_deriv_w (w r : ℝ) :
    HasDerivAt (fun t => bigN t r) (r * Real.exp (-w * r)) w := by
  -- innere Funktion g(w) = -w*r, g' = -r
  have hw : HasDerivAt (fun t => -t * r) (-1 * r) w :=
    (hasDerivAt_id w).neg.mul_const r
  have hexp : HasDerivAt (fun t => Real.exp (-t * r))
      (Real.exp (-w * r) * (-1 * r)) w := HasDerivAt.exp hw
  have hfin : HasDerivAt (fun t => 1 - Real.exp (-t * r))
      (0 - Real.exp (-w * r) * (-1 * r)) w := (hasDerivAt_const w 1).sub hexp
  have hnorm : 0 - Real.exp (-w * r) * (-1 * r) = r * Real.exp (-w * r) := by ring
  exact hfin.congr_deriv hnorm
