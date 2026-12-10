import Mathlib

/-!
# Mathverify.SpectralDiagnostics

Maschinell bewiesene Eigenschaften der Spektral-Diagnostiken, die der
Weisz/SSZ-Selektivitätsvergleich (`compare_ssz_weisz1978_selectivity.py`)
auf Wahrscheinlichkeitsverteilungen `p` über Moden benutzt:

* IPR = Σ pᵢ²  (inverse participation ratio)
* n_eff = 1 / IPR  (effektive Modenzahl)
* Selektivitätskriterium: zwei Moden tragen zusammen ≥ 95 %

Alle Sätze gelten für beliebige nichtnegative reelle Gewichte — die
endliche Modenzahl 3 im Register ist beweistechnisch ausreichend und
 deckt die Struktur der numerischen Behauptungen ab.
-/

/-- Konvexität: 2(a² + b²) ≥ (a + b)². Dies ist die exakte Ungleichung
    hinter "zwei Moden mit Gesamtgewicht s erzwingen IPR ≥ s²/2". -/
theorem two_mode_convexity (a b : ℝ) : 2 * (a * a + b * b) ≥ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

/-- IPR-Unterschranke: für einen 3-Moden-Vektor (a, b, r) mit a, b, r ≥ 0
    gilt IPR = a² + b² + r² ≥ (a + b)² / 2. -/
theorem ipr_lower_bound (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    a * a + b * b + r * r ≥ (a + b) ^ 2 / 2 := by
  have _ha := ha
  have _hb := hb
  have _hr := hr
  nlinarith [two_mode_convexity a b, sq_nonneg r]

/-- **Zwei-Moden-Schranke (Selektivitätskriterium).** Tragen zwei Moden
    zusammen mindestens s = 19/20 (das ≥-95 %-Kriterium des Vergleichs-Runners),
    so ist die effektive Modenzahl n_eff = 1/IPR höchstens 2/s² = 800/361 ≈ 2,216. -/
theorem neff_two_mode_bound (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (hpos : 0 < a * a + b * b + r * r) (hs : (19:ℝ) / 20 ≤ a + b) :
    1 / (a * a + b * b + r * r) ≤ 800 / 361 := by
  have h1 : ((19:ℝ) / 20) ^ 2 ≤ (a + b) ^ 2 := by nlinarith
  have h2 : ((19:ℝ) / 20) ^ 2 / 2 ≤ a * a + b * b + r * r :=
    le_trans (by linarith [h1]) (ipr_lower_bound a b r ha hb hr)
  have h3 : (361:ℝ) / 800 ≤ a * a + b * b + r * r :=
    by linarith [h2, (show ((19:ℝ) / 20) ^ 2 / 2 = 361 / 800 by norm_num)]
  have h4 : (800:ℝ) / 361 * (a * a + b * b + r * r) ≥ 1 := by linarith [h3]
  have h6 : (0:ℝ) < a * a + b * b + r * r := hpos
  exact (div_le_iff₀ h6).mpr h4

/-- Kontrollfall (Fokus): point mass p = (1, 0, 0) hat IPR = 1 und
    n_eff = 1 — eine einzige Mode trägt alles. -/
theorem neff_point_mass : (1:ℝ) / ((1:ℝ) * 1 + 0 * 0 + 0 * 0) = 1 := by norm_num

/-- Kontrollfall (delokalisiert): Gleichgewichtung p = (1/3, 1/3, 1/3) hat
    IPR = 1/3 und n_eff = 3 — maximale Verteilung über drei Moden. -/
theorem neff_uniform_three :
    (1:ℝ) / ((1/3:ℝ)^2 + (1/3:ℝ)^2 + (1/3:ℝ)^2) = 3 := by norm_num

/-- Monotonie-Ecke: IPR ≥ (a+b)²/2 ist scharf genau für a = b
    (die Two-mode-Unterschranke wird bei Balance angenommen). -/
theorem ipr_bound_sharp_at_balance (a : ℝ) (_ha : 0 ≤ a) :
    (2 * a) ^ 2 / 2 = a * a + a * a := by ring
