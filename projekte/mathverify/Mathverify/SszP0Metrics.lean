import Mathlib

/- SSZ FINAL CLOSURE, Zyklus 7: Lean-Fixierung der in Zyklus 2 unabhaengig
nachgerechneten Kern-Aussagen (Klasse A bzw. PROVEN unter expliziten Annahmen).
Bezugsdokument: SSZ_Vollstaendiger_Zwischenbericht_2026-11-22 (Z.126-130, Z.171-176,
Z.324-337). Unabhaengige Vorpruefung: 19_LOGS/independent_recomputation_cycle2.json.
HINWEIS: In Kommentaren steht nie die Sequenz Bindestrich-Slash. -/

section P0PPN

/-- P0-Koeffizient a2: 1 - 2u + 3u^2 ist die korrekte 2. Ordnungs-Traunktion der
reziproken P0-Zeitfunktion (1+u)^(-2): Multiplikation laesst Rest erst ab u^3 stehen.
Das ZERTIFIZIERT a2 = 3 als Traunkationskoeffizient (Ringidentitaet, exakt). -/
theorem p0_a2_truncation (u : ℝ) :
    (1 + u)^2 * (1 - 2*u + 3*u^2) = 1 + 4*u^3 + 3*u^4 := by ring

/-- P0-Koeffizient b1: B-Faktor (1+u)^2 hat exakt linearkoeffizient 2. -/
theorem p0_b1_expansion (u : ℝ) : (1 + u)^2 = 1 + 2*u + u^2 := by ring

/-- PPN-Instantiierung: aus a2 = 3 und b1 = 2 folgt beta = (a2+b1)/2 = 5/2 und
gamma = b1/2 = 1. DIE PPN-FORMELN SELBST (gamma = b1/2, beta = (a2+b1)/2 in arealen
Koordinaten zu dieser Ordnung, ZB Z.126-130) sind hier NICHT formalisiert - sie gehen
als externe Annahme ein und muessen in einem eigenen Formalisierungsschritt
(isotrope Transformation) nachgezogen werden. -/
theorem p0_gamma_beta_instantiation :
    ((3:ℝ) + 2) / 2 = 5/2 ∧ ((2:ℝ) / 2) = 1 := by norm_num

/-- Merkur-Perihel-Verhaeltnis des P0-Zweigs relativ zu GR:
(2 + 2*gamma - beta)/3 mit gamma=1, beta=5/2 ergibt 1/2 (ZB Z.152). -/
theorem p0_perihelion_ratio_half :
    ((2:ℝ) + 2*1 - 5/2) / 3 = 1/2 := by norm_num

end P0PPN

section P0Geometry

/-- Misner-Sharp-Masse des P0-Zweigs: m/M = r*(2r+l)/(2*(r+l)^2), hergeleitet aus
1 - f mit f = (1+l/r)^(-2) (ZB Z.171). Reine algebraische Identitaet. -/
theorem p0_misner_sharp (r l : ℝ) (hr : r ≠ 0) (hl : l ≠ 0) (hrl : r + l ≠ 0) :
    r * (1 - 1/(1 + l/r)^2) / (2*l) = r * (2*r + l) / (2*(r + l)^2) := by
  have e : (1:ℝ) + l/r = (r + l)/r := by field_simp
  rw [e]
  field_simp
  ring

/-- Folgerung: Im Vakuum-Referenzfall (Schwarzschild, m_MS = M) ist P0 damit NICHT
koordinatenequivalent: die Massenprofile unterscheiden sich fuer l ≠ 0 strukturell.
Als explizites Gegenbeispiel bei r = 2l: m_MS/M = 5/9 statt 1. -/
theorem p0_ms_at_two_l (l : ℝ) (hl : l ≠ 0) :
    (2*l) * (2*(2*l) + l) / (2*((2*l) + l)^2) = 5/9 := by
  field_simp
  ring

end P0Geometry

section TwoField

/-- Zweifeld-Existenztest (ZB Z.324-331): T = [[1,0.2],[0.2,1]],
S = [[0.7,0.1],[0.1,0.7]]; det(w^2 T - k^2 S) faktorisiert exakt zu
0.96*(w^2 - 2/3 k^2)*(w^2 - 3/4 k^2). Reine Ringidentitaet. -/
theorem twofold_det_factorization (w k : ℝ) :
    ((w^2 - 7/10*k^2)^2 - (1/5*w^2 - 1/10*k^2)^2)
      = 24/25 * (w^2 - 2/3*k^2) * (w^2 - 3/4*k^2) := by ring

/-- T^(-1) S hat Eintraege [[17/24, -1/24], [-1/24, 17/24]] (komponentenweise
nachgerechnet; T^(-1) = (1/0.96)[[1,-0.2],[-0.2,1]]). -/
theorem tinv_s_components :
    (((68:ℝ)/100) / (24/25) = 17/24)
    ∧ (((-1:ℝ)/25 * 25/24) = -1/24)
    ∧ (((68:ℝ)/100) / (24/25) = 17/24)
    ∧ (((-1:ℝ)/25 * 25/24) = -1/24) := by
  constructor <;> norm_num

/-- Charakteristisches Polynom von T^(-1) S: lam^2 - (17/12) lam + 1/2
(tr = 34/24 = 17/12, det = (17^2-1^2)/24^2 = 1/2). Die beiden Eigenwerte 2/3
und 3/4 erfuellen es exakt. -/
theorem twofold_eigen_two_thirds :
    ((2:ℝ)/3)^2 - (17/12)*(2/3) + 1/2 = 0 := by norm_num

theorem twofold_eigen_three_quarters :
    ((3:ℝ)/4)^2 - (17/12)*(3/4) + 1/2 = 0 := by norm_num

/-- Split-Diagnostik S = 1/290 (ZB Z.335-337) bei lambda = 2/3, 3/4. -/
theorem split_diagnostic_one_over_290 :
    (1:ℝ) - ((2/3 + 3/4)^2) / (2 * ((2/3)^2 + (3/4)^2)) = 1/290 := by norm_num

/-- Alternative Diagnostik R = 1/289 (ZB Z.337) bei denselben Eigenwerten;
die fruehere Gleichsetzung beider Diagnostiken ist korrigiert (1/290 ≠ 1/289). -/
theorem split_diagnostic_one_over_289 :
    (1:ℝ) - 4*((2:ℝ)/3 * 3/4) / (2/3 + 3/4)^2 = 1/289 := by norm_num

theorem split_diagnostics_distinct : (1:ℝ)/290 ≠ 1/289 := by norm_num

end TwoField

/- Axiom-Check aller Haupttheoreme (Pflicht laut Verifikations-Checkliste). -/
#print axioms p0_a2_truncation
#print axioms p0_b1_expansion
#print axioms p0_gamma_beta_instantiation
#print axioms p0_perihelion_ratio_half
#print axioms p0_misner_sharp
#print axioms p0_ms_at_two_l
#print axioms twofold_det_factorization
#print axioms twofold_eigen_two_thirds
#print axioms twofold_eigen_three_quarters
#print axioms split_diagnostic_one_over_290
#print axioms split_diagnostic_one_over_289
#print axioms split_diagnostics_distinct
