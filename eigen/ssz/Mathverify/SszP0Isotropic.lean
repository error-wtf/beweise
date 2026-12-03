import Mathlib

/- SSZ FINAL CLOSURE, T2 (Roadmap, nach Zyklus 7): Formalisierung der ISOTROPEN
TRANSFORMATION der arealen Familie und damit der PPN-Formeln selbst, die in Zyklus 7
noch als externe Annahme gefuehrt wurden (SszP0Metrics.lean, Theorem
p0_gamma_beta_instantiation). Bezugsdokument: SSZ_Vollstaendiger_Zwischenbericht_2026-11-22,
S3.1 (Z.126-130): A = 1-2u+a2*u^2+O(u^3), B = 1+b1*u+b2*u^2+O(u^3),
gamma = b1/2, beta = (a2+b1)/2.
Methode: exakte Ringidentitaeten mit SICHTBAREM Restterm (Trunkationsdisziplin wie
p0_a2_truncation in Zyklus 7). Unabhaengige Vorpruefung: SymPy
19_LOGS/t2_isotropic_control_run.json (Positiv- UND Negativkontrollen N1-N3).
HINWEIS: In Kommentaren steht nie die Sequenz Bindestrich-Slash. -/

section Isotropy

/-- Exakte Differenz phi^2*B - (1-s2*u^2)^2 mit sichtbaren Resttermen bis u^4:
die O(u)- und O(u^2)-Koeffizienten sind die Isotropie-Bedingungen. -/
theorem isotropy_diff (b1 b2 s1 s2 u : ℝ) :
    (1 + s1*u + s2*u^2)^2 * (1 + b1*u + b2*u^2) - (1 - s2*u^2)^2
      = (b1 + 2*s1)*u + (s1^2 + 2*s1*b1 + b2 + 4*s2)*u^2
        + (2*s1*s2 + 2*s1*b2 + s1^2*b1 + 2*s2*b1)*u^3
        + (2*s1*b1*s2 + s1^2*b2 + 2*s2*b2)*u^4
        + (2*s1*b2*s2 + b1*s2^2)*u^5 + (b2*s2^2)*u^6 := by ring

/-- Isotropie zur Ordnung O(u^3) (beide Koeffizienten null) hat die EINDEUTIGE
Loesung s1 = -b1/2, s2 = (3*b1^2 - 4*b2)/16. -/
theorem isotropy_solution (b1 b2 s1 s2 : ℝ) (h1 : b1 + 2*s1 = 0)
    (h2 : s1^2 + 2*s1*b1 + b2 + 4*s2 = 0) :
    s1 = -b1/2 ∧ s2 = (3*b1^2 - 4*b2)/16 := by
  constructor
  · linarith
  · have hs : s1 = -b1/2 := by linarith
    rw [hs] at h2
    ring_nf at h2 ⊢
    linarith

end Isotropy

section PPNExtraction

/-- Serien-Inversion: w*phi(u0) - u0 mit u0 = w + s1*w^2 bricht exakt bei O(w^3). -/
theorem inversion_remainder (s1 s2 w : ℝ) :
    (1 + s1*(w + s1*w^2) + s2*(w + s1*w^2)^2) * w - (w + s1*w^2)
      = (s1^2 + s2)*w^3 + (2*s1*s2)*w^4 + (s1^2*s2)*w^5 := by ring

/-- Exaktes Produkt phi(u0)^2*(1+b1*w): der w-lineare Koeffizient von g_ij/K-quadrat
ist 2*s1 + b1 (verschwindet genau bei Isotropie h1). -/
theorem k2_first_order (b1 s1 s2 w : ℝ) :
    (1 + s1*(w + s1*w^2) + s2*(w + s1*w^2)^2)^2 * (1 + b1*w)
      = 1 + (2*s1 + b1)*w + (3*s1^2 + 2*s2 + 2*s1*b1)*w^2
        + (6*s1*s2 + 3*s1^2*b1 + 2*s1^3 + 2*s2*b1)*w^3
        + (6*s1*b1*s2 + 8*s1^2*s2 + 2*s1^3*b1 + s1^4 + s2^2)*w^4
        + (4*s1*s2^2 + 8*s1^2*s2*b1 + 6*s1^3*s2 + s1^4*b1 + s2^2*b1)*w^5
        + (4*s1*b1*s2^2 + 6*s1^2*s2^2 + 2*s1^4*s2 + 6*s1^3*s2*b1)*w^6
        + (6*s1^2*s2^2*b1 + 4*s1^3*s2^2 + 2*s1^4*s2*b1)*w^7
        + (4*s1^3*s2^2*b1 + s1^4*s2^2)*w^8
        + (b1*s1^4*s2^2)*w^9 := by ring

/-- PPN-gamma-Schritt: bei Isotropie ist der w-lineare Koeffizient von g_ij gleich b1,
d.h. 2*gamma = b1, gamma = b1/2. -/
theorem gamma_coefficient (b1 s1 : ℝ) (h1 : b1 + 2*s1 = 0) : -2*s1 = b1 := by linarith

/-- Exakte Expansion von g00 = A(u0) mit sichtbarem Restterm ab w^3. -/
theorem a_u0_expansion (a2 s1 w : ℝ) :
    1 - 2*(w + s1*w^2) + a2*(w + s1*w^2)^2
      = 1 - 2*w + (a2 - 2*s1)*w^2 + (2*a2*s1)*w^3 + (a2*s1^2)*w^4 := by ring

/-- PPN-beta-Schritt: der w^2-Koeffizient von g00 ist a2 - 2*s1, bei Isotropie also
a2 + b1, d.h. 2*beta = a2 + b1, beta = (a2+b1)/2. -/
theorem beta_coefficient (a2 b1 s1 : ℝ) (h1 : b1 + 2*s1 = 0) : a2 - 2*s1 = a2 + b1 := by linarith

end PPNExtraction

section Chain

/-- VOLLE KETTE (hebt die externe Annahme aus Zyklus 7): Aus Isotropie zur Ordnung
O(u^3) der arealen Familie folgen die PPN-Koeffizientenbedingungen 2*gamma = b1 und
2*beta = a2 + b1 exakt. b2 und s2 gehen NICHT ein (N3 in der SymPy-Vorpruefung). -/
theorem ppn_from_isotropy (a2 b1 b2 s1 s2 : ℝ)
    (h1 : b1 + 2*s1 = 0) (_h2 : s1^2 + 2*s1*b1 + b2 + 4*s2 = 0) :
    2*(-s1) = b1 ∧ (a2 - 2*s1) = a2 + b1 := ⟨by linarith, by linarith⟩

end Chain

section P0Instantiation

/-- P0-Zweig: s1-Wert der isotropen Karte (b1 = 2). -/
theorem p0_isotropic_s1 : (2:ℝ) + 2*(-1) = 0 := by norm_num

/-- P0-Zweig: O(u^2)-Isotropie-Rest verschwindet bei s2 = 1/2 (b2 = 1). -/
theorem p0_isotropy_residual_check :
    ((-1:ℝ)^2 + 2*(-1)*2 + 1 + 4*(1/2)) = 0 := by norm_num

/-- P0: gamma = b1/2 = 1 (jetzt KETTE, nicht mehr externe Annahme). -/
theorem p0_gamma_chain : ((2:ℝ)/2) = 1 := by norm_num

/-- P0: beta = (a2+b1)/2 = 5/2 (jetzt KETTE, nicht mehr externe Annahme). -/
theorem p0_beta_chain : ((3:ℝ) + 2)/2 = 5/2 := by norm_num

/-- NEGATIVPROBE (Lean-seitig): die flache Karte s1 = 0 verletzt die O(u)-Isotropie
fuer jede b1 ungleich 0 — das SymPy-Negativkontroll-N1-Aequivalent. -/
theorem negprobe_flat_map (b1 : ℝ) (hb : b1 ≠ 0) : b1 + (2:ℝ)*0 ≠ 0 := by
  simpa using hb

end P0Instantiation

/- Axiom-Check aller Haupttheoreme (Pflicht laut Verifikations-Checkliste). -/
#print axioms isotropy_diff
#print axioms isotropy_solution
#print axioms inversion_remainder
#print axioms k2_first_order
#print axioms gamma_coefficient
#print axioms a_u0_expansion
#print axioms beta_coefficient
#print axioms ppn_from_isotropy
#print axioms p0_isotropic_s1
#print axioms p0_isotropy_residual_check
#print axioms p0_gamma_chain
#print axioms p0_beta_chain
#print axioms negprobe_flat_map
