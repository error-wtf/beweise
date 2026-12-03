/-
  SSZ ITEM 9 — Lean-Formalisierung (Lauf 78, 2026-11-22)

  Formalisiert aus der Abschlusskette (nachweisbar gegen:
  17_FINAL_REPORTS/SSZ_ITEM6_V8_ENTSCHEIDUNG.md  [Lauf 75, sympy]
  17_FINAL_REPORTS/SSZ_ITEM7_METRIKFRAGE_ENTSCHEIDUNG.md [Lauf 76]):

  (1) V8-Entkopplung:  A²(x) = exp(b·x²)  hat  A²'(0) = 0
      — die lineare Materie-Kopplung verschwindet ⇒ γ = β = 1 ist
        by-construction (nicht eine Vorhersage).
  (2) Gegenbeispiel:  Ã²(x) = 1 + 2a·x  hat  Ã²'(0) = 2a ≠ 0 für a ≠ 0
      — die lineare Kopplungsdass-Klasse (DEF-N) würde γ ≠ 1 geben.
  (3) β-Familie (statischer Sektor):  β(p) = 5/2 − p/2
      mit den bewiesenen Endpunkten  β(0) = 5/2  und  β(3) = 1
      — dieselbe algebraische Basis, zwei verschiedene PPN-Endpunkte
        (Unterbestimmtheits-Baustein, Item 7).

  Axiome: nur die Mathlib-Standarddrei (propext, Classical.choice, Quot.sound).
  Kein `sorry`.
-/
import Mathlib

namespace SszItem9

/- (1) V8-Entkopplung: die quadratische Kopplung A² = exp(b·x²) ist bei x = 0
      flach (Ableitung 0) — die lineare Skalar-Materie-Quelle verschwindet. -/
theorem deriv_A2_quadratic_at_zero (b : ℝ) :
    deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0 := by
  have hf : HasDerivAt (fun x => b * x ^ 2) (b * (2 * 0 ^ 1)) 0 :=
    (hasDerivAt_pow 2 0).const_mul b
  norm_num at hf
  have h := hf.exp
  simpa using h.deriv

/- Korollar-Form: die Tangentialsteigung der Kopplungsfunktion bei 0 ist 0. -/
theorem decoupling_slope (b : ℝ) :
    deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0 := deriv_A2_quadratic_at_zero b

/- (2) Gegenbeispiel: lineare Kopplung Ã² = 1 + 2a·x hat Steigung 2a ≠ 0 (a≠0).
      Diese Klasse ENTKOPPELT nicht; ihr 1PN-Sektor weicht von GR ab
      (γ_DEF(a) = (1−a²)/(1+a²) ≠ 1 für a ≠ 0 — algebraisch gesondert dokumentiert). -/
theorem deriv_linear_coupling_at_zero (a : ℝ) :
    deriv (fun x => 1 + 2 * a * x) 0 = 2 * a := by
  simp

theorem counterexample_nonzero (a : ℝ) (ha : a ≠ 0) :
    deriv (fun x => 1 + 2 * a * x) 0 ≠ 0 := by
  simp [deriv_linear_coupling_at_zero, ha]

/- (3) β-Familie des statischen Gradientenpostulats
      dΞ/dr = −(M/r²)(1+Ξ)^p  ⇒  β = 5/2 − p/2   (PROBLEM B, 5/5 Gates).
      Hier: die reine Koeffizientenrelation und ihre zwei bewiesenen Endpunkte. -/
noncomputable def betaOf (p : ℝ) : ℝ := 5 / 2 - p / 2

theorem beta_p0_eq_5_half : betaOf 0 = 5 / 2 := by norm_num [betaOf]

theorem beta_p3_eq_1 : betaOf 3 = 1 := by norm_num [betaOf]

/- Die zwei Endpunkte sind VERSCHIEDEN — dieselbe Basis, verschiedene PPN: -/
theorem endpoints_differ : betaOf 0 ≠ betaOf 3 := by
  rw [beta_p0_eq_5_half, beta_p3_eq_1]
  norm_num

/- Endmarkierung: mit den obigen Theoremen ist der unbestreitbare Kern
   (Entkopplung-by-construction + Gegenbeispiel-Klasse + β-Familie mit zwei
   verschiedenen Endpunkten) maschinengeprüft.  Kein `sorry` im File. -/

end SszItem9

#print axioms SszItem9.deriv_A2_quadratic_at_zero
#print axioms SszItem9.counterexample_nonzero
#print axioms SszItem9.endpoints_differ
