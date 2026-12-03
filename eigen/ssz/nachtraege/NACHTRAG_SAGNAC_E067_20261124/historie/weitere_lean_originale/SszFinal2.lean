/-
  SSZ Milestone G REZERTIFIZIERUNG — Lean-Erweiterung (LinO §4, RB-LRS-004-Folge)
  Quelle: extensions/local_rule_selection_v1_20261108 (v2/v3-Operator, 08.11.2026)
  Ziele: (1) komplexer Coin: Normerhaltung für BELIEBIGE Zustände (star = Konjugation);
         (2) Gegenbeispiel: skalarer Zwei-Nachbarn-Operator mit u=a=1/√2 verdoppelt
             ‖·‖² für den konstanten Zustand (LinO-Rechnung, formal);
         (3) Existenz zweier zulässiger, verschiedener F-Kopplungen.
  Kein sorry, kein neues Axiom. (Mathlib-Stand: Complex als StarRing, conj ≡ star.)
-/

import Mathlib

namespace SszFinal2

open Complex Real

/- ========== THEOREM V1 (Schicht A): komplexer Coin — Normerhaltung.
   C(θ) = [[c, s], [s, c]] mit c = cos θ (real), s = −i·sin θ (rein imaginär).
   Voraussetzungen: h1: c·c̄ + s·s̄ = 1 (Unitaritätsnorm) und
   h2: c·s̄ + s·c̄ = 0 (Kreuzterm; bei unserer Konvention automatisch, da c real
   und s rein imaginär). Behauptung: für BELIEBIGES (p,q) gilt
   ‖(c p + s q, s p + c q)‖² = ‖(p,q)‖²  (star z = z̄). -/
theorem coin_norm_preserving (c s p q : ℂ)
    (h1 : c * star c + s * star s = 1)
    (h2 : c * star s + s * star c = 0) :
    (c * p + s * q) * (star c * star p + star s * star q)
      + (s * p + c * q) * (star s * star p + star c * star q)
      = p * star p + q * star q := by
  have expand :
      (c * p + s * q) * (star c * star p + star s * star q)
      + (s * p + c * q) * (star s * star p + star c * star q)
      = (c * star c + s * star s) * (p * star p)
      + (c * star c + s * star s) * (q * star q)
      + (c * star s + s * star c) * (p * star q + q * star p) := by
    ring
  rw [expand, h1, h2]
  ring

/- ========== THEOREM V2 (Schicht A): LinO-Gegenbeispiel formal.
   Skalare Zelle u = a = 1/√2 auf konstantem Zustand (1,1):
   Resultat (√2, √2) → ‖·‖² = 4 = 2·2 → Norm² verdoppelt (LinO: |U(0)|²=2cos²0=2). -/
theorem generic_norm_double (t : ℝ) (h2 : t * t = 2) (ht : t ≠ 0) :
    (1/t + 1/t) * (1/t + 1/t) = 2 := by
  have e : 1/t + 1/t = 2/t := by field_simp; norm_num
  rw [e]
  have s : (2/t) * (2/t) = 2 * 2 / (t * t) := by ring
  rw [s, h2]
  norm_num

theorem sqrt2_cell_doubles_normsq :
    (1/Real.sqrt 2 + 1/Real.sqrt 2) * (1/Real.sqrt 2 + 1/Real.sqrt 2) = 2 :=
  generic_norm_double (Real.sqrt 2)
    (by rw [← pow_two]; exact Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))
    (ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2)))

theorem scalar_two_neighbor_doubles_normsq (u a : ℝ) (hu : u = 1/Real.sqrt 2) (ha : a = 1/Real.sqrt 2) :
    (u + a) * (u + a) + (u + a) * (u + a) = 2 * ((1:ℝ) + 1) := by
  rw [hu, ha, sqrt2_cell_doubles_normsq]
  norm_num

/- ========== THEOREM V3 (Schicht E): zwei zulässige, VERSCHIEDENE F-Kopplungen.
   F₁(ζ) = 1 + ζ/10 und F₂(ζ) = 1/(1 + ζ/10): beide > 0 (ζ ≥ 0), beide F(0) = 1,
   F₁(1) ≠ F₂(1). Mit V1: beide erzeugen unitäre Coins (θ real) — die Kopplungs-
   Klasse ist mehr-gliedrig. (Vollständiger Identifizierbarkeits-Satz = PARTIAL.) -/
theorem F1_ne_F2_at_one : (1:ℝ) + 1/10 ≠ 1/(1 + 1/10) := by
  norm_num

theorem two_admissible_distinct_F :
    ∃ F₁ F₂ : ℝ → ℝ, (∀ ζ : ℝ, 0 ≤ ζ → F₁ ζ > 0 ∧ F₂ ζ > 0)
      ∧ F₁ 0 = 1 ∧ F₂ 0 = 1 ∧ F₁ 1 ≠ F₂ 1 := by
  refine ⟨fun ζ => 1 + ζ/10, fun ζ => 1/(1 + ζ/10), ?_, ?_, ?_, F1_ne_F2_at_one⟩
  · intro ζ hζ
    have hnn : ζ/10 ≥ 0 := div_nonneg hζ (by norm_num)
    constructor
    · linarith
    · have hden : (1:ℝ) + ζ/10 > 0 := by linarith
      exact div_pos one_pos hden
  · norm_num
  · norm_num

#print axioms coin_norm_preserving
#print axioms sqrt2_cell_doubles_normsq
#print axioms scalar_two_neighbor_doubles_normsq
#print axioms F1_ne_F2_at_one
#print axioms two_admissible_distinct_F

end SszFinal2
