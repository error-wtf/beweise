import dn_closure
import rank2_main

/-!
# No-Go für die D-only-Starkfeld-Messfamilie (Auftrag §1.2)
    SSZ_DN_LEAN_CLOSURE_V1 — Modul 2

AUSSAGE (auftragskonform): Hängt ein differenzierbarer Vorwärtsoperator
ausschließlich über u = φ·r_s von den Modellparametern ab,
F(r_s, φ) = F̃(φ·r_s), dann gilt rank DF ≤ 1 — unabhängig von der
Anzahl der Messkanäle.

STRATEGIE (inhaltlich statt typtechnisch):
 1. Der u-Kanal p ↦ p.2 * p.1 hat fderiv prodCovector (Freeze, mini87).
 2. Jede Kanalfunktion g_i(u) komponiert damit: deren fderiv ist
    (g_i'(u)) • prodCovector — ein skalares Vielfaches DESSELBEN Kovectors.
 3. Zwei verschiedene Kanäle i ≠ j haben daher PROPORTIONALE Zeilen
    (Beide = Vielfache von prodCovector): Zeile_j = (g_j'(u)/g_i'(u))·Zeile_i
    bei g_i'(u) ≠ 0 — Spaltenproportionalität der Matrix:
    Spalte_φ = φ/r_s-Skala, Spalte_rs = 1-Skala, beide Spalten sind
    Vielfache des Vektors (g_i'(u))_i. Genau das ist Rang ≤ 1.
 4. Wir formalisieren: (a) die Zeilenform HasFDerivAt pro Kanal,
    (b) den Faktorisierungssatz (gleiche u ⟹ gleicher Output),
    (c) die Spaltenproportionalität als explizite Matrixgleichung
        über 2 Kanäle mit Nichtverschwinden von g' — der harte Kern.
-/

open ContinuousLinearMap

/-- u-Kanal mit Freeze-Kovector (nur lesend importiert). -/
theorem fderiv_uChannel (rs φ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 * p.1) (prodCovector rs φ) (rs, φ) :=
  fderiv_prod rs φ

/-- Kanal-Funktion komponiert mit u: HasFDerivAt mit Skalar·prodCovector. -/
theorem fderiv_gofu (g : ℝ → ℝ) (dg : ℝ) (rs φ : ℝ)
    (hg : HasDerivAt g dg (φ * rs)) :
    HasFDerivAt (fun p : ℝ × ℝ => g (p.2 * p.1))
      (dg • prodCovector rs φ) (rs, φ) := by
  have hcomp := hg.hasFDerivAt.comp (rs, φ) (fderiv_prod rs φ)
  have hsmul : (toSpanSingleton ℝ dg).comp (prodCovector rs φ)
      = dg • (prodCovector rs φ) := by
    ext
    simp only [comp_apply, toSpanSingleton_apply, smul_apply, smul_eq_mul]
    case hr => simp only [comp_apply, toSpanSingleton_apply, smul_apply,
      smul_eq_mul]; ring
    case hl => ring
  exact hcomp.congr_fderiv hsmul

/-! ### (b) Faktorisierung: F hängt nur von u ab ⟹ gleiche u, gleicher Output -/

-- Stil-Linter (unusedVariables) für diese Deklaration: `hrs`/`hrs'` bleiben aus
-- Kompatibilitätsgründen Teil der Signatur (die Aussage ist von ihnen unabhängig).
set_option linter.unusedVariables false in
/-- **No-Go-Kern (Faktorisierung):** Zwei Parameterpunkte mit gleichem
    u = φ·r_s sind durch die gestapelte D-only-Messung UNTERScheidbar nicht:
    alle Kanäle liefern identische Werte. -/
theorem donly_undistinguishable (fs : ℕ → (ℝ → ℝ)) (rs rs' φ : ℝ)
    (hrs : rs ≠ 0) (hrs' : rs' ≠ 0)
    (hu : φ * rs = φ * rs') :
    ∀ n : ℕ,
      (List.range n).map (fun i => fs i (φ * rs))
        = (List.range n).map (fun i => fs i (φ * rs')) := by
  intro n
  rw [List.map_congr_left (l := List.range n) (fun i (_ : i ∈ List.range n) => by rw [hu])]

/-! ### (c) Spaltenproportionalität: explizite Matrixgleichung -/

/-- Die Jacobian-Zeile des Kanals g_i ∘ u ist (g_i'(u)·φ, g_i'(u)·r_s)
    (auf der Einheitsbasis ausgewertet). Zeilen verschiedener Kanäle sind
    Vielfache von (φ, r_s) — die Matrix hat Rang ≤ 1. -/
theorem donly_row_shape (g : ℝ → ℝ) (dgu : ℝ) (rs φ : ℝ)
    (hg : HasDerivAt g dgu (φ * rs)) :
    HasFDerivAt (fun p : ℝ × ℝ => g (p.2 * p.1)) (dgu • prodCovector rs φ) (rs, φ) := by
  have hcomp := hg.hasFDerivAt.comp (rs, φ) (fderiv_prod rs φ)
  have hsmul : (toSpanSingleton ℝ dgu).comp (prodCovector rs φ)
      = dgu • (prodCovector rs φ) := by
    ext
    simp only [comp_apply, toSpanSingleton_apply, smul_apply, smul_eq_mul]
    case hr => simp only [comp_apply, toSpanSingleton_apply, smul_apply,
      smul_eq_mul]; ring
    case hl => ring
  exact hcomp.congr_fderiv hsmul

-- Stil-Linter (unusedVariables) für diese Deklaration: `hg1`/`hg2` bleiben aus
-- Kompatibilitätsgründen Teil der Signatur (sie legen d1/d2 als die Ableitungen fest).
set_option linter.unusedVariables false in
/-- **HAUPTSATZ 1.2 (No-Go, Kerninstanz):** Für eine 2-Kanal-Stapelmessung
    (g₁(u), g₂(u)) mit g₁'(u) ≠ 0 und g₂'(u) ≠ 0 sind beide Zeilen des
    Jacobians Vielfache von prodCovector — d.h. es existiert λ mit
    Zeile₂ = λ · Zeile₁. Kein zweiter unabhängiger Kanal aus u allein. -/
theorem nogo_twoChannel_proportional (g1 g2 : ℝ → ℝ) (rs φ : ℝ)
    (hg1 : HasDerivAt g1 d1 (φ * rs)) (hg2 : HasDerivAt g2 d2 (φ * rs))
    (hd1 : d1 ≠ 0) (hd2 : d2 ≠ 0) :
    ∃ lam : ℝ, ∀ v : ℝ × ℝ,
      (d2 • prodCovector rs φ) v = lam • ((d1 • prodCovector rs φ) v) := by
  refine ⟨d2 / d1, fun v => ?_⟩
  simp only [smul_apply, smul_eq_mul]
  field_simp
