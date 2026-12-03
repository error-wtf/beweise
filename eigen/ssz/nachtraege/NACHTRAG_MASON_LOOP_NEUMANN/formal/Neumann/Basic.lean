import Mathlib

/-!
# Konvergente nicht-nilpotente Neumann-Reihe in vollständigen reellen normierten Ringen

Wiederverwendbares Modul für die Neumann-Reihe `∑' n : ℕ, a ^ n` unter `‖a‖ < 1`.

## Inhalt (Checkliste Punkt 3)

1. **Generischer Kern** für einen beliebigen vollständigen normierten Ring
   (`[NormedRing R] [CompleteSpace R]`; Vollständigkeit liefert die
   mathlib-Instanz `HasSummableGeomSeries`):
   * explizites `HasSum (fun n => a ^ n) (Ring.inverse (1 - a))`,
   * beide Produkte `(1 - a) * ∑' a^n = 1` und `(∑' a^n) * (1 - a) = 1`
     (links- und rechtsseitige Inverse; im nichtkommutativen Fall wesentlich),
   * `IsUnit (1 - a)` und die gepackte Kombination `neumann_series`.
   Alle Kernaussagen sind dünne Wrapper um mathlib-Sätze
   (`hasSum_geom_series_inverse`, `mul_neg_geom_series`, `geom_series_mul_neg`,
   `geom_series_eq_inverse`, `isUnit_one_sub_of_norm_lt_one`) —
   keine eigenen Axiome, kein `sorry`.

2. **Skalares Referenzbeispiel** in `ℝ`: `a = 1/2` ist nicht-nilpotent
   (`(1/2)^n ≠ 0` für alle `n`), und `∑' (1/2)^n = 2`.

3. **Präzise anwendbare Matrixnorm**: die L2-Operatornorm von mathlib
   (gescopete Instanzen in `Matrix.Norms.L2Operator`; definiert als die durch
   `Matrix.toEuclideanCLM` aus der Operatornorm auf
   `EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n` zurückgezogene Norm,
   `Matrix.l2_opNorm_def` / `Matrix.cstar_norm_def`).
   Sie ist submultiplikativ — Teil der `NormedRing`-Struktur, hier explizit
   als `matrixNorm_submultiplicative` re-exportiert.
   Konkretes nicht-nilpotentes Beispiel: die Diagonalmatrix
   `neumannMatrix = diag(1/4, 1/4)` in `Matrix (Fin 2) (Fin 2) ℝ`;
   `‖neumannMatrix‖ = 1/4 < 1` (via `Matrix.l2_opNorm_diagonal`) und
   `neumannMatrix ^ n ≠ 0` für alle `n` (via `Matrix.diagonal_pow`).

## Geltungsbereich

Kein Fitting, keine Zirkularität: die Aussagen sind exakte Lean-4-Sätze
(Lean `v4.35.0-rc4`, mathlib rev `2da3ab0a20dc0c66f56a557e37df39f7d36cb953`);
eine kompilierte Aussage über idealisierte Eingaben zertifiziert keine
reale Produktionskette (RESEARCH_INTEGRITY §5.7).
-/

namespace Neumann

/-! ## Generischer Kern: vollständiger (reeller) normierter Ring -/

variable {R : Type*} [NormedRing R] [CompleteSpace R]

/-- Explizites `HasSum` der Neumann-Reihe: die Reihe `∑ a^n` hat den Wert
`Ring.inverse (1 - a)` (mathlib: `hasSum_geom_series_inverse`). -/
theorem hasSum_neumann {a : R} (h : ‖a‖ < 1) :
    HasSum (fun n : ℕ => a ^ n) (Ring.inverse (1 - a)) :=
  hasSum_geom_series_inverse a h

/-- Wert der Neumann-Reihe als `tsum`-Gleichung
(mathlib: `geom_series_eq_inverse`). -/
theorem tsum_neumann {a : R} (h : ‖a‖ < 1) :
    ∑' n : ℕ, a ^ n = Ring.inverse (1 - a) :=
  geom_series_eq_inverse a h

/-- Linkes Produkt: `(1 - a) * ∑' a^n = 1` (mathlib: `mul_neg_geom_series`). -/
theorem mul_one_sub_tsum_neumann {a : R} (h : ‖a‖ < 1) :
    (1 - a) * ∑' n : ℕ, a ^ n = 1 :=
  mul_neg_geom_series a h

/-- Rechtes Produkt: `(∑' a^n) * (1 - a) = 1` (mathlib: `geom_series_mul_neg`). -/
theorem tsum_neumann_mul_one_sub {a : R} (h : ‖a‖ < 1) :
    (∑' n : ℕ, a ^ n) * (1 - a) = 1 :=
  geom_series_mul_neg a h

/-- `1 - a` ist Einheit (mathlib: `isUnit_one_sub_of_norm_lt_one`). -/
theorem isUnit_one_sub_neumann {a : R} (h : ‖a‖ < 1) : IsUnit (1 - a) :=
  isUnit_one_sub_of_norm_lt_one h

/-- Gepackte Form: `HasSum` und beide Produkte in einem Satz. -/
theorem neumann_series {a : R} (h : ‖a‖ < 1) :
    HasSum (fun n : ℕ => a ^ n) (Ring.inverse (1 - a)) ∧
      (1 - a) * ∑' n : ℕ, a ^ n = 1 ∧
      (∑' n : ℕ, a ^ n) * (1 - a) = 1 :=
  ⟨hasSum_neumann h, mul_one_sub_tsum_neumann h, tsum_neumann_mul_one_sub h⟩

/-! ## Skalares Referenzbeispiel in ℝ (nicht-nilpotent: a = 1/2) -/

section ScalarReal

/-- `(1/2)^n ≠ 0` für alle `n`: die Reihe terminiert nie. -/
theorem real_half_pow_ne_zero (n : ℕ) : (1 / 2 : ℝ) ^ n ≠ 0 :=
  pow_ne_zero n (by norm_num)

/-- `∑' (1/2)^n = 2` (mathlib: `tsum_geometric_of_norm_lt_one`). -/
theorem real_half_tsum : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2 := by
  rw [tsum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)]
  norm_num

/-- Explizites `HasSum` für das skalare Beispiel. -/
theorem real_half_hasSum : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
  have h := hasSum_geometric_of_norm_lt_one (ξ := (1 / 2 : ℝ)) (by norm_num)
  rw [show ((1 : ℝ) - 1 / 2)⁻¹ = 2 from by norm_num] at h
  exact h

end ScalarReal

/-! ## Matrix-Fall: L2-Operatornorm als submultiplikative Matrixnorm

In dieser mathlib-Revision trägt der nackte Matrixraum `Matrix n n 𝕜` die
L2-Operatornorm als gescopete `NormedRing`-Struktur
(`open scoped Matrix.Norms.L2Operator`); Vollständigkeit folgt über
endliche Dimensionalität (`FiniteDimensional.complete`). -/

section MatrixExample

open scoped Matrix.Norms.L2Operator

/-- Vollständigkeit von `Matrix (Fin 2) (Fin 2) ℝ` unter der L2-Operatornorm:
endlich-dimensional über dem vollständigen Körper ℝ (`FiniteDimensional.complete`).
Gescopete lokale Instanz nur für diesen Abschnitt. -/
scoped instance matrixCompleteSpaceFin2 :
    CompleteSpace (Matrix (Fin 2) (Fin 2) ℝ) :=
  FiniteDimensional.complete (𝕜 := ℝ) (E := Matrix (Fin 2) (Fin 2) ℝ)

/-- Konkretes nicht-nilpotentes Beispiel: `diag(1/4, 1/4)`. -/
noncomputable def neumannMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal fun _ => (1 / 4 : ℝ)

/-- Die gewählte Matrixnorm ist submultiplikativ
(expliziter Re-Export der `NormedRing`-Bedingung). -/
theorem matrixNorm_submultiplicative (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  norm_mul_le A B

/-- Charakterisierung der Norm als Operatornorm des zugeordneten
stetigen Endomorphismus von `EuclideanSpace ℝ (Fin 2)`
(mathlib: `Matrix.cstar_norm_def`). -/
theorem neumannMatrix_norm_eq_opNorm :
    ‖neumannMatrix‖ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) neumannMatrix‖ :=
  Matrix.cstar_norm_def neumannMatrix

theorem norm_neumannMatrix_lt_one : ‖neumannMatrix‖ < 1 := by
  show ‖(Matrix.diagonal fun _ => (1 / 4 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ)‖ < 1
  rw [Matrix.l2_opNorm_diagonal]
  simp
  norm_num

/-- Nicht-Nilpotenz: `neumannMatrix ^ n ≠ 0` für alle `n`
(mathlib: `Matrix.diagonal_pow`, Bewertung des Diagonaleintrags). -/
theorem neumannMatrix_pow_ne_zero (n : ℕ) : neumannMatrix ^ n ≠ 0 := by
  show (Matrix.diagonal fun _ => (1 / 4 : ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ^ n ≠ 0
  intro hz
  rw [Matrix.diagonal_pow] at hz
  have h00 : (1 / 4 : ℝ) ^ n = 0 := by
    simpa [Matrix.diagonal_apply, Matrix.zero_apply] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) hz
  exact pow_ne_zero n (by norm_num : (1 / 4 : ℝ) ≠ 0) h00

/-- Anwendung des generischen Kerns auf die konkrete Matrix:
explizites `HasSum`. -/
theorem neumannMatrix_hasSum :
    HasSum (fun n : ℕ => neumannMatrix ^ n)
      (Ring.inverse (1 - neumannMatrix)) :=
  hasSum_neumann norm_neumannMatrix_lt_one

/-- Linkes Produkt für die konkrete Matrix. -/
theorem neumannMatrix_left :
    (1 - neumannMatrix) * ∑' n : ℕ, neumannMatrix ^ n = 1 :=
  mul_one_sub_tsum_neumann norm_neumannMatrix_lt_one

/-- Rechtes Produkt für die konkrete Matrix. -/
theorem neumannMatrix_right :
    (∑' n : ℕ, neumannMatrix ^ n) * (1 - neumannMatrix) = 1 :=
  tsum_neumann_mul_one_sub norm_neumannMatrix_lt_one

end MatrixExample

end Neumann
