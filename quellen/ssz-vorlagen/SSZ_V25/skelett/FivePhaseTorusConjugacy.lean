import GoldenPhaseCatMap
import RelativePhaseLattice

/-!
# Ganzzahlige Konjugation: zwei Arnold-Cat-Maps im Fünfphasenoperator (Teil 3)

`U` ist eine ganzzahlige Basiswechselmatrix mit `det U = −1` (also über `ℤ` invertierbar), und es gilt

* `U⁻¹ · B_H · U = Q ⊕ Q`,
* `U⁻¹ · B_H² · U = M ⊕ M`.

Das quadrierte goldene Operator auf dem relativen Phasentorus ist damit *exakt* (nicht nur über `ℝ`, sondern
über `ℤ`) konjugiert zu zwei entkoppelten Arnold-Cat-Maps. Die Identität wird auf den Torus
`ℝ⁴/ℤ⁴` und auf `H/L` übertragen (`relTorusMap`).
-/

open Matrix Real

namespace CarmenCore.V25

/-- Ganzzahlige Basiswechselmatrix. -/
def conjU : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, 1, 1; 0, 0, 1, 0; -1, 0, -1, 0]

/-- Die ganzzahlige Inverse von `U`. -/
def conjUinv : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, -1; 1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1]

/-- `Q ⊕ Q` in Koordinaten. -/
def fibQ4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 1; 0, 0, 1, 0]

/-- `M ⊕ M` in Koordinaten: zwei entkoppelte Arnold-Cat-Maps. -/
def catM4 : Matrix (Fin 4) (Fin 4) ℤ := !![2, 1, 0, 0; 1, 1, 0, 0; 0, 0, 2, 1; 0, 0, 1, 1]

/-- Reelle Fassung von `M ⊕ M`. -/
def catM4R : Matrix (Fin 4) (Fin 4) ℝ := catM4.map (algebraMap ℤ ℝ)

/-- Reelle Fassung von `U`. -/
def conjUR : Matrix (Fin 4) (Fin 4) ℝ := conjU.map (algebraMap ℤ ℝ)

/-- `det U = −1`: der Basiswechsel ist über den ganzen Zahlen invertierbar. -/
theorem conjU_det : conjU.det = -1 := by sorry

theorem conjU_mul_inv : conjU * conjUinv = 1 := by sorry

theorem conjUinv_mul : conjUinv * conjU = 1 := by sorry

theorem conjU_nonsing_inv : conjU⁻¹ = conjUinv := by sorry

/-- `U` ist bijektiv auf `ℤ⁴`, `ℚ⁴` und `ℝ⁴`. -/
theorem conjU_bijective_int : Function.Bijective (conjU.mulVec : (Fin 4 → ℤ) → Fin 4 → ℤ) := by sorry

theorem conjU_bijective_real : Function.Bijective (conjUR.mulVec : (Fin 4 → ℝ) → Fin 4 → ℝ) := by sorry

/-- `U⁻¹ · B_H · U = Q ⊕ Q`: der goldene Operator ist über `ℤ` konjugiert zu zwei Fibonacci-Operatoren. -/
theorem conjugation_fibQ : conjUinv * goldBH * conjU = fibQ4 := by sorry

/-- `U⁻¹ · B_H² · U = M ⊕ M`: der quadrierte goldene Operator ist zwei entkoppelten Cat-Maps konjugiert. -/
theorem conjugation_catM : conjUinv * (goldBH * goldBH) * conjU = catM4 := by sorry

/-- `B_H² = U · (M ⊕ M) · U⁻¹`. -/
theorem goldBH_sq_conjugated : goldBH * goldBH = conjU * catM4 * conjUinv := by sorry

/-- `B_Hⁿ` genügt derselben Fibonacci-Rekursion wie `Qⁿ ⊕ Qⁿ`: `B_Hⁿ = F_n B_H + F_{n−1} I` (`n ≥ 1`). -/
theorem goldBH_pow_fib (k : ℕ) (hk : 1 ≤ k) :
    goldBH ^ k = (Nat.fib k : ℤ) • goldBH + (Nat.fib (k - 1) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by sorry

/-- Auf dem Einheitstorus `ℝ⁴/ℤ⁴`: `U` trägt `B_H²` in `M ⊕ M` über. -/
theorem torus_conjugacy_catM (x : Fin 4 → UnitAddCircle) :
    intAction catM4 (intAction conjU x) = intAction conjU (intAction goldBH (intAction goldBH x)) := by sorry

/-- Auf dem Einheitstorus: `U` trägt `B_H` in `Q ⊕ Q` über. -/
theorem torus_conjugacy_fibQ (x : Fin 4 → UnitAddCircle) :
    intAction fibQ4 (intAction conjU x) = intAction conjU (intAction goldBH x) := by sorry

/-- `U` ist auf dem Torus bijektiv (mit Inversem `U⁻¹`). -/
theorem torus_U_bijection (x : Fin 4 → UnitAddCircle) :
    intAction conjU (intAction conjUinv x) = x ∧ intAction conjUinv (intAction conjU x) = x := by sorry

theorem torus_U_bijective : Function.Bijective (intAction conjU : UnitAddTorus (Fin 4) → UnitAddTorus (Fin 4)) := by
  sorry

/-- Verbindung zur Fünfphasen-Matrix: in der ganzzahligen Basis `(v_i · U)` von `H` ist `B²` die Matrix `M ⊕ M`. -/
theorem five_phase_sq_conjugate_real (y : Fin 4 → ℝ) :
    goldBR *ᵥ (goldBR *ᵥ (basisVR.mulVec (conjUR.mulVec y))) =
      basisVR.mulVec (conjUR.mulVec (catM4R *ᵥ y)) := by sorry

/-- Die Übertragung auf den relativen Phasentorus `H/L`:
`[y] ↦ [V·U·y]` ist wohldefiniert, injektiv, surjektiv und vermittelt zwischen `M ⊕ M` auf `ℝ⁴/ℤ⁴`
und `B²` auf `H/L`. -/
def relTorusMap (y : Fin 4 → ℝ) : Fin 5 → ℝ := basisVR.mulVec (conjUR.mulVec y)

/-- Einbettung des relativen Gitters `L ⊂ ℤ⁵` nach `ℝ⁵`. -/
def phaseLtoR : (Fin 5 → ℤ) →+ (Fin 5 → ℝ) where
  toFun z i := (z i : ℝ)
  map_add' z w := by funext i; simp
  map_zero' := by funext i; simp

/-- Bild von `L` in `ℝ⁵`. -/
def phaseLreal : AddSubgroup (Fin 5 → ℝ) := AddSubgroup.map phaseLtoR phaseL

theorem mem_phaseLreal (x : Fin 5 → ℝ) :
    x ∈ phaseLreal ↔ ∃ z : Fin 5 → ℤ, (∑ i, z i = 0) ∧ x = fun i => (z i : ℝ) := by
  sorry

/-- Wohldefiniertheit: unterscheiden sich `y₁, y₂` ganzzahlig, so unterscheiden sich ihre Bilder um ein Element von `L`. -/
theorem relTorus_welldefined (y₁ y₂ : Fin 4 → ℝ) (h : ∀ i, ∃ k : ℤ, y₁ i - y₂ i = (k : ℝ)) :
    relTorusMap y₁ - relTorusMap y₂ ∈ phaseLreal := by sorry

/-- Injektivität auf dem Quotienten. -/
theorem relTorus_injective (y₁ y₂ : Fin 4 → ℝ) (h : relTorusMap y₁ - relTorusMap y₂ ∈ phaseLreal) :
    ∀ i, ∃ k : ℤ, y₁ i - y₂ i = (k : ℝ) := by sorry

/-- Surjektivität auf `H`. -/
theorem relTorus_onto (x : Fin 5 → ℝ) (hx : ∑ i, x i = 0) :
    ∃ y : Fin 4 → ℝ, relTorusMap y - x ∈ phaseLreal := by sorry

/-- Konjugation: `B²` auf `H` entspricht unter der Abbildung dem Operator `M ⊕ M`. -/
theorem relTorus_conjugacy (y : Fin 4 → ℝ) :
    goldBR *ᵥ (goldBR *ᵥ relTorusMap y) = relTorusMap (catM4R *ᵥ y) := by sorry

end CarmenCore.V25
