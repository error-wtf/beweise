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

KORREKTUR vom 18.12.2026 (AENDERUNGEN #14): Die Torus-Konjugationen `torus_conjugacy_catM` und
`torus_conjugacy_fibQ` standen im Skelett in vertauschter Kompositionsrichtung und sind in dieser Form falsch
(Widerlegung: `FivePhaseTorusConjugacyErratum`). Hier stehen die korrekten Gleichungen
`B_H² (U x) = U ((M ⊕ M) x)` und `B_H (U x) = U ((Q ⊕ Q) x)`; alle übrigen 18 Aussagen sind unverändert.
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
theorem conjU_det : conjU.det = -1 := by
  decide

theorem conjU_mul_inv : conjU * conjUinv = 1 := by
  decide

theorem conjUinv_mul : conjUinv * conjU = 1 := by
  decide

theorem conjU_nonsing_inv : conjU⁻¹ = conjUinv := by
  exact inv_eq_right_inv conjU_mul_inv

/-- Hilfssatz: MulVec-Komposition mit `U · U⁻¹ = I` bzw. `U⁻¹ · U = I` über `ℤ`. -/
private theorem conjU_mulVec_inv (y : Fin 4 → ℤ) : conjU.mulVec (conjUinv.mulVec y) = y := by
  rw [mulVec_mulVec, conjU_mul_inv, one_mulVec]

private theorem conjUinv_mulVec_conjU (y : Fin 4 → ℤ) : conjUinv.mulVec (conjU.mulVec y) = y := by
  rw [mulVec_mulVec, conjUinv_mul, one_mulVec]

/-- `U` ist bijektiv auf `ℤ⁴`, `ℚ⁴` und `ℝ⁴`. -/
theorem conjU_bijective_int : Function.Bijective (conjU.mulVec : (Fin 4 → ℤ) → Fin 4 → ℤ) := by
  constructor
  · intro x₁ x₂ h
    have h2 := congrArg conjUinv.mulVec h
    rw [conjUinv_mulVec_conjU, conjUinv_mulVec_conjU] at h2
    exact h2
  · intro y
    exact ⟨conjUinv.mulVec y, conjU_mulVec_inv y⟩

/-- Reelle Fassung von `U⁻¹` (privat; für die Bijektivität über `ℝ` und die reellen
Konjugationshilfssätze). -/
private def conjUinvR : Matrix (Fin 4) (Fin 4) ℝ := conjUinv.map (algebraMap ℤ ℝ)

private lemma mapMatR (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (RingHom.mapMatrix (algebraMap ℤ ℝ)) A = A.map (algebraMap ℤ ℝ) :=
  RingHom.mapMatrix_apply _ A

private theorem conjUR_mul_invR : conjUR * conjUinvR = 1 := by
  simp only [conjUR, conjUinvR, ← mapMatR]
  rw [← map_mul, conjU_mul_inv, map_one]

private theorem conjUinvR_mul_conjUR : conjUinvR * conjUR = 1 := by
  simp only [conjUR, conjUinvR, ← mapMatR]
  rw [← map_mul, conjUinv_mul, map_one]

private theorem conjUR_mulVec_invR (y : Fin 4 → ℝ) : conjUR.mulVec (conjUinvR.mulVec y) = y := by
  rw [mulVec_mulVec, conjUR_mul_invR, one_mulVec]

private theorem conjUinvR_mulVec_conjUR (y : Fin 4 → ℝ) : conjUinvR.mulVec (conjUR.mulVec y) = y := by
  rw [mulVec_mulVec, conjUinvR_mul_conjUR, one_mulVec]

theorem conjU_bijective_real : Function.Bijective (conjUR.mulVec : (Fin 4 → ℝ) → Fin 4 → ℝ) := by
  constructor
  · intro x₁ x₂ h
    have h2 := congrArg conjUinvR.mulVec h
    rw [conjUinvR_mulVec_conjUR, conjUinvR_mulVec_conjUR] at h2
    exact h2
  · intro y
    exact ⟨conjUinvR.mulVec y, conjUR_mulVec_invR y⟩

/-- `U⁻¹ · B_H · U = Q ⊕ Q`: der goldene Operator ist über `ℤ` konjugiert zu zwei Fibonacci-Operatoren. -/
theorem conjugation_fibQ : conjUinv * goldBH * conjU = fibQ4 := by
  decide

/-- `U⁻¹ · B_H² · U = M ⊕ M`: der quadrierte goldene Operator ist zwei entkoppelten Cat-Maps konjugiert. -/
theorem conjugation_catM : conjUinv * (goldBH * goldBH) * conjU = catM4 := by
  decide

/-- `B_H² = U · (M ⊕ M) · U⁻¹`. -/
theorem goldBH_sq_conjugated : goldBH * goldBH = conjU * catM4 * conjUinv := by
  decide

/-- Hilfssatz: Fibonacci-Rekursion für Potenzen von `B_H` (Induktion über `n` unter
Verwendung von `B_H² = B_H + 1` aus `RelativePhaseLattice`). -/
private theorem goldBH_pow_fib_aux (n : ℕ) :
    goldBH ^ (n + 1) = (Nat.fib (n + 1) : ℤ) • goldBH +
      (Nat.fib n : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  induction n with
  | zero => simp [Nat.fib_one, Nat.fib_zero, pow_one, one_smul, zero_smul]
  | succ n ih =>
    have hfib : (Nat.fib (n + 1) : ℤ) + (Nat.fib n : ℤ) = (Nat.fib (n + 2) : ℤ) := by
      rw [Nat.fib_add_two, Nat.cast_add, add_comm]
    rw [pow_succ, ih, add_mul, smul_mul_assoc, smul_mul_assoc, one_mul, goldBH_sq,
      smul_add, add_right_comm, ← add_smul, hfib]

/-- `B_Hⁿ` genügt derselben Fibonacci-Rekursion wie `Qⁿ ⊕ Qⁿ`: `B_Hⁿ = F_n B_H + F_{n−1} I` (`n ≥ 1`). -/
theorem goldBH_pow_fib (k : ℕ) (hk : 1 ≤ k) :
    goldBH ^ k = (Nat.fib k : ℤ) • goldBH + (Nat.fib (k - 1) : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨n, rfl⟩
  rw [Nat.add_sub_cancel_left, Nat.add_comm 1 n]
  exact goldBH_pow_fib_aux n

/-- `U · (M ⊕ M) = B_H² · U`: Folgerung aus `conjugation_catM` durch Linksmultiplikation mit `U`. -/
private theorem conjU_catM : conjU * catM4 = goldBH * goldBH * conjU := by
  conv_lhs => rw [← conjugation_catM]
  rw [← mul_assoc conjU (conjUinv * (goldBH * goldBH)) conjU,
    ← mul_assoc conjU conjUinv (goldBH * goldBH), conjU_mul_inv, one_mul]

/-- `U · (Q ⊕ Q) = B_H · U`: Folgerung aus `conjugation_fibQ` durch Linksmultiplikation mit `U`. -/
private theorem conjU_fibQ : conjU * fibQ4 = goldBH * conjU := by
  conv_lhs => rw [← conjugation_fibQ]
  rw [← mul_assoc conjU (conjUinv * goldBH) conjU, ← mul_assoc conjU conjUinv goldBH,
    conjU_mul_inv, one_mul]

/-- Auf dem Einheitstorus `ℝ⁴/ℤ⁴`: `B_H² (U x) = U ((M ⊕ M) x)`, d. h. `U` vermittelt zwischen der
Wirkung von `B_H²` und der von `M ⊕ M` (Kompositionsrichtung wie in `conjugation_catM`).

KORREKTUR (AENDERUNGEN #14): Die gesperrte Fassung behauptete `catM4 (U x) = U (B_H² x)`;
sie ist falsch (Widerlegung: `FivePhaseTorusConjugacyErratum.torus_conjugacy_catM_original_false`).
Auch die Umkehrung `U (B_H² x) = (M ⊕ M) (U x)` ist falsch; `U` und `M ⊕ M` vertauschen nicht. -/
theorem torus_conjugacy_catM (x : Fin 4 → UnitAddCircle) :
    intAction goldBH (intAction goldBH (intAction conjU x)) = intAction conjU (intAction catM4 x) := by
  conv_lhs => rw [← intAction_mul, ← intAction_mul]
  conv_rhs => rw [← intAction_mul, conjU_catM]

/-- Auf dem Einheitstorus `ℝ⁴/ℤ⁴`: `B_H (U x) = U ((Q ⊕ Q) x)`, d. h. `U` vermittelt zwischen der
Wirkung von `B_H` und der von `Q ⊕ Q` (Kompositionsrichtung wie in `conjugation_fibQ`).

KORREKTUR (AENDERUNGEN #14): Die gesperrte Fassung behauptete `fibQ4 (U x) = U (B_H x)`;
sie ist falsch (Widerlegung: `FivePhaseTorusConjugacyErratum.torus_conjugacy_fibQ_original_false`). -/
theorem torus_conjugacy_fibQ (x : Fin 4 → UnitAddCircle) :
    intAction goldBH (intAction conjU x) = intAction conjU (intAction fibQ4 x) := by
  conv_lhs => rw [← intAction_mul]
  conv_rhs => rw [← intAction_mul, conjU_fibQ]

/-- `U` ist auf dem Torus bijektiv (mit Inversem `U⁻¹`). -/
theorem torus_U_bijection (x : Fin 4 → UnitAddCircle) :
    intAction conjU (intAction conjUinv x) = x ∧ intAction conjUinv (intAction conjU x) = x := by
  constructor
  · rw [← intAction_mul, conjU_mul_inv, intAction_one]
  · rw [← intAction_mul, conjUinv_mul, intAction_one]

theorem torus_U_bijective : Function.Bijective (intAction conjU : UnitAddTorus (Fin 4) → UnitAddTorus (Fin 4)) := by
  constructor
  · intro x₁ x₂ h
    have h2 := congrArg (intAction conjUinv) h
    rw [(torus_U_bijection x₁).2, (torus_U_bijection x₂).2] at h2
    exact h2
  · intro y
    exact ⟨intAction conjUinv y, (torus_U_bijection y).1⟩

/-- Reelle Fassung von `B_H` (privat). -/
private def goldBHR : Matrix (Fin 4) (Fin 4) ℝ := goldBH.map (algebraMap ℤ ℝ)

private theorem goldBHR_sq_eq : goldBHR * goldBHR = conjUR * catM4R * conjUinvR := by
  simp only [goldBHR, conjUR, catM4R, conjUinvR, ← mapMatR]
  rw [← map_mul, ← map_mul, ← map_mul, goldBH_sq_conjugated]

private theorem goldBHR_sq_mul_conjUR : goldBHR * goldBHR * conjUR = conjUR * catM4R := by
  rw [goldBHR_sq_eq, mul_assoc, conjUinvR_mul_conjUR, mul_one]

private theorem goldBR_basisVR : goldBR * basisVR = basisVR * goldBHR := by
  simp only [goldBR, basisVR, goldBHR]
  rw [← Matrix.map_mul, goldB_intertwine, Matrix.map_mul]

private theorem intertwineR (y : Fin 4 → ℝ) :
    goldBR *ᵥ (basisVR.mulVec y) = basisVR.mulVec (goldBHR *ᵥ y) := by
  rw [mulVec_mulVec, goldBR_basisVR, ← mulVec_mulVec]

private theorem goldBHR_sq_conjU (y : Fin 4 → ℝ) :
    goldBHR *ᵥ (goldBHR *ᵥ (conjUR *ᵥ y)) = conjUR *ᵥ (catM4R *ᵥ y) := by
  rw [mulVec_mulVec, mulVec_mulVec y (goldBHR * goldBHR) conjUR, goldBHR_sq_mul_conjUR,
    ← mulVec_mulVec]

/-- Verbindung zur Fünfphasen-Matrix: in der ganzzahligen Basis `(v_i · U)` von `H` ist `B²` die Matrix `M ⊕ M`. -/
theorem five_phase_sq_conjugate_real (y : Fin 4 → ℝ) :
    goldBR *ᵥ (goldBR *ᵥ (basisVR.mulVec (conjUR.mulVec y))) =
      basisVR.mulVec (conjUR.mulVec (catM4R *ᵥ y)) := by
  rw [intertwineR, intertwineR, goldBHR_sq_conjU]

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
  rw [phaseLreal, AddSubgroup.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, (mem_phaseL z).mp hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, (mem_phaseL z).mpr hz, rfl⟩

/-- Hilfssätze: eintragweise Koerzizion der reellen Matrizen (alle `rfl`). -/
private lemma conjUR_entry (i j : Fin 4) : conjUR i j = ((conjU i j : ℤ) : ℝ) := by
  unfold conjUR
  exact Matrix.map_apply (M := conjU) (f := (algebraMap ℤ ℝ)) (i := i) (j := j)

private lemma conjUinvR_entry (i j : Fin 4) : conjUinvR i j = ((conjUinv i j : ℤ) : ℝ) := by
  unfold conjUinvR
  exact Matrix.map_apply (M := conjUinv) (f := (algebraMap ℤ ℝ)) (i := i) (j := j)

private lemma basisVR_entry (i : Fin 5) (j : Fin 4) : basisVR i j = ((basisV i j : ℤ) : ℝ) := by
  unfold basisVR
  exact Matrix.map_apply (M := basisV) (f := (algebraMap ℤ ℝ)) (i := i) (j := j)

/-- MulVec mit reellifizierter ganzzahliger Matrix = Cast des ganzzahligen MulVec. -/
private lemma conjUR_mulVec_coe (k : Fin 4 → ℤ) :
    conjUR.mulVec (fun j => ((k j : ℤ) : ℝ)) = fun i => ((conjU.mulVec k) i : ℝ) := by
  funext i
  simp [Matrix.mulVec, dotProduct, conjUR_entry, Int.cast_sum, Int.cast_mul]

private lemma conjUinvR_mulVec_coe (k : Fin 4 → ℤ) :
    conjUinvR.mulVec (fun j => ((k j : ℤ) : ℝ)) = fun i => ((conjUinv.mulVec k) i : ℝ) := by
  funext i
  simp [Matrix.mulVec, dotProduct, conjUinvR_entry, Int.cast_sum, Int.cast_mul]

private lemma basisVR_mulVec_coe (k : Fin 4 → ℤ) :
    basisVR.mulVec (fun j => ((k j : ℤ) : ℝ)) = fun i => ((basisV.mulVec k) i : ℝ) := by
  funext i
  simp [Matrix.mulVec, dotProduct, basisVR_entry, Int.cast_sum, Int.cast_mul]

/-- Wohldefiniertheit: unterscheiden sich `y₁, y₂` ganzzahlig, so unterscheiden sich ihre Bilder um ein Element von `L`. -/
theorem relTorus_welldefined (y₁ y₂ : Fin 4 → ℝ) (h : ∀ i, ∃ k : ℤ, y₁ i - y₂ i = (k : ℝ)) :
    relTorusMap y₁ - relTorusMap y₂ ∈ phaseLreal := by
  choose k hk using h
  have hvec : (y₁ - y₂) = (fun i => ((k i : ℤ) : ℝ)) := by
    funext i
    simp only [Pi.sub_apply]
    exact hk i
  refine AddSubgroup.mem_map.mpr ⟨basisV.mulVec (conjU.mulVec k), basisV_mem_L _, ?_⟩
  simp only [relTorusMap, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub, hvec,
    conjUR_mulVec_coe, basisVR_mulVec_coe]
  rfl

/-- Injektivität auf dem Quotienten. -/
theorem relTorus_injective (y₁ y₂ : Fin 4 → ℝ) (h : relTorusMap y₁ - relTorusMap y₂ ∈ phaseLreal) :
    ∀ i, ∃ k : ℤ, y₁ i - y₂ i = (k : ℝ) := by
  obtain ⟨z, hz, heq⟩ := AddSubgroup.mem_map.mp h
  obtain ⟨m, rfl⟩ := (phaseL_eq_range z).mp hz
  -- Kerngleichung: `V·U·(y₁ − y₂) = cast(V·m)` (mit `z = V·m` aus `phaseL_eq_range`).
  have hTd : basisVR.mulVec (conjUR.mulVec (y₁ - y₂)) =
      (fun i => ((basisV.mulVec m i : ℤ) : ℝ)) := by
    rw [show ((fun i => ((basisV.mulVec m i : ℤ) : ℝ)) : Fin 5 → ℝ) =
        phaseLtoR (basisV.mulVec m) from rfl, heq]
    simp only [relTorusMap, ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
  have hU : conjUR.mulVec (y₁ - y₂) = (fun i => ((m i : ℤ) : ℝ)) := by
    apply basisV_injective_real
    rw [basisVR_mulVec_coe m]
    exact hTd
  -- `U⁻¹` anwenden: `y₁ − y₂` ist der Cast des ganzen Zahlenvektors `conjUinv·m`.
  have hd1 : (y₁ - y₂) = conjUinvR.mulVec (conjUR.mulVec (y₁ - y₂)) :=
    (conjUinvR_mulVec_conjUR (y₁ - y₂)).symm
  have hd : (y₁ - y₂) = (fun i => ((conjUinv.mulVec m i : ℤ) : ℝ)) := by
    rw [hd1, hU, conjUinvR_mulVec_coe]
  intro i
  exact ⟨conjUinv.mulVec m i, congrFun hd i⟩

/-- Surjektivität auf `H`. -/
theorem relTorus_onto (x : Fin 5 → ℝ) (hx : ∑ i, x i = 0) :
    ∃ y : Fin 4 → ℝ, relTorusMap y - x ∈ phaseLreal := by
  obtain ⟨y, hy⟩ := (H_eq_range x).mp hx
  refine ⟨conjUinvR.mulVec y, ?_⟩
  simp only [relTorusMap, conjUR_mulVec_invR]
  rw [hy, sub_self]
  exact AddSubgroup.zero_mem _

/-- Konjugation: `B²` auf `H` entspricht unter der Abbildung dem Operator `M ⊕ M`. -/
theorem relTorus_conjugacy (y : Fin 4 → ℝ) :
    goldBR *ᵥ (goldBR *ᵥ relTorusMap y) = relTorusMap (catM4R *ᵥ y) := by
  simp only [relTorusMap]
  rw [intertwineR, intertwineR, goldBHR_sq_conjU]

end CarmenCore.V25
