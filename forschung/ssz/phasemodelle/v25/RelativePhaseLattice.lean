import Mathlib

/-!
# Relatives Phasengitter und goldener Fünfphasenoperator (Teil 3 des Auftrags
# GOLDEN PHASE DYNAMICS & ARNOLD CAT MAP CLOSURE)

Fünf Phasen; `C` ist die zyklische Vorwärtsverschiebung (`C e_j = e_{j+1 mod 5}`), `B = I + C + C⁻¹` der goldene
Operator. Auf dem relativen Raum `H = {x ∈ ℝ⁵ : Σ x_j = 0}` und dem relativen Gitter
`L = {x ∈ ℤ⁵ : Σ x_j = 0}` gilt:

* `B² = B + I` und `B⁻¹ = B − I` (Matrix-Identität `B² − B − I = 11ᵀ`: die Abweichung ist genau die gemeinsame Mode),
* `B` ist symmetrisch, `det B = 3` (Eigenwerte `3, φ, φ, −φ⁻¹, −φ⁻¹`), `B 1 = 3·1`, `B` erhält `H` und `L`,
* in der Basis `v_i = e_i − e_5` (Spalten von `basisV`) hat `B` die Matrix `goldBH`, d. h. `B·V = V·B_H`,
* `V` bildet `ℤ⁴` bijektiv auf `L` ab (`VᵀV = I + 11ᵀ`).

Die ganzzahlige Konjugation von `B_H` auf `Q ⊕ Q` bzw. `M ⊕ M` steht in `FivePhaseTorusConjugacy.lean`.
-/

open Matrix Real

set_option autoImplicit false

namespace CarmenCore.V25

/-- Zyklische Vorwärtsverschiebung der fünf Phasen: `C e_j = e_{j+1 mod 5}`. -/
def cyc5 : Matrix (Fin 5) (Fin 5) ℤ := Matrix.of fun i j => if (i : ℕ) = ((j : ℕ) + 1) % 5 then 1 else 0

/-- Goldener Fünfphasenoperator `B = I + C + C⁻¹` (als zirkulante Matrix). -/
def goldB : Matrix (Fin 5) (Fin 5) ℤ := !![1, 1, 0, 0, 1; 1, 1, 1, 0, 0; 0, 1, 1, 1, 0; 0, 0, 1, 1, 1; 1, 0, 0, 1, 1]

/-- Reelle Fassung von `B`. -/
def goldBR : Matrix (Fin 5) (Fin 5) ℝ := goldB.map (algebraMap ℤ ℝ)

/-- Matrix von `B` in der relativen Basis `v_i = e_i − e_5`. -/
def goldBH : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, -1; 1, 1, 1, 0; 0, 1, 1, 1; -1, -1, 0, 0]

/-- Die relative Basis: Spalte `i` von `basisV` ist `v_i = e_i − e_5`. -/
def basisV : Matrix (Fin 5) (Fin 4) ℤ := Matrix.of fun i j =>
  if (i : ℕ) = (j : ℕ) then 1 else if (i : ℕ) = 4 then -1 else 0

/-- Reelle Fassung der relativen Basis. -/
def basisVR : Matrix (Fin 5) (Fin 4) ℝ := basisV.map (algebraMap ℤ ℝ)

/-- Summenhomomorphismus `σ(x) = Σ_j x_j` auf `ℤ⁵`. -/
def phaseSum : (Fin 5 → ℤ) →+ ℤ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_zero' := by simp

/-- Relatives ganzzahliges Phasengitter `L = {x ∈ ℤ⁵ : Σ_j x_j = 0}`. -/
def phaseL : AddSubgroup (Fin 5 → ℤ) := AddMonoidHom.ker phaseSum

theorem mem_phaseL (x : Fin 5 → ℤ) : x ∈ phaseL ↔ ∑ i, x i = 0 := by
  simp [phaseL, phaseSum]

/-- Explizite zweite Potenz der zyklischen Schiebung. -/
theorem cyc5_pow_two_aux : cyc5 ^ 2 = !![0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0] := by
  set_option maxRecDepth 6000 in decide

/-- Explizite dritte Potenz der zyklischen Schiebung. -/
theorem cyc5_pow_three_aux : cyc5 ^ 3 = !![0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0] := by
  set_option maxRecDepth 6000 in decide

/-- Explizite vierte Potenz der zyklischen Schiebung. -/
theorem cyc5_pow_four_aux : cyc5 ^ 4 = !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 1, 0, 0, 0, 0] := by
  set_option maxRecDepth 6000 in decide

theorem cyc5_pow_five : cyc5 ^ 5 = 1 := by
  set_option maxRecDepth 6000 in decide

theorem cyc5_pow_four_transpose : cyc5 ^ 4 = cyc5ᵀ := by
  rw [cyc5_pow_four_aux]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cyc5]

theorem cyc5_ne_one : cyc5 ≠ 1 := by
  intro h
  have h04 := Matrix.ext_iff.mpr h 0 4
  simp [cyc5] at h04

theorem cyc5_pow_ne_one (k : ℕ) (hk : 1 ≤ k) (hlt : k < 5) : cyc5 ^ k ≠ 1 := by
  interval_cases k
  · rw [pow_one]
    exact cyc5_ne_one
  · intro h
    have h03 : (cyc5 ^ 2) 0 3 = 0 := by rw [h]; simp
    norm_num [cyc5_pow_two_aux] at h03
  · intro h
    have h02 : (cyc5 ^ 3) 0 2 = 0 := by rw [h]; simp
    norm_num [cyc5_pow_three_aux] at h02
  · intro h
    have h01 : (cyc5 ^ 4) 0 1 = 0 := by rw [h]; simp
    norm_num [cyc5_pow_four_aux] at h01

/-- `B = I + C + C⁻¹`. -/
theorem goldB_eq : goldB = 1 + cyc5 + cyc5 ^ 4 := by
  rw [cyc5_pow_four_aux]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [goldB, cyc5]

theorem goldB_symm : goldBᵀ = goldB := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [goldB]

/-- Die gemeinsame Mode ist Eigenvektor zum Eigenwert 3. -/
theorem goldB_ones : goldB *ᵥ (fun _ => (1 : ℤ)) = (fun _ => 3) := by
  funext i
  fin_cases i <;> simp [goldB, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- `det B = 3`: Produkt der Eigenwerte `3·φ²·φ⁻²`. -/
theorem goldB_det : goldB.det = 3 := by
  set_option maxRecDepth 6000 in decide

/-- Matrix-Identität: `B² − B − I` ist die Einsmatrix (die gemeinsame Mode). -/
theorem goldB_sq_matrix : goldB * goldB = goldB + 1 + Matrix.of fun (_ _ : Fin 5) => (1 : ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [goldB, Matrix.mul_apply, Fin.sum_univ_succ] <;>
    norm_num

/-- Die Einsmatrix wirkt als Summenfunktion. -/
theorem ones_mulVec {α : Type*} [CommRing α] (x : Fin 5 → α) :
    (Matrix.of fun (_ _ : Fin 5) => (1 : α)) *ᵥ x = fun (_ : Fin 5) => ∑ j, x j := by
  funext i
  simp [Matrix.mulVec, dotProduct]

/-- Reelle Fassung der Matrix-Identität `B² = B + I + 11ᵀ`. -/
theorem goldBR_sq_matrix_aux : goldBR * goldBR = goldBR + 1 + Matrix.of fun (_ _ : Fin 5) => (1 : ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [goldBR, Matrix.map_apply, goldB, Matrix.mul_apply,
     Fin.sum_univ_succ] <;>
    norm_num

/-- Auf `H`: `B² = B + I`. -/
theorem goldB_sq_real (x : Fin 5 → ℝ) (hx : ∑ i, x i = 0) :
    goldBR *ᵥ (goldBR *ᵥ x) = goldBR *ᵥ x + x := by
  have hJ : (Matrix.of fun (_ _ : Fin 5) => (1 : ℝ)) *ᵥ x = 0 := by
    funext i
    simp [Matrix.mulVec, dotProduct,hx]
  funext i
  rw [Matrix.mulVec_mulVec, goldBR_sq_matrix_aux, Matrix.add_mulVec, Matrix.add_mulVec, hJ,
    Matrix.one_mulVec, add_zero]

theorem goldB_sq_int (x : Fin 5 → ℤ) (hx : ∑ i, x i = 0) : goldB *ᵥ (goldB *ᵥ x) = goldB *ᵥ x + x := by
  have hJ : (Matrix.of fun (_ _ : Fin 5) => (1 : ℤ)) *ᵥ x = 0 := by
    funext i
    simp [Matrix.mulVec, dotProduct,hx]
  funext i
  rw [Matrix.mulVec_mulVec, goldB_sq_matrix, Matrix.add_mulVec, Matrix.add_mulVec, hJ,
    Matrix.one_mulVec, add_zero]

/-- Auf `H`: `B⁻¹ = B − I`. -/
theorem goldB_inv_real (x : Fin 5 → ℝ) (hx : ∑ i, x i = 0) : goldBR *ᵥ (goldBR *ᵥ x - x) = x := by
  rw [Matrix.mulVec_sub, goldB_sq_real x hx, add_sub_cancel_left]

theorem goldB_inv_int (x : Fin 5 → ℤ) (hx : ∑ i, x i = 0) : goldB *ᵥ (goldB *ᵥ x - x) = x := by
  rw [Matrix.mulVec_sub, goldB_sq_int x hx, add_sub_cancel_left]

/-- Die Spaltensummen der reellen Fassung von `B` sind alle `3`. -/
theorem goldBR_col_sum_aux (j : Fin 5) : ∑ i, goldBR i j = (3 : ℝ) := by
  fin_cases j <;> simp only [goldBR, Matrix.map_apply, goldB,
    Fin.sum_univ_succ] <;> norm_num

/-- Die Spaltensummen von `B` sind alle `3`. -/
theorem goldB_col_sum_aux (j : Fin 5) : ∑ i, goldB i j = 3 := by
  fin_cases j <;> simp only [goldB, Fin.sum_univ_succ] <;>
    norm_num

/-- `B` erhält den relativen Raum `H`. -/
theorem goldB_mem_H_real (x : Fin 5 → ℝ) (hx : ∑ i, x i = 0) : ∑ i, (goldBR *ᵥ x) i = 0 := by
  calc ∑ i, (goldBR *ᵥ x) i = ∑ i, ∑ j, goldBR i j * x j := by
        simp only [Matrix.mulVec, dotProduct]
    _ = ∑ j, ∑ i, goldBR i j * x j := Finset.sum_comm
    _ = ∑ j, (∑ i, goldBR i j) * x j := Finset.sum_congr rfl fun j _ => by simp [Finset.sum_mul]
    _ = 0 := by simp only [goldBR_col_sum_aux, ← Finset.mul_sum, hx, mul_zero]

/-- `B` erhält das relative Gitter `L`. -/
theorem goldB_mem_L (x : Fin 5 → ℤ) (hx : x ∈ phaseL) : goldB *ᵥ x ∈ phaseL := by
  rw [mem_phaseL]
  have hx0 : ∑ i, x i = 0 := (mem_phaseL x).mp hx
  calc ∑ i, (goldB *ᵥ x) i = ∑ i, ∑ j, goldB i j * x j := by
        simp only [Matrix.mulVec, dotProduct]
    _ = ∑ j, ∑ i, goldB i j * x j := Finset.sum_comm
    _ = ∑ j, (∑ i, goldB i j) * x j := Finset.sum_congr rfl fun j _ => by simp [Finset.sum_mul]
    _ = 0 := by simp only [goldB_col_sum_aux, ← Finset.mul_sum, hx0, mul_zero]

/-- Die Spaltensummen der relativen Basis verschwinden. -/
theorem basisV_col_sum_aux (j : Fin 4) : ∑ i, basisV i j = 0 := by
  fin_cases j <;> simp [basisV, Fin.sum_univ_succ]

/-- Die Spaltensummen der reellen relativen Basis verschwinden. -/
theorem basisVR_col_sum_aux (j : Fin 4) : ∑ i, basisVR i j = 0 := by
  fin_cases j <;>
    simp [basisVR, Matrix.map_apply, basisV, Fin.sum_univ_succ]

/-- `v_i` liegt in `L`. -/
theorem basisV_mem_L (y : Fin 4 → ℤ) : basisV.mulVec y ∈ phaseL := by
  rw [mem_phaseL]
  calc ∑ i, (basisV.mulVec y) i = ∑ i, ∑ j, basisV i j * y j := by
        simp only [Matrix.mulVec, dotProduct]
    _ = ∑ j, ∑ i, basisV i j * y j := Finset.sum_comm
    _ = ∑ j, (∑ i, basisV i j) * y j := Finset.sum_congr rfl fun j _ => by simp [Finset.sum_mul]
    _ = 0 := by simp only [basisV_col_sum_aux, zero_mul, Finset.sum_const_zero]

/-- `V` ist injektiv über `ℤ`. -/
theorem basisV_injective_int : Function.Injective (basisV.mulVec : (Fin 4 → ℤ) → Fin 5 → ℤ) := by
  intro y₁ y₂ h
  funext j
  have h0 := congrFun h (0 : Fin 5)
  have h1 := congrFun h (1 : Fin 5)
  have h2 := congrFun h (2 : Fin 5)
  have h3 := congrFun h (3 : Fin 5)
  fin_cases j
  · simpa [Matrix.mulVec, dotProduct, basisV, Fin.sum_univ_succ, Finset.sum_empty] using h0
  · simpa [Matrix.mulVec, dotProduct, basisV, Fin.sum_univ_succ, Finset.sum_empty] using h1
  · simpa [Matrix.mulVec, dotProduct, basisV, Fin.sum_univ_succ, Finset.sum_empty] using h2
  · simpa [Matrix.mulVec, dotProduct, basisV, Fin.sum_univ_succ, Finset.sum_empty] using h3

/-- `V` ist injektiv über `ℝ`. -/
theorem basisV_injective_real : Function.Injective (basisVR.mulVec : (Fin 4 → ℝ) → Fin 5 → ℝ) := by
  intro y₁ y₂ h
  funext j
  have h0 := congrFun h (0 : Fin 5)
  have h1 := congrFun h (1 : Fin 5)
  have h2 := congrFun h (2 : Fin 5)
  have h3 := congrFun h (3 : Fin 5)
  fin_cases j
  · simpa [Matrix.mulVec, dotProduct, basisVR, Matrix.map_apply, basisV, Fin.sum_univ_succ,
      Finset.sum_empty] using h0
  · simpa [Matrix.mulVec, dotProduct, basisVR, Matrix.map_apply, basisV, Fin.sum_univ_succ,
      Finset.sum_empty] using h1
  · simpa [Matrix.mulVec, dotProduct, basisVR, Matrix.map_apply, basisV, Fin.sum_univ_succ,
      Finset.sum_empty] using h2
  · simpa [Matrix.mulVec, dotProduct, basisVR, Matrix.map_apply, basisV, Fin.sum_univ_succ,
      Finset.sum_empty] using h3

/-- Die Zeilensummen der relativen Basiswirkung verschwinden (`V ℤ⁴ ⊆ L`). -/
theorem basisV_mulVec_sum_int_aux (y : Fin 4 → ℤ) : ∑ i, (basisV.mulVec y) i = 0 := by
  calc ∑ i, (basisV.mulVec y) i = ∑ i, ∑ j, basisV i j * y j := by
        simp only [Matrix.mulVec, dotProduct]
    _ = ∑ j, ∑ i, basisV i j * y j := Finset.sum_comm
    _ = ∑ j, (∑ i, basisV i j) * y j := Finset.sum_congr rfl fun j _ => by simp [Finset.sum_mul]
    _ = 0 := by simp only [basisV_col_sum_aux, zero_mul, Finset.sum_const_zero]

/-- Die Zeilensummen der reellen relativen Basiswirkung verschwinden (`V ℝ⁴ ⊆ H`). -/
theorem basisVR_mulVec_sum_real_aux (y : Fin 4 → ℝ) : ∑ i, (basisVR.mulVec y) i = 0 := by
  calc ∑ i, (basisVR.mulVec y) i = ∑ i, ∑ j, basisVR i j * y j := by
        simp only [Matrix.mulVec, dotProduct]
    _ = ∑ j, ∑ i, basisVR i j * y j := Finset.sum_comm
    _ = ∑ j, (∑ i, basisVR i j) * y j := Finset.sum_congr rfl fun j _ => by simp [Finset.sum_mul]
    _ = 0 := by simp only [basisVR_col_sum_aux, zero_mul, Finset.sum_const_zero]

/-- `L` ist genau das Bild von `ℤ⁴` unter `V`: die vier relativen Phasen sind ganzzahlig frei. -/
theorem phaseL_eq_range : ∀ x : Fin 5 → ℤ, x ∈ phaseL ↔ ∃ y : Fin 4 → ℤ, basisV.mulVec y = x := by
  intro x
  constructor
  · intro hx
    have hx0 : ∑ i, x i = 0 := (mem_phaseL x).mp hx
    refine ⟨fun j => x (Fin.castSucc j), ?_⟩
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, basisV, Fin.sum_univ_succ]
    · simp [Matrix.mulVec, dotProduct, basisV, Fin.sum_univ_succ]
    · simp [Matrix.mulVec, dotProduct, basisV, Fin.sum_univ_succ]
    · simp [Matrix.mulVec, dotProduct, basisV, Fin.sum_univ_succ]
    · have hb4 : ∀ j : Fin 4, basisV (Fin.last 4) j = -(1 : ℤ) := by
        intro j
        have hj := j.isLt
        have hne : ¬((4 : ℕ) = (j : ℕ)) := by omega
        simp [basisV, hne]
      have hxcs := hx0
      rw [Fin.sum_univ_castSucc] at hxcs
      have hsum : ∑ i : Fin 4, x (Fin.castSucc i) = -(x (Fin.last 4)) := by omega
      show (basisV.mulVec fun j => x (Fin.castSucc j)) (Fin.last 4) = x (Fin.last 4)
      have hfinal : ∑ j : Fin 4, basisV (Fin.last 4) j * x (Fin.castSucc j) = x (Fin.last 4) := by
        calc ∑ j : Fin 4, basisV (Fin.last 4) j * x (Fin.castSucc j)
            = ∑ j : Fin 4, (-(1 : ℤ)) * x (Fin.castSucc j) := Finset.sum_congr rfl fun j _ => by rw [hb4 j]
          _ = (-(1 : ℤ)) * ∑ j : Fin 4, x (Fin.castSucc j) :=
            Eq.symm (Finset.mul_sum Finset.univ (fun j => x (Fin.castSucc j)) (-(1 : ℤ)))
          _ = (-(1 : ℤ)) * -(x (Fin.last 4)) := by rw [hsum]
          _ = x (Fin.last 4) := by ring
      rw [show (basisV.mulVec fun j => x (Fin.castSucc j)) (Fin.last 4)
          = ∑ j : Fin 4, basisV (Fin.last 4) j * x (Fin.castSucc j) from rfl, hfinal]
  · intro hy
    obtain ⟨y, rfl⟩ := hy
    rw [mem_phaseL]
    exact basisV_mulVec_sum_int_aux y

/-- `H` ist genau das Bild von `ℝ⁴` unter `V`. -/
theorem H_eq_range : ∀ x : Fin 5 → ℝ, (∑ i, x i = 0) ↔ ∃ y : Fin 4 → ℝ, basisVR.mulVec y = x := by
  intro x
  constructor
  · intro hx
    refine ⟨fun j => x (Fin.castSucc j), ?_⟩
    funext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, basisVR, Matrix.map_apply, basisV, Fin.sum_univ_succ]
    · simp [Matrix.mulVec, dotProduct, basisVR, Matrix.map_apply, basisV, Fin.sum_univ_succ]
    · simp [Matrix.mulVec, dotProduct, basisVR, Matrix.map_apply, basisV, Fin.sum_univ_succ]
    · simp [Matrix.mulVec, dotProduct, basisVR, Matrix.map_apply, basisV, Fin.sum_univ_succ]
    · have hb4 : ∀ j : Fin 4, basisVR (Fin.last 4) j = -(1 : ℝ) := by
        intro j
        have hj := j.isLt
        have hne : ¬((4 : ℕ) = (j : ℕ)) := by omega
        simp [basisVR, Matrix.map_apply, basisV, hne]
      have hxcs := hx
      rw [Fin.sum_univ_castSucc] at hxcs
      have hsum : ∑ i : Fin 4, x (Fin.castSucc i) = -(x (Fin.last 4)) := by linarith
      show (basisVR.mulVec fun j => x (Fin.castSucc j)) (Fin.last 4) = x (Fin.last 4)
      have hfinal : ∑ j : Fin 4, basisVR (Fin.last 4) j * x (Fin.castSucc j) = x (Fin.last 4) := by
        calc ∑ j : Fin 4, basisVR (Fin.last 4) j * x (Fin.castSucc j)
            = ∑ j : Fin 4, (-(1 : ℝ)) * x (Fin.castSucc j) := Finset.sum_congr rfl fun j _ => by rw [hb4 j]
          _ = (-(1 : ℝ)) * ∑ j : Fin 4, x (Fin.castSucc j) :=
            Eq.symm (Finset.mul_sum Finset.univ (fun j => x (Fin.castSucc j)) (-(1 : ℝ)))
          _ = (-(1 : ℝ)) * -(x (Fin.last 4)) := by rw [hsum]
          _ = x (Fin.last 4) := by ring
      rw [show (basisVR.mulVec fun j => x (Fin.castSucc j)) (Fin.last 4)
          = ∑ j : Fin 4, basisVR (Fin.last 4) j * x (Fin.castSucc j) from rfl, hfinal]
  · intro hy
    obtain ⟨y, rfl⟩ := hy
    exact basisVR_mulVec_sum_real_aux y


theorem basisV_gram (a b : Fin 4) : ∑ i, basisV i a * basisV i b = if a = b then 2 else 1 := by
  fin_cases a <;> fin_cases b <;>
    simp [basisV, Fin.sum_univ_succ]

/-- Die Spalten von `V` sind orthogonal zur gemeinsamen Mode. -/
theorem basisV_sum (y : Fin 4 → ℤ) : ∑ i, (basisV.mulVec y) i = 0 :=
  basisV_mulVec_sum_int_aux y

/-- Verflechtung: `B·V = V·B_H` – `goldBH` ist die Matrix von `B` in der Basis `(v_i)`. -/
theorem goldB_intertwine : goldB * basisV = basisV * goldBH := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [goldB, basisV, goldBH, Matrix.mul_apply,Fin.sum_univ_succ]

/-- Auf `H` erfüllt `B_H` dieselbe Operatorgleichung wie der Fibonacci-Operator: `B_H² = B_H + I`. -/
theorem goldBH_sq : goldBH * goldBH = goldBH + 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [goldBH, Matrix.mul_apply,Fin.sum_univ_succ]

theorem goldBH_det : goldBH.det = 1 := by
  set_option maxRecDepth 6000 in decide

/-- Ganzzahlige Basiswechselmatrix (Hilfsmatrix für das charakteristische Polynom). -/
def auxU : Matrix (Fin 4) (Fin 4) ℤ := !![0, 1, 0, 0; 1, 0, 1, 1; 0, 0, 1, 0; -1, 0, -1, 0]

/-- Ganzzahlige Inverse der Hilfs-Basiswechselmatrix. -/
def auxUinv : Matrix (Fin 4) (Fin 4) ℤ := !![0, 0, -1, -1; 1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 1]

/-- Blockdiagonale zweier Fibonacci-Operatoren (Hilfsmatrix). -/
def auxFib4 : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 1; 0, 0, 1, 0]

/-- Zweidimensionaler Fibonacci-Operator (Hilfsmatrix). -/
def auxQ2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

theorem auxU_mul_inv : auxU * auxUinv = 1 := by
  set_option maxRecDepth 6000 in decide

theorem auxUinv_mul : auxUinv * auxU = 1 := by
  set_option maxRecDepth 6000 in decide

theorem auxUinv_goldBH_auxU : auxUinv * goldBH * auxU = auxFib4 := by
  set_option maxRecDepth 6000 in decide

theorem auxU_goldBH_conj : goldBH = auxU * auxFib4 * auxUinv := by
  set_option maxRecDepth 6000 in decide

/-- Die Blockdiagonale als Blockmatrix über `Fin 2 ⊕ Fin 2`. -/
theorem auxFib4_eq_reindex :
    auxFib4 = Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks auxQ2 0 0 auxQ2) := by
  set_option maxRecDepth 6000 in decide

/-- Eintragweise Form von `xI − B_H` in der Blockdarstellung. -/
theorem auxFib4_sub_reindex (x : ℝ) :
    x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - auxFib4.map (algebraMap ℤ ℝ)
      = Matrix.reindex finSumFinEquiv finSumFinEquiv
          (x • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
            - Matrix.fromBlocks (auxQ2.map (algebraMap ℤ ℝ)) 0 0 (auxQ2.map (algebraMap ℤ ℝ))) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [auxFib4, auxQ2, Matrix.reindex_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, finSumFinEquiv, Fin.addCases]

/-- Eintragweise Form von `xI − Q`. -/
theorem auxQ2_sub (x : ℝ) :
    x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - auxQ2.map (algebraMap ℤ ℝ) = !![x - 1, -1; -1, x] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [auxQ2, Matrix.map_apply]

/-- Die abgebildete Hilfsmatrix `U` multipliziert sich mit ihrer Inverse zur Eins. -/
theorem auxU_map_mul_inv : auxU.map (algebraMap ℤ ℝ) * auxUinv.map (algebraMap ℤ ℝ) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [auxU, auxUinv, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_succ]

/-- Die Konjugation transformiert `xI − B_H` in `U (xI − Q⊕Q) U⁻¹`. -/
theorem aux_conj (x : ℝ) :
    x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - goldBH.map (algebraMap ℤ ℝ)
      = auxU.map (algebraMap ℤ ℝ) * (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - auxFib4.map (algebraMap ℤ ℝ))
        * auxUinv.map (algebraMap ℤ ℝ) := by
  have hB : auxU.map (algebraMap ℤ ℝ) * auxFib4.map (algebraMap ℤ ℝ) * auxUinv.map (algebraMap ℤ ℝ)
      = goldBH.map (algebraMap ℤ ℝ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, auxU_goldBH_conj]
  rw [Matrix.mul_sub, mul_smul_comm, mul_one, Matrix.sub_mul, smul_mul_assoc,
    auxU_map_mul_inv, hB]

/-- Charakteristisches Polynom von `B_H`: `(λ² − λ − 1)²` – Eigenwerte `φ, φ, −φ⁻¹, −φ⁻¹`. -/
theorem goldBH_charpoly (x : ℝ) :
    (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - goldBH.map (algebraMap ℤ ℝ)).det = (x ^ 2 - x - 1) ^ 2 := by
  have hdetU : (auxU.map (algebraMap ℤ ℝ)).det * (auxUinv.map (algebraMap ℤ ℝ)).det = 1 := by
    rw [← Matrix.det_mul, auxU_map_mul_inv, Matrix.det_one]
  calc (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - goldBH.map (algebraMap ℤ ℝ)).det
      = (auxU.map (algebraMap ℤ ℝ)
          * (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - auxFib4.map (algebraMap ℤ ℝ))
          * auxUinv.map (algebraMap ℤ ℝ)).det := by rw [aux_conj]
    _ = (auxU.map (algebraMap ℤ ℝ) * (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - auxFib4.map (algebraMap ℤ ℝ))).det
          * (auxUinv.map (algebraMap ℤ ℝ)).det :=
        Matrix.det_mul (auxU.map (algebraMap ℤ ℝ) * (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - auxFib4.map (algebraMap ℤ ℝ)))
          (auxUinv.map (algebraMap ℤ ℝ))
    _ = ((auxU.map (algebraMap ℤ ℝ)).det * (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - auxFib4.map (algebraMap ℤ ℝ)).det)
          * (auxUinv.map (algebraMap ℤ ℝ)).det := by
        rw [Matrix.det_mul (auxU.map (algebraMap ℤ ℝ)) (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - auxFib4.map (algebraMap ℤ ℝ))]
    _ = (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - auxFib4.map (algebraMap ℤ ℝ)).det
          * ((auxU.map (algebraMap ℤ ℝ)).det * (auxUinv.map (algebraMap ℤ ℝ)).det) := by ring
    _ = (x • (1 : Matrix (Fin 4) (Fin 4) ℝ) - auxFib4.map (algebraMap ℤ ℝ)).det := by rw [hdetU, mul_one]
    _ = ((x • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
            - Matrix.fromBlocks (auxQ2.map (algebraMap ℤ ℝ)) 0 0 (auxQ2.map (algebraMap ℤ ℝ)))).det := by
        rw [auxFib4_sub_reindex, Matrix.det_reindex_self]
    _ = (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - auxQ2.map (algebraMap ℤ ℝ)).det
          * (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - auxQ2.map (algebraMap ℤ ℝ)).det := by
        have hblock : x • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
            - Matrix.fromBlocks (auxQ2.map (algebraMap ℤ ℝ)) 0 0 (auxQ2.map (algebraMap ℤ ℝ))
          = Matrix.fromBlocks
              (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - auxQ2.map (algebraMap ℤ ℝ)) 0 0
              (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - auxQ2.map (algebraMap ℤ ℝ)) := by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
              Matrix.fromBlocks_apply₂₂]
        rw [hblock, Matrix.det_fromBlocks_zero₂₁]
    _ = ((x - 1) * x - (-1) * (-1)) ^ 2 := by
        rw [auxQ2_sub, Matrix.det_fin_two_of]; ring
    _ = (x ^ 2 - x - 1) ^ 2 := by ring

/-- Die Fibonacci-Rekursion für Potenzen von `B_H`. -/
theorem aux_goldBH_pow_fib (k : ℕ) :
    goldBH ^ (k + 1) = (Nat.fib (k + 1) : ℤ) • goldBH + (Nat.fib k : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
  induction k with
  | zero =>
    rw [Nat.fib_one, Nat.fib_zero, pow_one]
    simp
  | succ n ih =>
    rw [pow_succ, ih, Matrix.add_mul, smul_mul_assoc, smul_mul_assoc, goldBH_sq, smul_add, one_mul,
      add_assoc, add_comm ((Nat.fib (n + 1) : ℤ) • 1) ((Nat.fib n : ℤ) • goldBH), ← add_assoc,
      ← add_smul, show ((n : ℕ) + 1 + 1) = n + 2 from rfl, Nat.fib_add_two,
      add_comm (Nat.fib n) (Nat.fib (n + 1)), Nat.cast_add]

/-- Keine positive Potenz von `B_H` ist die Identität. -/
theorem goldBH_pow_ne_one (k : ℕ) (hk : 1 ≤ k) : goldBH ^ k ≠ 1 := by
  intro h
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [aux_goldBH_pow_fib m] at h
  have hfib : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  have h03 : (Nat.fib (m + 1) : ℤ) * (-1) = 0 := by
    have he := Matrix.ext_iff.mpr h 0 3
    have e03 : goldBH 0 3 = -1 := by simp [goldBH]
    have z03 : (1 : Matrix (Fin 4) (Fin 4) ℤ) 0 3 = 0 := Matrix.one_apply_ne (by decide)
    simp only [Matrix.add_apply, Matrix.smul_apply] at he
    simp only [zsmul_eq_mul, e03, z03, mul_zero, add_zero] at he
    exact he
  omega

/-- Wirkung einer ganzzahligen Matrix auf Gitterpunkte und Toruspunkte (eintragweise `ℤ`-Modulwirkung). -/
def intAction {n : Type*} [Fintype n] {M : Type*} [AddCommGroup M] (A : Matrix n n ℤ) (x : n → M) : n → M :=
  fun i => ∑ j, A i j • x j

/-- Auf `ℤⁿ` ist die Wirkung die gewöhnliche Matrix-Vektor-Multiplikation. -/
theorem intAction_mulVec {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (x : n → ℤ) :
    intAction A x = A *ᵥ x := by
  funext i
  simp [intAction, Matrix.mulVec, dotProduct]

/-- Die Wirkung ist ein Ringhomomorphismus von Matrizen auf Abbildungen. -/
theorem intAction_mul {n : Type*} [Fintype n] {M : Type*} [AddCommGroup M] (A B : Matrix n n ℤ) (x : n → M) :
    intAction (A * B) x = intAction A (intAction B x) := by
  funext i
  simp only [intAction, Matrix.mul_apply, Finset.sum_smul, smul_smul, Finset.smul_sum]
  exact Finset.sum_comm

theorem intAction_one {n : Type*} [Fintype n] [DecidableEq n] {M : Type*} [AddCommGroup M] (x : n → M) :
    intAction (1 : Matrix n n ℤ) x = x := by
  funext i
  simp [intAction, Matrix.one_apply]

/-- Verträglichkeit mit der reellen Matrixmultiplikation. -/
theorem intAction_real {n : Type*} [Fintype n] (A : Matrix n n ℤ) (x : n → ℝ) :
    intAction A x = (A.map (algebraMap ℤ ℝ)) *ᵥ x := by
  funext i
  simp [intAction, Matrix.mulVec, dotProduct, Matrix.map_apply, zsmul_eq_mul]

/-- Die Einbettung `ℝ → UnitAddCircle` ist mit Summen vertauschbar. -/
theorem aux_circle_coe_sum {n : Type*} [Fintype n] (a : n → ℝ) :
    (∑ j, ((a j : ℝ) : UnitAddCircle)) = (((∑ j, a j : ℝ) : ℝ) : UnitAddCircle) := by
  simp only [← QuotientAddGroup.mk'_apply,
    ← map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ)))]

/-- Verträglichkeit mit ganzzahligen Lifts auf den Torus. -/
theorem intAction_circle {n : Type*} [Fintype n] (A : Matrix n n ℤ) (y : n → ℤ) :
    intAction A (fun j => ((y j : ℝ) : UnitAddCircle)) = fun i => (((A *ᵥ y) i : ℝ) : UnitAddCircle) := by
  funext i
  simp only [intAction, Matrix.mulVec, dotProduct, ← AddCircle.coe_zsmul, zsmul_eq_mul]
  rw [aux_circle_coe_sum (fun j => ((A i j : ℝ) * (y j : ℝ)))]
  simp [Int.cast_sum, Int.cast_mul]

/-- Verflechtung für Potenzen: `Bᵏ·V = V·B_Hᵏ`. -/
theorem aux_pow_intertwine (k : ℕ) : goldB ^ k * basisV = basisV * goldBH ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Matrix.mul_assoc, goldB_intertwine, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_succ]

/-- Reelle Verflechtung für Potenzen: `Bᵏ_R·V_R = V_R·B_Hᵏ_R`. -/
theorem aux_pow_intertwine_real (k : ℕ) :
    goldBR ^ k * basisVR = basisVR * (goldBH ^ k).map (algebraMap ℤ ℝ) := by
  have hm := congrArg (fun M : Matrix (Fin 5) (Fin 4) ℤ => M.map (algebraMap ℤ ℝ)) (aux_pow_intertwine k)
  simp only [Matrix.map_mul] at hm
  rw [Matrix.map_pow] at hm
  exact hm

/-- Keine positive Potenz von `B` fixiert den Eintrittsvektor `e₀` relativ zu `V`. -/
theorem aux_goldBR_pow_not_fix (t : ℕ) (ht : 1 ≤ t) :
    (goldBR ^ t) *ᵥ (basisVR.mulVec (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ))
      ≠ basisVR.mulVec (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ) := by
  intro heq
  obtain ⟨m, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  have hstep : (goldBR ^ (m + 1)) *ᵥ (basisVR.mulVec (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ))
      = basisVR.mulVec ((goldBH ^ (m + 1)).map (algebraMap ℤ ℝ) *ᵥ (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ)) := by
    rw [Matrix.mulVec_mulVec, aux_pow_intertwine_real (m + 1), ← Matrix.mulVec_mulVec]
  rw [hstep] at heq
  have hinj := basisV_injective_real heq
  have h3 := congrFun hinj 3
  have key : ∀ M : Matrix (Fin 4) (Fin 4) ℤ,
      (M.map (algebraMap ℤ ℝ) *ᵥ (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ)) 3 = ((M 3 0 : ℤ) : ℝ) := by
    intro M
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have e30 : goldBH 3 0 = -1 := by simp [goldBH]
  have h03 : ((Nat.fib (m + 1) : ℤ) • goldBH + (Nat.fib m : ℤ) • (1 : Matrix (Fin 4) (Fin 4) ℤ)) 3 0
      = (Nat.fib (m + 1) : ℤ) * (-1) := by
    have z30 : (1 : Matrix (Fin 4) (Fin 4) ℤ) 3 0 = 0 := Matrix.one_apply_ne (by decide)
    simp only [Matrix.add_apply, Matrix.smul_apply]
    rw [e30, z30, zsmul_eq_mul, zsmul_eq_mul, mul_zero, add_zero]
    rfl
  have e3 : (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ) 3 = (0 : ℝ) := rfl
  rw [aux_goldBH_pow_fib m, key, h03] at h3
  have hfib : 0 < Nat.fib (m + 1) := Nat.fib_pos.mpr (by omega)
  have hz : (Nat.fib (m + 1) : ℤ) * (-1) = 0 := Int.cast_eq_zero.mp (h3.trans e3.symm)
  rcases mul_eq_zero.mp hz with h0 | h0
  · exact absurd (Nat.cast_eq_zero.mp h0) hfib.ne'
  · exact absurd h0 (by norm_num)

/-- Keine positive Potenz von `B` ist auf `H` die Identität. -/
theorem goldB_pow_ne_id_on_H (k : ℕ) (hk : 1 ≤ k) :
    ∃ x : Fin 5 → ℝ, (∑ i, x i = 0) ∧ (goldBR ^ k) *ᵥ x ≠ x := by
  rcases k with _ | m
  · omega
  · refine ⟨basisVR.mulVec (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ), basisVR_mulVec_sum_real_aux (![(1 : ℝ), 0, 0, 0] : Fin 4 → ℝ), ?_⟩
    exact aux_goldBR_pow_not_fix (m + 1) (by omega)

end CarmenCore.V25
