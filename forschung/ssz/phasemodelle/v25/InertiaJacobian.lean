import Mathlib

/-!
# Trägheits-Jacobi-Tensor und metrische Rekonstruktion (Auftrag SSZ V25, Integration von Trägheit und Metrik)

Aus dem bereits formalisierten relativistischen Kraftgesetz (`SegmentationInertia.lean`, Traversal-Uhr) folgt
für den Impuls `p = m S v` der Jacob-Tensor `M_ij = ∂p_i/∂v_j = mS δ_ij + (mS³/c²) v_i v_j`. Bewiesen wird:

* Eigenstruktur (`mS³` längs `v`, `mS` quer dazu), Inverse, Determinante `m³S⁵`, positive Definitheit –
  jeweils unter der Bindung `S²(1 − |v|²/c²) = 1` (kein stillschweigendes Einsetzen);
* `p` ist differenzierbar mit genau diesem Jacob-Tensor (Lorentz-Faktor `S(v) = (1 − |v|²/c²)^{−1/2}`);
* statische Raumzeit `ds² = −A²c²dt² + h_ij dx^i dx^j`, relativistische Teilchenwirkung `L = −mc²D(v)`:
  die Jacobimatrix am Koordinatenruhezustand ist `M_ij(0) = (m/A) h_ij`, also `h = (A/m)·M(0)`
  (ohne Symmetrieannahme an `h`); die Jacobimatrix an beliebiger Stelle erfordert `hᵀ = h`
  (`momentumStatic_hasFDerivAt`).

Der Rekonstruktionssatz ist ein **bedingter** Satz: Er setzt die relativistische Teilchenwirkung voraus und
besagt nur, welche Information der SSZ-Kern unabhängig liefern müsste. Eine zirkuläre Herleitung (Metrik als
Voraussetzung und als Ergebnis) liegt nicht vor: `h` und `A` sind hier freie Parameter.
-/

open Matrix

namespace CarmenCore.V25

/-- Trägheits-Jacobi-Tensor `M_ij = mS δ_ij + (mS³/c²) v_i v_j`. -/
noncomputable def inertiaTensor (m S c : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (m * S) • 1 + (m * S ^ 3 / c ^ 2) • Matrix.of fun i j => v i * v j

theorem inertiaTensor_symm (m S c : ℝ) (v : Fin 3 → ℝ) : (inertiaTensor m S c v)ᵀ = inertiaTensor m S c v := by
  ext i j
  simp only [inertiaTensor, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply]
  by_cases h : i = j
  · simp [h]
  · have h' : ¬ ((j : Fin 3) = i) := fun e => h e.symm
    simp [h, h', mul_comm]

theorem inertiaTensor_apply (m S c : ℝ) (v : Fin 3 → ℝ) (i j : Fin 3) :
    inertiaTensor m S c v i j = (if i = j then m * S else 0) + m * S ^ 3 / c ^ 2 * (v i * v j) := by
  by_cases h : i = j <;>
    simp [inertiaTensor, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, h]

/-- Bild eines Vektors, komponentenweise. -/
private theorem inertiaTensor_mulVec_apply (m S c : ℝ) (v w : Fin 3 → ℝ) (i : Fin 3) :
    (inertiaTensor m S c v *ᵥ w) i = m * S * w i + m * S ^ 3 / c ^ 2 * (v i * ∑ j, v j * w j) := by
  have h : ∑ j, m * S ^ 3 / c ^ 2 * (v i * v j) * w j = m * S ^ 3 / c ^ 2 * (v i * ∑ j, v j * w j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [Matrix.mulVec, dotProduct, inertiaTensor_apply, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [h]

/-- Die kinematische Identität hinter Longitudinal, Determinante und Inverse: aus `S²(1 − r/c²) = 1` folgt
`mS + mS³·r/c² = mS³`. -/
private theorem kinetic_identity (m S c r : ℝ) (hS : S ^ 2 * (1 - r / c ^ 2) = 1) :
    m * S + m * S ^ 3 * r / c ^ 2 = m * S ^ 3 := by
  have h := congrArg (fun x : ℝ => m * S * x) hS
  rw [mul_one] at h
  linear_combination -h

/-- Die Bindung zwischen Lorentz-Faktor und Geschwindigkeit. -/
def lorentzConstraint (S c : ℝ) (v : Fin 3 → ℝ) : Prop := S ^ 2 * (1 - (∑ i, v i ^ 2) / c ^ 2) = 1

/-- Longitudinal: Eigenwert `mS³` in Bewegungsrichtung. -/
theorem inertiaTensor_long (m S c : ℝ) (v : Fin 3 → ℝ) (hS : lorentzConstraint S c v) :
    inertiaTensor m S c v *ᵥ v = (m * S ^ 3) • v := by
  funext i
  rw [inertiaTensor_mulVec_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  have hr : ∑ j, v j * v j = ∑ i, v i ^ 2 := Finset.sum_congr rfl fun j _ => by ring
  rw [hr]
  have h := congrArg (fun x : ℝ => v i * x) (kinetic_identity m S c (∑ i, v i ^ 2) hS)
  linear_combination h

/-- Transversal: Eigenwert `mS` senkrecht zur Bewegung. -/
theorem inertiaTensor_trans (m S c : ℝ) (v w : Fin 3 → ℝ) (hw : ∑ i, v i * w i = 0) :
    inertiaTensor m S c v *ᵥ w = (m * S) • w := by
  funext i
  rw [inertiaTensor_mulVec_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hw]
  simp only [mul_zero, add_zero]

theorem inertiaTensor_det (m S c : ℝ) (v : Fin 3 → ℝ) (hS : lorentzConstraint S c v) :
    (inertiaTensor m S c v).det = m ^ 3 * S ^ 5 := by
  have hexp : (∑ i, v i * v i) = v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := Fin.sum_univ_three _
  have e00 : inertiaTensor m S c v 0 0 = m * S + m * S ^ 3 / c ^ 2 * (v 0 * v 0) := by simp [inertiaTensor_apply]
  have e11 : inertiaTensor m S c v 1 1 = m * S + m * S ^ 3 / c ^ 2 * (v 1 * v 1) := by simp [inertiaTensor_apply]
  have e22 : inertiaTensor m S c v 2 2 = m * S + m * S ^ 3 / c ^ 2 * (v 2 * v 2) := by simp [inertiaTensor_apply]
  have e01 : inertiaTensor m S c v 0 1 = m * S ^ 3 / c ^ 2 * (v 0 * v 1) := by simp [inertiaTensor_apply]
  have e10 : inertiaTensor m S c v 1 0 = m * S ^ 3 / c ^ 2 * (v 1 * v 0) := by simp [inertiaTensor_apply]
  have e02 : inertiaTensor m S c v 0 2 = m * S ^ 3 / c ^ 2 * (v 0 * v 2) := by simp [inertiaTensor_apply]
  have e20 : inertiaTensor m S c v 2 0 = m * S ^ 3 / c ^ 2 * (v 2 * v 0) := by simp [inertiaTensor_apply]
  have e12 : inertiaTensor m S c v 1 2 = m * S ^ 3 / c ^ 2 * (v 1 * v 2) := by simp [inertiaTensor_apply]
  have e21 : inertiaTensor m S c v 2 1 = m * S ^ 3 / c ^ 2 * (v 2 * v 1) := by simp [inertiaTensor_apply]
  have hdet : (inertiaTensor m S c v).det = m ^ 3 * S ^ 3 + m ^ 3 * S ^ 5 * ((∑ i, v i * v i) / c ^ 2) := by
    rw [Matrix.det_fin_three, e00, e11, e22, e01, e10, e02, e20, e12, e21, hexp]
    ring
  rw [hdet]
  have hr : ∑ i, v i * v i = ∑ i, v i ^ 2 := Finset.sum_congr rfl fun i _ => by ring
  rw [hr]
  have h := congrArg (fun x : ℝ => m ^ 3 * S ^ 3 * x) hS
  rw [mul_one] at h
  linear_combination -h

theorem inertiaTensor_inv (m S c : ℝ) (v : Fin 3 → ℝ) (hS : lorentzConstraint S c v) (hm : m ≠ 0) (hS0 : S ≠ 0) :
    (inertiaTensor m S c v)⁻¹ = (1 / (m * S)) • (1 - (1 / c ^ 2) • Matrix.of fun i j => v i * v j) := by
  have hr : ∑ k, v k * v k = ∑ i, v i ^ 2 := Finset.sum_congr rfl fun k _ => by ring
  have hkin := kinetic_identity m S c (∑ i, v i ^ 2) hS
  have hcoef : m * S ^ 3 / c ^ 2 * (1 / (m * S)) -
      (m * S * (1 / (m * S) * (1 / c ^ 2)) +
        m * S ^ 3 / c ^ 2 * (1 / (m * S) * (1 / c ^ 2) * ∑ k, v k * v k)) = 0 := by
    rw [hr]
    have h2 := congrArg (fun x : ℝ => (1 / c ^ 2) * (1 / (m * S)) * x) hkin
    linear_combination -h2
  apply Matrix.inv_eq_left_inv
  have hOO : (Matrix.of fun i j => v i * v j) * (Matrix.of fun i j => v i * v j) =
      (∑ k, v k * v k) • (Matrix.of fun i j => v i * v j) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_three]
    ring
  have hda : m * S * (1 / (m * S)) = 1 := by field_simp
  show (1 / (m * S)) • (1 - (1 / c ^ 2) • Matrix.of fun i j => v i * v j) * inertiaTensor m S c v = 1
  rw [smul_sub, smul_smul, inertiaTensor, sub_mul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, smul_smul,
    hOO]
  rw [sub_eq_iff_eq_add] at hcoef
  rw [hda, one_smul, ← add_smul, hcoef, zero_add, add_smul, add_sub_cancel_right]

theorem inertiaTensor_posDef (m S c : ℝ) (v : Fin 3 → ℝ) (hS : lorentzConstraint S c v) (hm : 0 < m) (hS0 : 0 < S) :
    (inertiaTensor m S c v).PosDef := by
  have _hS : lorentzConstraint S c v := hS
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr (inertiaTensor_symm m S c v))
    fun x hx => ?_
  show 0 < x ⬝ᵥ (inertiaTensor m S c v *ᵥ x)
  have hmul : inertiaTensor m S c v *ᵥ x = (m * S) • x + (m * S ^ 3 / c ^ 2 * (v ⬝ᵥ x)) • v := by
    funext i
    rw [inertiaTensor_mulVec_apply]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    ring
  have hx2 : 0 < x ⬝ᵥ x := by
    have h2 : 0 ≤ x ⬝ᵥ x := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
    rcases lt_or_eq_of_le h2 with h | h
    · exact h
    · exact absurd (dotProduct_self_eq_zero.mp h.symm) hx
  rw [hmul]
  rw [show x ⬝ᵥ ((m * S) • x + (m * S ^ 3 / c ^ 2 * (v ⬝ᵥ x)) • v) =
      x ⬝ᵥ ((m * S) • x) + x ⬝ᵥ ((m * S ^ 3 / c ^ 2 * (v ⬝ᵥ x)) • v) from by
      simp only [dotProduct, Pi.add_apply, mul_add, Finset.sum_add_distrib], dotProduct_smul, dotProduct_smul]
  rw [dotProduct_comm x v]
  simp only [smul_eq_mul]
  have h1 : 0 < m * S * (x ⬝ᵥ x) := mul_pos (mul_pos hm hS0) hx2
  have hb : 0 ≤ m * S ^ 3 / c ^ 2 := by positivity
  have h2 : 0 ≤ m * S ^ 3 / c ^ 2 * (v ⬝ᵥ x) * (v ⬝ᵥ x) := by
    nlinarith [mul_nonneg hb (sq_nonneg (v ⬝ᵥ x))]
  linarith

/-- Lorentz-Faktor `S(v) = (1 − |v|²/c²)^{−1/2}`. -/
noncomputable def lorentzFactor (c : ℝ) (v : Fin 3 → ℝ) : ℝ := 1 / Real.sqrt (1 - (∑ i, v i ^ 2) / c ^ 2)

theorem lorentzFactor_constraint (c : ℝ) (v : Fin 3 → ℝ) (h : (∑ i, v i ^ 2) < c ^ 2) :
    lorentzConstraint (lorentzFactor c v) c v := by
  have hnn : (0:ℝ) ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have hc2 : 0 < c ^ 2 := lt_of_le_of_lt hnn h
  have hu : 0 < 1 - (∑ i, v i ^ 2) / c ^ 2 := by
    rw [sub_pos, div_lt_one hc2]
    exact h
  have hd : Real.sqrt (1 - (∑ i, v i ^ 2) / c ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hu
  unfold lorentzConstraint lorentzFactor
  have hs : Real.sqrt (1 - (∑ i, v i ^ 2) / c ^ 2) ^ 2 = 1 - (∑ i, v i ^ 2) / c ^ 2 := Real.sq_sqrt hu.le
  rw [one_div, inv_pow, hs]
  exact inv_mul_cancel₀ (ne_of_gt hu)

/-- Richtungsableitung der quadrierten Norm: `v ↦ ∑ i, v i²` hat das Differential `w ↦ 2·(v·w)`. -/
private theorem quad_hasFDerivAt (v : Fin 3 → ℝ) :
    HasFDerivAt (fun v : Fin 3 → ℝ => ∑ i, v i ^ 2)
      (2 • ∑ i, v i • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)) v := by
  have h : HasFDerivAt (fun v : Fin 3 → ℝ => ∑ i, v i ^ 2)
      (∑ i, (v i • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        v i • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ))) v := by
    have h0 : HasFDerivAt (∑ i : Fin 3, fun v : Fin 3 → ℝ => v i ^ 2)
        (∑ i : Fin 3, (v i • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ) +
          v i • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ))) v := by
      refine HasFDerivAt.sum fun i _ => ?_
      exact ((hasFDerivAt_apply (𝕜 := ℝ) i v).mul (hasFDerivAt_apply (𝕜 := ℝ) i v)).congr_of_eventuallyEq
        (f₁ := fun v : Fin 3 → ℝ => v i ^ 2) (Filter.Eventually.of_forall fun v => by simp [pow_two, Pi.mul_apply])
    refine h0.congr_of_eventuallyEq ?_
    exact Filter.Eventually.of_forall fun x =>
      (Finset.sum_apply x Finset.univ (fun i (v : Fin 3 → ℝ) => v i ^ 2)).symm
  refine h.congr_fderiv ?_
  rw [Finset.sum_add_distrib, two_smul]

/-- `t ↦ 1/√t` an der positiven Stelle `u`; der Wert ist `-1/(2·√u·u)`. -/
private theorem inv_sqrt_deriv (u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun t : ℝ => 1 / Real.sqrt t) (-(1 / (2 * Real.sqrt u * u))) u := by
  have hs : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu.le
  have h1 := (hasDerivAt_const u (1 : ℝ)).div (Real.hasDerivAt_sqrt (ne_of_gt hu)) (Real.sqrt_ne_zero'.mpr hu)
  refine h1.congr_deriv ?_
  field_simp
  nlinarith [hs]

/-- Impuls `p(v) = m S(v) v`. -/
noncomputable def momentum (m c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ := (m * lorentzFactor c v) • v

/-- Der Impuls ist an jeder Stelle mit `|v| < c` differenzierbar, und sein Differential ist der
Trägheits-Jacobi-Tensor. -/
theorem momentum_hasFDerivAt (m c : ℝ) (hc : 0 < c) (v : Fin 3 → ℝ) (hv : (∑ i, v i ^ 2) < c ^ 2) :
    HasFDerivAt (momentum m c) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin (inertiaTensor m (lorentzFactor c v) c v))) v := by
  have hnn : (0:ℝ) ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have hc2 : 0 < c ^ 2 := lt_of_le_of_lt hnn hv
  have hu : 0 < 1 - (∑ i, v i ^ 2) / c ^ 2 := by
    rw [sub_pos, div_lt_one hc2]
    exact hv
  have h1 : HasDerivAt (fun t : ℝ => 1 - t / c ^ 2) (-(1 / c ^ 2)) (∑ i, v i ^ 2) :=
    ((hasDerivAt_id _).div_const (c ^ 2)).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => 1 / Real.sqrt (1 - t / c ^ 2))
      (-(1 / (2 * Real.sqrt (1 - (∑ i, v i ^ 2) / c ^ 2) * (1 - (∑ i, v i ^ 2) / c ^ 2))) * -(1 / c ^ 2))
      (∑ i, v i ^ 2) :=
    HasDerivAt.comp (x := ∑ i, v i ^ 2) (h₂ := fun t : ℝ => 1 / Real.sqrt t) (h := fun t : ℝ => 1 - t / c ^ 2)
      (inv_sqrt_deriv _ hu) h1
  have hcomp := (HasFDerivAt.comp v (g := fun t : ℝ => 1 / Real.sqrt (1 - t / c ^ 2))
      (f := fun v : Fin 3 → ℝ => ∑ i, v i ^ 2) h2.hasFDerivAt (quad_hasFDerivAt v)).congr_of_eventuallyEq
    (f₁ := lorentzFactor c) (Filter.Eventually.of_forall fun x => rfl)
  have hid : HasFDerivAt (fun v : Fin 3 → ℝ => v) (1 : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) v := hasFDerivAt_id v
  have hs1 := hcomp.const_mul m
  have hs2 := hs1.smul hid
  have hs3 := hs2.congr_of_eventuallyEq (f₁ := momentum m c) (Filter.Eventually.of_forall fun x => rfl)
  refine hs3.congr_fderiv ?_
  ext w i
  simp
  have hu' : 1 - (∑ i, v i ^ 2) / c ^ 2 = (c ^ 2 - ∑ i, v i ^ 2) / c ^ 2 := by field_simp [ne_of_gt hc2]
  have hnn2 : 0 < (c ^ 2 - ∑ i, v i ^ 2) / c ^ 2 := by rw [← hu']; exact hu
  have hsq : Real.sqrt ((c ^ 2 - ∑ i, v i ^ 2) / c ^ 2) ^ 2 = (c ^ 2 - ∑ i, v i ^ 2) / c ^ 2 :=
    Real.sq_sqrt hnn2.le
  have hd : Real.sqrt ((c ^ 2 - ∑ i, v i ^ 2) / c ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hnn2
  -- Skalaridentität: `2·S' = S³/c²` mit `S = 1/√u`, `u = 1 − |v|²/c²` (denn `√u² = u`)
  have hsc : 2 * ((1 - (∑ i, v i ^ 2) / c ^ 2)⁻¹ * ((Real.sqrt (1 - (∑ i, v i ^ 2) / c ^ 2))⁻¹ * 2⁻¹) * (c ^ 2)⁻¹) = lorentzFactor c v ^ 3 / c ^ 2 := by
    unfold lorentzFactor
    rw [hu']
    field_simp
    rw [hsq]
    field_simp
  have hs : 2 * ∑ x, v x * w x * ((1 - (∑ i, v i ^ 2) / c ^ 2)⁻¹ * ((Real.sqrt (1 - (∑ i, v i ^ 2) / c ^ 2))⁻¹ * 2⁻¹) * (c ^ 2)⁻¹) = lorentzFactor c v ^ 3 / c ^ 2 * ∑ x, v x * w x := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← mul_assoc, mul_comm 2 (v x * w x), mul_assoc, hsc]
    ring
  rw [hs, inertiaTensor_mulVec_apply]
  ring
/-- Lapse-Funktion einer statischen Raumzeit: `D(v) = √(A² − h_ij v^i v^j / c²)`. -/
noncomputable def lapseAt (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (A ^ 2 - (∑ i, ∑ j, h i j * v i * v j) / c ^ 2)

/-- Impuls bei vorgegebener statischer Raumzeit: `p_i = m h_ij v^j / D(v)`. -/
noncomputable def momentumStatic (m A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (m / lapseAt A h c v) • (h *ᵥ v)

/-- Quadratische Form der Metrik: `Q(v) = Σᵢⱼ hᵢⱼ vⁱ vʲ` (definitionsgleich mit dem Argument von `lapseAt`). -/
private noncomputable def quadForm (h : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : ℝ :=
  ∑ i, ∑ j, h i j * v i * v j

/-- Differential von `Q` an der Stelle `v`: `w ↦ Σᵢⱼ hᵢⱼ (vⁱ wʲ + wⁱ vʲ)`. -/
private noncomputable def quadDeriv (h : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i, ∑ j, ((h i j * v i) • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) +
    v j • (h i j • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)))

private theorem quadForm_hasFDerivAt (h : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    HasFDerivAt (𝕜 := ℝ) (quadForm h) (quadDeriv h v) v := by
  have hterm : ∀ i j : Fin 3, HasFDerivAt (𝕜 := ℝ) (fun v : Fin 3 → ℝ => h i j * v i * v j)
      ((h i j * v i) • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        v j • (h i j • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ))) v := by
    intro i j
    exact (hasFDerivAt_apply (𝕜 := ℝ) i v).const_mul (h i j) |>.mul (hasFDerivAt_apply (𝕜 := ℝ) j v)
  have hi : ∀ i : Fin 3, HasFDerivAt (𝕜 := ℝ) (∑ j : Fin 3, fun y : Fin 3 → ℝ => h i j * y i * y j)
      (∑ j : Fin 3, ((h i j * v i) • (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ) +
        v j • (h i j • (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)))) v := by
    intro i
    exact HasFDerivAt.sum (𝕜 := ℝ) fun j _ => hterm i j
  have h0 : HasFDerivAt (𝕜 := ℝ) (∑ i : Fin 3, fun y : Fin 3 → ℝ => ∑ j, h i j * y i * y j) (quadDeriv h v) v :=
    HasFDerivAt.sum (𝕜 := ℝ) fun i _ => hi i
  refine h0.congr_of_eventuallyEq (f₁ := quadForm h) ?_
  exact Filter.Eventually.of_forall fun x =>
    (Finset.sum_apply x Finset.univ (fun i (x' : Fin 3 → ℝ) => ∑ j, h i j * x' i * x' j)).symm

/-- Bild des Differentials von `Q`: `Q'(v) w = (h v)·w + (hᵀ v)·w`; ohne Symmetrie von `h` sind das zwei
verschiedene Terme. -/
private theorem quadDeriv_apply (h : Matrix (Fin 3) (Fin 3) ℝ) (v w : Fin 3 → ℝ) :
    quadDeriv h v w = (h *ᵥ v) ⬝ᵥ w + (hᵀ *ᵥ v) ⬝ᵥ w := by
  simp only [quadDeriv, _root_.sum_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    ContinuousLinearMap.proj_apply]
  have h1 : ∀ i : Fin 3, (∑ j : Fin 3, (h i j * v i * w j + v j * (h i j * w i)))
      = (∑ j : Fin 3, h i j * v i * w j) + (∑ j : Fin 3, h i j * v j) * w i := by
    intro i
    rw [Finset.sum_add_distrib]
    have e : (∑ j : Fin 3, v j * (h i j * w i)) = ∑ j : Fin 3, (h i j * v j) * w i :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [e, ← Finset.sum_mul]
  have h2 : (∑ i : Fin 3, (∑ j : Fin 3, h i j * v j) * w i) = (h *ᵥ v) ⬝ᵥ w := by
    simp [Matrix.mulVec, dotProduct]
  have h3 : (∑ i : Fin 3, ∑ j : Fin 3, h i j * v i * w j) = (hᵀ *ᵥ v) ⬝ᵥ w := by
    rw [Finset.sum_comm]
    have e : ∀ j : Fin 3, (∑ i : Fin 3, h i j * v i * w j) = (hᵀ *ᵥ v) j * w j := by
      intro j
      rw [← Finset.sum_mul]
      rfl
    rw [show (∑ j : Fin 3, ∑ i : Fin 3, h i j * v i * w j) = ∑ j : Fin 3, (hᵀ *ᵥ v) j * w j from
      Finset.sum_congr rfl fun j _ => e j]
    simp [dotProduct]
  have step : (∑ i : Fin 3, ∑ j : Fin 3, (h i j * v i * w j + v j * (h i j * w i)))
      = (∑ i : Fin 3, ∑ j : Fin 3, h i j * v i * w j) + (∑ i : Fin 3, (∑ j : Fin 3, h i j * v j) * w i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => h1 i
  rw [step, h2, h3]
  ring

/-- `t ↦ m / t` an der von Null verschiedenen Stelle `y`: Differential `t ↦ -(m / y²)·t`. -/
private theorem const_div_hasFDerivAt (m y : ℝ) (hy : y ≠ 0) :
    HasFDerivAt (𝕜 := ℝ) (fun t : ℝ => m / t) (ContinuousLinearMap.toSpanSingleton ℝ (-(m / y ^ 2))) y := by
  have h0 : HasDerivAt (fun t : ℝ => m / t) ((0 * y - m * 1) / y ^ 2) y :=
    (hasDerivAt_const y m).div (hasDerivAt_id y) hy
  have h1 : HasDerivAt (fun t : ℝ => m / t) (-(m / y ^ 2)) y := h0.congr_deriv (by ring)
  refine h1.hasFDerivAt.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z => ?_
  simp [smul_eq_mul]

/-- Differential der Lapse-Funktion an jeder Stelle mit `D(v) > 0`:
`D'(v) = (1 / (2D(v))) · (-(1/c²) · Q'(v))`. -/
private theorem lapseAt_hasFDerivAt (A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (v : Fin 3 → ℝ)
    (hv : 0 < lapseAt A h c v) :
    HasFDerivAt (𝕜 := ℝ) (lapseAt A h c) ((1 / (2 * lapseAt A h c v)) • -(c ^ 2)⁻¹ • quadDeriv h v) v := by
  have e : ∀ x : Fin 3 → ℝ, quadForm h x / c ^ 2 = (c ^ 2)⁻¹ * quadForm h x := fun x => by ring
  have harg : A ^ 2 - (c ^ 2)⁻¹ * quadForm h v ≠ 0 := by
    intro h0
    have hz : lapseAt A h c v = 0 := by
      show Real.sqrt (A ^ 2 - quadForm h v / c ^ 2) = 0
      rw [e v, h0]
      simp
    exact hv.ne' hz
  have hg' : HasFDerivAt (𝕜 := ℝ) (fun y : Fin 3 → ℝ => A ^ 2 - (c ^ 2)⁻¹ * quadForm h y)
      (-((c ^ 2)⁻¹ • quadDeriv h v)) v :=
    (quadForm_hasFDerivAt h v).const_mul (c ^ 2)⁻¹ |>.const_sub (A ^ 2)
  have hs := (Real.hasDerivAt_sqrt harg).hasFDerivAt.comp v hg'
  have hEq : lapseAt A h c =ᶠ[nhds v] (fun x : ℝ => Real.sqrt x) ∘
      fun y : Fin 3 → ℝ => A ^ 2 - (c ^ 2)⁻¹ * quadForm h y := by
    filter_upwards with y
    show Real.sqrt (A ^ 2 - quadForm h y / c ^ 2) = _
    rw [e y]
    rfl
  refine hs.congr_of_eventuallyEq (f₁ := lapseAt A h c) hEq |>.congr_fderiv ?_
  have hD : lapseAt A h c v = Real.sqrt (A ^ 2 - (c ^ 2)⁻¹ * quadForm h v) := by
    show Real.sqrt (A ^ 2 - quadForm h v / c ^ 2) = _
    rw [e v]
  rw [hD]
  refine ContinuousLinearMap.ext fun w => ?_
  simp [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc]

/-- Differential von `v ↦ h *ᵥ v` ist die Matrixabbildung selbst. -/
private theorem mulVec_hasFDerivAt (h : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) :
    HasFDerivAt (𝕜 := ℝ) (fun v : Fin 3 → ℝ => h *ᵥ v) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin h)) v :=
  (LinearMap.toContinuousLinearMap (Matrix.mulVecLin h)).hasFDerivAt.congr_of_eventuallyEq
    (f₁ := fun v : Fin 3 → ℝ => h *ᵥ v) (Filter.Eventually.of_forall fun _ => rfl)

/-- Jacobimatrix im Koordinatenruhezustand: `M_ij(0) = (m/A) h_ij`. -/
theorem momentumStatic_hasFDerivAt_zero (m A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    HasFDerivAt (momentumStatic m A h c) (LinearMap.toContinuousLinearMap (Matrix.mulVecLin ((m / A) • h))) 0 := by
  have _hc : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
  have hD0 : lapseAt A h c 0 = A := by simp [lapseAt, Real.sqrt_sq_eq_abs, abs_of_pos hA]
  have hq : quadDeriv h 0 = 0 := by simp [quadDeriv]
  have hv : 0 < lapseAt A h c 0 := by rw [hD0]; exact hA
  have hD : HasFDerivAt (𝕜 := ℝ) (lapseAt A h c) 0 0 := by
    have h1 := lapseAt_hasFDerivAt A h c 0 hv
    rw [hq] at h1
    refine h1.congr_fderiv ?_
    simp
  have hne : lapseAt A h c 0 ≠ 0 := by rw [hD0]; exact ne_of_gt hA
  have hinv := (const_div_hasFDerivAt m _ hne).comp 0 hD
  have hinv0 : HasFDerivAt (𝕜 := ℝ) (fun v : Fin 3 → ℝ => m / lapseAt A h c v) 0 0 := by
    have h1 := hinv.congr_of_eventuallyEq (f₁ := fun v : Fin 3 → ℝ => m / lapseAt A h c v)
      (Filter.Eventually.of_forall fun x => rfl)
    refine h1.congr_fderiv ?_
    simp
  have hs := hinv0.smul (mulVec_hasFDerivAt h 0)
  refine hs.congr_of_eventuallyEq (f₁ := momentumStatic m A h c) (Filter.Eventually.of_forall fun x => rfl) |>.congr_fderiv ?_
  rw [hD0]
  refine ContinuousLinearMap.ext fun w => ?_
  refine funext fun i => ?_
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]

/-- Jacobimatrix an beliebiger Stelle mit `D(v) > 0` **und symmetrischem `h`**:
`M_ij = (m/D) h_ij + (m/(c²D³)) (hv)_i (hv)_j`.
Ohne `hᵀ = h` enthält die Ableitung der Quadratform zusätzlich `(hᵀv)_j`; die Formel ist dann falsch
(Gegenbeispiel `h = E₁₂`, `v = e₂`, `A = m = c = 1`: wahrer Eintrag `(0,0)` gleich `1/2`, die Formel behauptete `1`). Die Symmetrie des
metrischen Tensors ist daher Voraussetzung dieses Satzes und wird nicht aus der Segmentierung abgeleitet. -/
theorem momentumStatic_hasFDerivAt (m A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (hsymm : hᵀ = h) (c : ℝ) (hc : 0 < c)
    (v : Fin 3 → ℝ) (hv : 0 < lapseAt A h c v) :
    HasFDerivAt (momentumStatic m A h c)
      (LinearMap.toContinuousLinearMap (Matrix.mulVecLin ((m / lapseAt A h c v) • h +
        (m / (c ^ 2 * lapseAt A h c v ^ 3)) • Matrix.of fun i j => (h *ᵥ v) i * (h *ᵥ v) j))) v := by
  have hne : lapseAt A h c v ≠ 0 := ne_of_gt hv
  have hQw : ∀ w : Fin 3 → ℝ, quadDeriv h v w = 2 * ((h *ᵥ v) ⬝ᵥ w) := by
    intro w
    rw [quadDeriv_apply, hsymm]
    ring
  have hinv := (const_div_hasFDerivAt m _ hne).comp v (lapseAt_hasFDerivAt A h c v hv)
  have hinv' := hinv.congr_of_eventuallyEq (f₁ := fun v : Fin 3 → ℝ => m / lapseAt A h c v)
    (Filter.Eventually.of_forall fun x => rfl)
  have hs := hinv'.smul (mulVec_hasFDerivAt h v)
  refine hs.congr_of_eventuallyEq (f₁ := momentumStatic m A h c) (Filter.Eventually.of_forall fun x => rfl) |>.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  refine funext fun i => ?_
  set a : Fin 3 → ℝ := h *ᵥ v with ha
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hsum : (∑ j : Fin 3, m / (c ^ 2 * lapseAt A h c v ^ 3) * (a i * a j) * w j)
      = m / (c ^ 2 * lapseAt A h c v ^ 3) * (a i * (a ⬝ᵥ w)) := by
    rw [show (∑ j : Fin 3, m / (c ^ 2 * lapseAt A h c v ^ 3) * (a i * a j) * w j)
        = ∑ j : Fin 3, (m / (c ^ 2 * lapseAt A h c v ^ 3) * a i) * (a j * w j) from
      Finset.sum_congr rfl fun j _ => by ring, ← Finset.mul_sum, ← dotProduct]
    ring
  rw [hQw w, hsum]
  field_simp [ne_of_gt hc]

/-- Metrische Rekonstruktion (bedingt): unter der relativistischen Teilchenwirkung gilt
`h = (A/m) · M(0)`; der räumliche metrische Tensor ist durch die Trägheitsantwort im Ruheszustand und die
äußere Uhrenrate bestimmt. -/
theorem metric_reconstruction (m A : ℝ) (h : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (hA : 0 < A) (hc : 0 < c) (hm : m ≠ 0) :
    (A / m) • LinearMap.toMatrix'
        (fderiv ℝ (momentumStatic m A h c) (0 : Fin 3 → ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) = h := by
  rw [(momentumStatic_hasFDerivAt_zero m A h c hA hc).fderiv, LinearMap.coe_toContinuousLinearMap]
  have hM : LinearMap.toMatrix' (Matrix.mulVecLin ((m / A) • h)) = (m / A) • h := LinearMap.toMatrix'_toLin' _
  have h1 : A / m * (m / A) = 1 := by field_simp
  rw [hM, smul_smul, h1, one_smul]

end CarmenCore.V25
