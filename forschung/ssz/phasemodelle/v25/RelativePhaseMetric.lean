import Mathlib

/-!
# Relative Phasenmetrik und Modenzerlegung 4 = 1 + 3 (Auftrag SSZ – Back to the Core, V16/V17)

Vier Phasenzustände `θ₀,…,θ₃`:

* orthonormale Modenzerlegung in gemeinsame Phase und drei relative Moden (`modeMatrix`);
  eine gemeinsame Phasenverschiebung ändert nur die gemeinsame Mode;
* die phaseninvariante Abstandsform des Zustands `ψ = ½(e^{iθ_a})_a`,
  `⟨dψ,dψ⟩ − |⟨ψ,dψ⟩|² = ¼ Σ dθ_a² − (Σ dθ_a)²/16 = (1/16) Σ_{a<b} (dθ_a − dθ_b)²`;
* der metrische Tensorkandidat `h^(Φ)_ij = (1/16) Σ_{a<b} ∂_i(θ_a−θ_b) ∂_j(θ_a−θ_b)`:
  symmetrisch, positiv semidefinit, invariant unter gemeinsamer lokaler Phasenverschiebung,
  positiv definit genau dann, wenn die relativen Phasengradienten keine Richtung auslöschen,
  und `h^(Φ) = ¼ Jᵀ P J` mit dem Projektor `P = I − ¼11ᵀ` (Rang höchstens 3).

Die Simplexgeometrie der Projektion (`G = (4/3)P`, reguläres Tetraeder) ist bereits in
`Teil.D016_V17` formalisiert und wird hier nicht wiederholt. Die physikalische Kalibrierung
(Umrechnung dimensionsloser Phasenabstände in Längen) ist nicht Teil dieses Moduls.
-/

open Matrix

set_option autoImplicit false

namespace CarmenCore.V25

/-- Orthonormale Modenzerlegung: Zeile 0 ist die gemeinsame Mode `t_Φ = (θ₀+θ₁+θ₂+θ₃)/2`,
die Zeilen 1–3 die relativen Moden `X, Y, Z`. -/
noncomputable def modeMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  !![(1:ℝ)/2, (1:ℝ)/2, (1:ℝ)/2, (1:ℝ)/2;
     1 / Real.sqrt 2, 0, -1 / Real.sqrt 2, 0;
     0, 1 / Real.sqrt 2, 0, -1 / Real.sqrt 2;
     (1:ℝ)/2, -(1:ℝ)/2, (1:ℝ)/2, -(1:ℝ)/2]

/-- Quadrat des Kehrwerts von `√2`. -/
theorem sqrt_two_inv_sq_aux : (Real.sqrt 2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← one_div (Real.sqrt 2), one_div_mul_one_div, Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]

/-- Negativ normierter Kehrwert von `√2`. -/
theorem sqrt_two_neg_inv_aux : -1 / Real.sqrt 2 = -((Real.sqrt 2 : ℝ)⁻¹) := by
  rw [div_eq_mul_inv, neg_mul, one_mul]

/-- Die Modenmatrix ist orthogonal. -/
theorem modeMatrix_orthogonal : modeMatrix * modeMatrixᵀ = 1 := by
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
    rw [one_div_mul_one_div, Real.mul_self_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  have hnn : -1 / Real.sqrt 2 * (-1 / Real.sqrt 2) = 1 / 2 := by
    rw [div_eq_mul_inv, neg_mul, mul_neg]
    norm_num [sqrt_two_inv_sq_aux]
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp only [modeMatrix, Matrix.of_apply] <;>
    norm_num [hsq, hnn, sqrt_two_inv_sq_aux, sqrt_two_neg_inv_aux]

/-- Eine gemeinsame Phasenverschiebung ändert nur die gemeinsame Mode. -/
theorem common_mode_split (θ : Fin 4 → ℝ) (a : ℝ) (i : Fin 4) (hi : i ≠ 0) :
    (modeMatrix *ᵥ (fun j => θ j + a)) i = (modeMatrix *ᵥ θ) i ∧
      (modeMatrix *ᵥ (fun j => θ j + a)) 0 = (modeMatrix *ᵥ θ) 0 + 2 * a := by
  have hrow : ∀ r : Fin 4, (modeMatrix *ᵥ (fun j => θ j + a)) r
      = (modeMatrix *ᵥ θ) r + (∑ j, modeMatrix r j) * a := by
    intro r
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_congr rfl (fun x _ => mul_add (modeMatrix r x) (θ x) a),
      Finset.sum_add_distrib, ← Finset.sum_mul, mul_comm (∑ x, modeMatrix r x) a]
  have hs0 : ∑ j, modeMatrix 0 j = (2 : ℝ) := by
    simp only [modeMatrix, Fin.sum_univ_four, Matrix.of_apply]
    norm_num
  have hsn : ∀ r : Fin 4, r ≠ 0 → ∑ j, modeMatrix r j = 0 := by
    intro r hr
    fin_cases r
    · exact absurd rfl hr
    · simp only [modeMatrix, Fin.sum_univ_four, Matrix.of_apply]
      norm_num [sqrt_two_neg_inv_aux]
    · simp only [modeMatrix, Fin.sum_univ_four, Matrix.of_apply]
      norm_num [sqrt_two_neg_inv_aux]
    · simp only [modeMatrix, Fin.sum_univ_four, Matrix.of_apply]
      norm_num [sqrt_two_neg_inv_aux]
  rw [hrow i, hrow 0]
  constructor
  · rw [hsn i hi, zero_mul, add_zero]
  · rw [hs0]

/-- Der Projektor auf den Kontrastraum. -/
noncomputable def projP : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = j then (3:ℝ)/4 else -(1:ℝ)/4

/-- `P = I − ¼ 11ᵀ`, symmetrisch und idempotent. -/
theorem projP_eq : projP = 1 - (1 / 4 : ℝ) • Matrix.of fun _ _ => (1 : ℝ) := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [projP]
    norm_num
  · simp [projP, h]
    norm_num

theorem projP_idem : projP * projP = projP := by
  have hJ4 : (Matrix.of fun (_ _ : Fin 4) => (1 : ℝ)) * (Matrix.of fun (_ _ : Fin 4) => (1 : ℝ))
      = (4 : ℝ) • (Matrix.of fun (_ _ : Fin 4) => (1 : ℝ)) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.of_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [projP_eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.one_mul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hJ4]
  norm_num

theorem projP_symm : projPᵀ = projP := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [projP, Matrix.transpose_apply]
  · simp [projP, Matrix.transpose_apply, h, Ne.symm h]

/-- Die oberen Dreiecksmengen in `Fin 4`. -/
theorem Ioi_fin4_aux :
    Finset.Ioi (0 : Fin 4) = {(1 : Fin 4), 2, 3} ∧
    Finset.Ioi (1 : Fin 4) = {(2 : Fin 4), 3} ∧
    Finset.Ioi (2 : Fin 4) = {(3 : Fin 4)} ∧
    Finset.Ioi (3 : Fin 4) = ∅ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext b
    simp only [Finset.mem_Ioi, Finset.mem_insert, Finset.mem_singleton]
    fin_cases b <;> decide

/-- Expansion der doppelten `Ioi`-Summe auf `Fin 4`. -/
theorem sum_Ioi_four_aux (f : Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b ∈ Finset.Ioi a, f a b = f 0 1 + f 0 2 + f 0 3 + f 1 2 + f 1 3 + f 2 3 := by
  have h0 : ∑ b ∈ Finset.Ioi (0 : Fin 4), f 0 b = f 0 1 + f 0 2 + f 0 3 := by
    rw [Ioi_fin4_aux.1]
    simp
    ring
  have h1 : ∑ b ∈ Finset.Ioi (1 : Fin 4), f 1 b = f 1 2 + f 1 3 := by
    rw [Ioi_fin4_aux.2.1]
    simp
  have h2 : ∑ b ∈ Finset.Ioi (2 : Fin 4), f 2 b = f 2 3 := by
    rw [Ioi_fin4_aux.2.2.1]
    simp
  have h3 : ∑ b ∈ Finset.Ioi (3 : Fin 4), f 3 b = 0 := by
    rw [Ioi_fin4_aux.2.2.2]
    simp
  rw [Fin.sum_univ_four]
  rw [h0, h1, h2, h3]
  ring

/-- Phaseninvariante Abstandsform für reelle Differentiale. -/
theorem phase_metric_identity (x : Fin 4 → ℝ) :
    (∑ a, x a ^ 2) / 4 - (∑ a, x a) ^ 2 / 16 =
      (∑ a, ∑ b ∈ Finset.Ioi a, (x a - x b) ^ 2) / 16 := by
  have e : ∑ a : Fin 4, x a ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := Fin.sum_univ_four _
  have s : ∑ a : Fin 4, x a = x 0 + x 1 + x 2 + x 3 := Fin.sum_univ_four _
  rw [sum_Ioi_four_aux, e, s]
  ring

/-- Vertauschung von vier Summen über `n, n, Fin 4, Finset.Ioi`. -/
theorem sum_swap_four_aux {n : Type*} [Fintype n] (F : n → n → Fin 4 → Fin 4 → ℝ) :
    ∑ i : n, ∑ j : n, ∑ a : Fin 4, ∑ b ∈ Finset.Ioi a, F i j a b
      = ∑ a : Fin 4, ∑ b ∈ Finset.Ioi a, ∑ i : n, ∑ j : n, F i j a b := by
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_comm
    (f := fun (j : n) (a : Fin 4) => ∑ b ∈ Finset.Ioi a, F i j a b))]
  rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun a _ => Finset.sum_comm
    (t := Finset.Ioi a) (f := fun (j : n) (b : Fin 4) => F i j a b)))]
  rw [Finset.sum_comm
    (f := fun (i : n) (a : Fin 4) => ∑ b ∈ Finset.Ioi a, ∑ j : n, F i j a b)]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_comm
    (t := Finset.Ioi a) (f := fun (i : n) (b : Fin 4) => ∑ j : n, F i j a b))]

/-- Fubini–Study-Form des Phasenzustands `ψ_a = ½ e^{iθ_a}` mit `dψ_a = (i/2) e^{iθ_a} dθ_a`:
`Σ‖dψ‖² − ‖Σ conj(ψ) dψ‖²` ist unabhängig von den Phasen `θ` und gleich der Abstandsform. -/
theorem phase_state_metric (θ x : Fin 4 → ℝ) :
    (∑ a, ‖(Complex.I / 2) * Complex.exp (Complex.I * θ a) * x a‖ ^ 2) -
      ‖∑ a, starRingEnd ℂ ((1 / 2 : ℂ) * Complex.exp (Complex.I * θ a)) *
        ((Complex.I / 2) * Complex.exp (Complex.I * θ a) * x a)‖ ^ 2 =
      (∑ a, x a ^ 2) / 4 - (∑ a, x a) ^ 2 / 16 := by
  have h1 : ∀ a : Fin 4,
      ‖(Complex.I / 2) * Complex.exp (Complex.I * θ a) * x a‖ ^ 2 = x a ^ 2 / 4 := by
    intro a
    rw [norm_mul, norm_mul, mul_pow, mul_pow, norm_div, Complex.norm_I, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num
    ring
  have hstar12 : starRingEnd ℂ ((1 / 2 : ℂ)) = 1 / 2 := by
    rw [starRingEnd_apply, show ((1 / 2 : ℂ)) = (2 : ℂ)⁻¹ by norm_num]
    norm_num
  have hterm : ∀ a : Fin 4,
      starRingEnd ℂ ((1 / 2 : ℂ) * Complex.exp (Complex.I * θ a)) *
        ((Complex.I / 2) * Complex.exp (Complex.I * θ a) * x a)
        = (Complex.I / 4) * (x a : ℂ) := by
    intro a
    have hse : starRingEnd ℂ (Complex.exp (Complex.I * θ a))
        = Complex.exp (-(Complex.I * θ a)) := by
      rw [← Complex.exp_conj]
      simp
    have hrearr : (Complex.I / 2) * Complex.exp (Complex.I * θ a) * x a
        = Complex.exp (Complex.I * θ a) * ((Complex.I / 2) * (x a : ℂ)) := by
      ring
    have hexpmul : Complex.exp (-(Complex.I * θ a)) * Complex.exp (Complex.I * θ a) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [map_mul (starRingEnd ℂ) (1 / 2 : ℂ) (Complex.exp (Complex.I * θ a)), hstar12, hse, hrearr,
      mul_assoc (1 / 2 : ℂ) (Complex.exp (-(Complex.I * θ a)))
        (Complex.exp (Complex.I * θ a) * ((Complex.I / 2) * (x a : ℂ))),
      ← mul_assoc (Complex.exp (-(Complex.I * θ a))) (Complex.exp (Complex.I * θ a))
        ((Complex.I / 2) * (x a : ℂ)), hexpmul, one_mul]
    ring
  have hsum2 : ∑ a, starRingEnd ℂ ((1 / 2 : ℂ) * Complex.exp (Complex.I * θ a)) *
        ((Complex.I / 2) * Complex.exp (Complex.I * θ a) * x a)
      = (Complex.I / 4) * ((∑ a, x a : ℝ) : ℂ) := by
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.mul_sum]
    exact congrArg (fun s : ℂ => (Complex.I / 4) * s)
      (RCLike.ofReal_sum (K := ℂ) Finset.univ x).symm
  rw [Finset.sum_congr rfl (fun a _ => h1 a), ← Finset.sum_div, hsum2, norm_mul, mul_pow,
    norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  norm_num
  ring

/-- Metrischer Tensorkandidat aus den Gradienten `g_a = ∇θ_a`:
`h_ij = (1/16) Σ_{a<b} (g_a − g_b)_i (g_a − g_b)_j`. -/
noncomputable def phaseMetricTensor {n : Type*} [Fintype n] (g : Fin 4 → (n → ℝ)) : Matrix n n ℝ :=
  Matrix.of fun i j => (∑ a, ∑ b ∈ Finset.Ioi a, (g a i - g b i) * (g a j - g b j)) / 16

theorem phaseMetricTensor_symm {n : Type*} [Fintype n] (g : Fin 4 → (n → ℝ)) :
    (phaseMetricTensor g)ᵀ = phaseMetricTensor g := by
  ext i j
  simp only [Matrix.transpose_apply, phaseMetricTensor, Matrix.of_apply]
  refine congrArg (fun s : ℝ => s / 16) ?_
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Quadratform eines Differenzengradienten als Produkt zweier Summen. -/
theorem quad_diff_prod_aux {n : Type*} [Fintype n] (y : n → ℝ) (g : Fin 4 → (n → ℝ)) (a b : Fin 4) :
    (y ⬝ᵥ g a - y ⬝ᵥ g b) ^ 2
      = ∑ i, ∑ j, (y i * (g a i - g b i)) * (y j * (g a j - g b j)) := by
  have hsub : y ⬝ᵥ g a - y ⬝ᵥ g b = ∑ i, y i * (g a i - g b i) := by
    simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
  rw [hsub, pow_two, Finset.sum_mul_sum]

/-- Konstanten Faktor aus einer Doppelsumme ziehen. -/
theorem div_sum_two_aux {n : Type*} [Fintype n] (T : n → n → ℝ) :
    ∑ i : n, ∑ j : n, T i j / 16 = (∑ i : n, ∑ j : n, T i j) / 16 := by
  have h := Finset.sum_div (s := (Finset.univ : Finset n))
    (f := fun i : n => ∑ j : n, T i j) (a := (16 : ℝ))
  rw [h]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_div _ _ _).symm

/-- Eintrag der Quadratform als `Ioi`-Summe über 16. -/
theorem quad_entry_aux {n : Type*} [Fintype n] (g : Fin 4 → (n → ℝ)) (y : n → ℝ) (i j : n) :
    y i * phaseMetricTensor g i j * y j
      = (∑ a, ∑ b ∈ Finset.Ioi a, (y i * (g a i - g b i)) * (y j * (g a j - g b j))) / 16 := by
  simp only [phaseMetricTensor, Matrix.of_apply]
  rw [mul_div_assoc', div_mul_eq_mul_div]
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine congrArg (fun s : ℝ => s / 16) ?_
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- Quadratische Form: Summe der Quadrate der relativen Phasenänderungen in Richtung `y`. -/
theorem phaseMetricTensor_quad {n : Type*} [Fintype n] (g : Fin 4 → (n → ℝ)) (y : n → ℝ) :
    ∑ i, ∑ j, y i * phaseMetricTensor g i j * y j =
      (∑ a, ∑ b ∈ Finset.Ioi a, (y ⬝ᵥ g a - y ⬝ᵥ g b) ^ 2) / 16 := by
  have hex : ∑ i, ∑ j, y i * phaseMetricTensor g i j * y j
      = (∑ i : n, ∑ j : n, ∑ a, ∑ b ∈ Finset.Ioi a,
          (y i * (g a i - g b i)) * (y j * (g a j - g b j))) / 16 := by
    simp only [quad_entry_aux]
    exact div_sum_two_aux (T := fun i j => ∑ a, ∑ b ∈ Finset.Ioi a,
      (y i * (g a i - g b i)) * (y j * (g a j - g b j)))
  rw [hex, sum_swap_four_aux
    (F := fun i j a b => (y i * (g a i - g b i)) * (y j * (g a j - g b j)))]
  refine congrArg (fun s : ℝ => s / 16) ?_
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    (quad_diff_prod_aux y g a b).symm

/-- Eintragform der Quadratform des metrischen Tensors. -/
theorem quad_dot_aux {n : Type*} [Fintype n] (g : Fin 4 → (n → ℝ)) (y : n → ℝ) :
    y ⬝ᵥ (phaseMetricTensor g) *ᵥ y
      = (∑ a, ∑ b ∈ Finset.Ioi a, (y ⬝ᵥ g a - y ⬝ᵥ g b) ^ 2) / 16 := by
  have hex : y ⬝ᵥ (phaseMetricTensor g) *ᵥ y
      = ∑ i, ∑ j, y i * phaseMetricTensor g i j * y j := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hex, phaseMetricTensor_quad g y]

/-- Positiv semidefinit. -/
theorem phaseMetricTensor_posSemidef {n : Type*} [Fintype n] (g : Fin 4 → (n → ℝ)) :
    (phaseMetricTensor g).PosSemidef := by
  have hstar : ∀ y : n → ℝ, star y = y := by intros; simp
  have hh : (phaseMetricTensor g).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, phaseMetricTensor_symm g]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hh (fun y => ?_)
  rw [hstar y, quad_dot_aux]
  exact div_nonneg (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _)
    (by norm_num)

/-- Positiv definit genau dann, wenn keine Richtung `y ≠ 0` alle relativen Phasenänderungen auslöscht. -/
theorem phaseMetricTensor_posDef_iff {n : Type*} [Fintype n] (g : Fin 4 → (n → ℝ)) :
    (phaseMetricTensor g).PosDef ↔
      ∀ y : n → ℝ, y ≠ 0 → ∃ a : Fin 4, ∃ b ∈ Finset.Ioi a, y ⬝ᵥ g a ≠ y ⬝ᵥ g b := by
  have hstar : ∀ y : n → ℝ, star y = y := by intros; simp
  have hh : (phaseMetricTensor g).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, phaseMetricTensor_symm g]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, hpd⟩ y hy
    by_contra hcon
    push Not at hcon
    have hzero : ∑ a, ∑ b ∈ Finset.Ioi a, (y ⬝ᵥ g a - y ⬝ᵥ g b) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b hb => ?_
      rw [hcon a b hb]
      simp
    have hpy := hpd hy
    rw [hstar y, quad_dot_aux, hzero] at hpy
    norm_num at hpy
  · intro hcond
    refine ⟨hh, fun y hy => ?_⟩
    obtain ⟨a, b, hb, hne⟩ := hcond y hy
    have hdiff : y ⬝ᵥ g a - y ⬝ᵥ g b ≠ 0 := by
      intro h0
      exact hne (eq_of_sub_eq_zero h0)
    rw [hstar y, quad_dot_aux]
    exact div_pos
      (Finset.sum_pos' (fun c _ => Finset.sum_nonneg fun d _ => sq_nonneg _)
        ⟨a, Finset.mem_univ a, Finset.sum_pos' (fun d _ => sq_nonneg _)
          ⟨b, hb, sq_pos_of_ne_zero hdiff⟩⟩)
      (by norm_num : (0:ℝ) < 16)

/-- Invarianz unter einer gemeinsamen lokalen Phasenverschiebung `θ_a ↦ θ_a + c(x)`. -/
theorem phaseMetricTensor_common_shift {n : Type*} [Fintype n] (g : Fin 4 → (n → ℝ)) (c : n → ℝ) :
    phaseMetricTensor (fun a => fun i => g a i + c i) = phaseMetricTensor g := by
  ext i j
  simp only [phaseMetricTensor, Matrix.of_apply]
  refine congrArg (fun s : ℝ => s / 16) ?_
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- `h^(Φ) = ¼ Jᵀ P J`. -/
theorem phaseMetricTensor_projector {n : Type*} [Fintype n] [DecidableEq n] (g : Fin 4 → (n → ℝ)) :
    phaseMetricTensor g = (1 / 4 : ℝ) • (Matrix.of fun a i => g a i)ᵀ * projP * Matrix.of fun a i => g a i := by
  have hterm2 : ∀ (u v : ℝ) (a b : Fin 4),
      ((1 / 4) * u * (if b = a then (3:ℝ) / 4 else -(1:ℝ) / 4) * v) * 16
        = (if b = a then 4 * (u * v) else 0) - u * v := by
    intro u v a b; by_cases h : b = a <;> simp [h] <;> ring
  ext i j
  simp only [phaseMetricTensor, projP, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [sum_Ioi_four_aux, div_eq_iff (by norm_num : (16:ℝ) ≠ 0)]
  simp only [Finset.sum_mul]
  simp only [hterm2]
  simp only [Finset.sum_sub_distrib]
  have hif : ∀ a : Fin 4, ∑ b : Fin 4, (if b = a then 4 * (g b i * g a j) else (0:ℝ))
      = 4 * (g a i * g a j) := by
    intro a
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)
      (f := fun b => if b = a then 4 * (g b i * g a j) else (0:ℝ))
      (fun b _ hb => by simp [hb])]
    simp
  rw [Finset.sum_congr rfl (fun a _ => hif a)]
  rw [Finset.sum_comm]
  rw [← Finset.sum_mul_sum]
  have eD : ∑ a : Fin 4, 4 * (g a i * g a j)
      = 4 * (g 0 i * g 0 j) + 4 * (g 1 i * g 1 j) + 4 * (g 2 i * g 2 j) + 4 * (g 3 i * g 3 j) :=
    Fin.sum_univ_four _
  have eS1 : ∑ a : Fin 4, g a i = g 0 i + g 1 i + g 2 i + g 3 i := Fin.sum_univ_four _
  have eS2 : ∑ b : Fin 4, g b j = g 0 j + g 1 j + g 2 j + g 3 j := Fin.sum_univ_four _
  rw [eD, eS1, eS2]
  ring

/-- Rang höchstens 3: der gemeinsamen Mode entspricht kein metrischer Freiheitsgrad. -/
theorem phaseMetricTensor_rank_le {n : Type*} [Fintype n] [DecidableEq n] (g : Fin 4 → (n → ℝ)) :
    Matrix.rank (phaseMetricTensor g) ≤ 3 := by
  rw [phaseMetricTensor_projector g]
  refine le_trans (Matrix.rank_mul_le_left _ _) (le_trans (Matrix.rank_mul_le_right _ _) ?_)
  have hone : projP *ᵥ (fun _ : Fin 4 => (1:ℝ)) = 0 := by
    funext i
    fin_cases i <;>
      simp [projP, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply] <;> norm_num
  have hker : Submodule.span ℝ {(fun _ : Fin 4 => (1:ℝ) : Fin 4 → ℝ)}
      ≤ LinearMap.ker projP.mulVecLin := by
    rw [Submodule.span_le]
    rintro x ⟨x, rfl⟩
    simpa using hone
  have h0 : (fun _ : Fin 4 => (1:ℝ) : Fin 4 → ℝ) ≠ 0 := by
    intro h
    have hz := congrFun h 0
    norm_num at hz
  have hdim : 1 ≤ Module.finrank ℝ (LinearMap.ker projP.mulVecLin) := by
    calc (1:ℕ) = Module.finrank ℝ (Submodule.span ℝ {(fun _ : Fin 4 => (1:ℝ) : Fin 4 → ℝ)}) :=
        (finrank_span_singleton h0).symm
      _ ≤ Module.finrank ℝ (LinearMap.ker projP.mulVecLin) := Submodule.finrank_mono hker
  have hrange : Matrix.rank projP = Module.finrank ℝ (LinearMap.range projP.mulVecLin) := by
    rw [Matrix.rank_eq_finrank_span_cols, ← Matrix.range_mulVecLin]
  have hsum : Module.finrank ℝ (LinearMap.range projP.mulVecLin)
      + Module.finrank ℝ (LinearMap.ker projP.mulVecLin) = 4 := by
    rw [LinearMap.finrank_range_add_finrank_ker projP.mulVecLin, Module.finrank_fin_fun ℝ]
  rw [hrange]
  omega

end CarmenCore.V25
