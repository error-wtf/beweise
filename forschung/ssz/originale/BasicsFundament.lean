import Mathlib

/-!
D036, D044 §§3–9, BASIC-01/02/07/08/09/10/11/20/23/24:
Foundational SSZ definitions and theorems directly from the original framework:
1. Reference segmentation `N₀ = 4` from quarter-turn quantization `N₀ * (π/2) = 2π`.
2. Inner/outer segmentation `D = 1 / ((1 + Ξ_in)(1 + Ξ_out))`, positivity, and gauge non-uniqueness.
3. Compatibility of `E = h * f₀ * (N / N₀)` vs `E = h * f_seg` and prevention of double correction.
4. D036/D044 temporal interference `F = (∑ fᵢ)²` vs incoherent sum `N = ∑ fᵢ²` with cross terms and counterexamples.
5. Tetrahedral weighted segment tensor `(S, A, B, C)` matrix form, isotropy iff equal weights,
   positive semidefiniteness/definiteness, 4D vs 6D symmetric matrix gap, and antisymmetric transition
   tensor non-uniqueness.
-/

noncomputable section
namespace SSZ.BasicsFundament

open scoped BigOperators Matrix

/-! ## 1. Segmentquantisierung, innere/äußere Segmentierung und Energie-Frequenz-Kompatibilität -/

/-- D044 §3: Eine strukturelle Vierteldrehung (`π/2`) erzwingt genau `N₀ = 4` für eine Vollperiode `2π`. -/
theorem quarter_turn_reference_four (N₀ : ℝ) :
    N₀ * (Real.pi / 2) = 2 * Real.pi ↔ N₀ = 4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  constructor
  · intro h
    have h1 : (N₀ - 4) * Real.pi = 0 := by linarith
    rcases mul_eq_zero.mp h1 with hN | hP
    · linarith
    · exact (hpi hP).elim
  · intro h
    subst h
    ring

/-- Innere und äußere Segmentierungsrate `D = 1 / ((1 + Ξ_in)(1 + Ξ_out))`. -/
def clockRateInOut (Xi_in Xi_out : ℝ) : ℝ :=
  1 / ((1 + Xi_in) * (1 + Xi_out))

theorem clockRateInOut_pos_le_one {Xi_in Xi_out : ℝ} (hin : 0 ≤ Xi_in) (hout : 0 ≤ Xi_out) :
    0 < clockRateInOut Xi_in Xi_out ∧ clockRateInOut Xi_in Xi_out ≤ 1 := by
  unfold clockRateInOut
  have h1 : 1 ≤ 1 + Xi_in := by linarith
  have h2 : 1 ≤ 1 + Xi_out := by linarith
  have hprod : 1 ≤ (1 + Xi_in) * (1 + Xi_out) := by nlinarith
  have hpos : 0 < (1 + Xi_in) * (1 + Xi_out) := by linarith
  exact ⟨div_pos one_pos hpos, div_le_one_of_le₀ hprod (le_of_lt hpos)⟩

theorem clockRateInOut_eq_one_iff {Xi_in Xi_out : ℝ} (hin : 0 ≤ Xi_in) (hout : 0 ≤ Xi_out) :
    clockRateInOut Xi_in Xi_out = 1 ↔ Xi_in = 0 ∧ Xi_out = 0 := by
  unfold clockRateInOut
  have hpos : 0 < (1 + Xi_in) * (1 + Xi_out) := by nlinarith
  rw [div_eq_one_iff_eq (ne_of_gt hpos)]
  constructor
  · intro h
    have h1 : 1 ≤ 1 + Xi_in := by linarith
    have h2 : 1 ≤ 1 + Xi_out := by linarith
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨rfl, rfl⟩
    ring

/-- Eich-Mehrdeutigkeit bei bloß bekanntem Gesamtprodukt `D`: jede positive Skalierung `h > 0`
    erhält das Produkt `(h * s_in) * (s_out / h) = s_in * s_out`. -/
theorem inner_outer_gauge_non_uniqueness (s_in s_out h : ℝ) (hh : 0 < h) :
    1 / ((h * s_in) * (s_out / h)) = 1 / (s_in * s_out) := by
  have hh0 : h ≠ 0 := ne_of_gt hh
  field_simp [hh0]

/-- Energie-Frequenz-Kompatibilität: Ist `f_seg = (N / 4) * f₀` die bereits segmentierte Frequenz,
    dann gilt `h * f_seg = h * f₀ * (N / 4)`. Eine nochmalige Multiplikation mit `N / 4` (Doppelkorrektur)
    verfälscht das Ergebnis für jedes `N ≠ 4` mit `N > 0`, `h ≠ 0`, `f₀ ≠ 0`. -/
theorem energy_frequency_no_double_correction (h f₀ N : ℝ)
    (hh : h ≠ 0) (hf : f₀ ≠ 0) (hN_pos : 0 < N) (hN_ne : N ≠ 4) :
    let f_seg := (N / 4) * f₀
    h * f_seg = h * f₀ * (N / 4) ∧ h * f_seg * (N / 4) ≠ h * f₀ * (N / 4) := by
  dsimp only
  refine ⟨by ring, ?_⟩
  intro heq
  have h1 : h * f₀ * (N / 4) * (N / 4 - 1) = 0 := by linarith
  have hN4 : N / 4 ≠ 0 := div_ne_zero (ne_of_gt hN_pos) (by norm_num)
  have hsub : N / 4 - 1 ≠ 0 := by
    intro h0
    apply hN_ne
    linarith
  have hprod : h * f₀ * (N / 4) * (N / 4 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hh hf) hN4) hsub
  exact hprod h1

/-! ## 2. D036 / D044 Temporale Interferenz `F = (∑ fᵢ)²` vs. Modenenergie `N = ∑ fᵢ²` -/

/-- Exakte Kreuztermzerlegung für endliche Summen reeller Moden auf `Fin n`. -/
theorem coherent_vs_incoherent_real (n : ℕ) (f : Fin n → ℝ) :
    (∑ i : Fin n, f i) ^ 2 =
      (∑ i : Fin n, f i ^ 2) +
      2 * ∑ i : Fin n, ∑ j : Fin n, if i < j then f i * f j else 0 := by
  have hsq : (∑ i : Fin n, f i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, f i * f j := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
  rw [hsq]
  have hsplit : ∀ i j : Fin n,
      f i * f j = (if i = j then f i ^ 2 else 0) +
        (if i < j then f i * f j else 0) +
        (if j < i then f i * f j else 0) := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hne : i ≠ j := ne_of_lt hij
      have hnlt : ¬ j < i := not_lt_of_gt hij
      simp [hne, hij, hnlt]
    · simp [sq]
    · have hne : j ≠ i := ne_of_lt hji
      have hnlt : ¬ i < j := not_lt_of_gt hji
      simp [hne.symm, hji, hnlt]
  have hsum : (∑ i : Fin n, ∑ j : Fin n, f i * f j) =
      (∑ i : Fin n, ∑ j : Fin n, if i = j then f i ^ 2 else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if i < j then f i * f j else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j < i then f i * f j else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, if i = j then f i ^ 2 else 0) =
      ∑ i : Fin n, f i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  have hsym : (∑ i : Fin n, ∑ j : Fin n, if j < i then f i * f j else 0) =
      ∑ i : Fin n, ∑ j : Fin n, if i < j then f i * f j else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h, mul_comm]
  rw [hsum, hdiag, hsym]
  ring

theorem coherent_eq_incoherent_of_zero_cross (n : ℕ) (f : Fin n → ℝ)
    (hcross : (∑ i : Fin n, ∑ j : Fin n, if i < j then f i * f j else 0) = 0) :
    (∑ i : Fin n, f i) ^ 2 = ∑ i : Fin n, f i ^ 2 := by
  rw [coherent_vs_incoherent_real, hcross, mul_zero, add_zero]

/-- Explizite Gegenbeispiele gegen die Gleichsetzung von `F = (∑ fᵢ)²` und `N = ∑ fᵢ²`:
    destruktive Interferenz (`![1, -1]`: `F = 0 ≠ 2 = N`) und konstruktive (`![1, 1]`: `F = 4 ≠ 2 = N`). -/
theorem interference_counterexamples :
    let f_dest : Fin 2 → ℝ := ![1, -1]
    let f_const : Fin 2 → ℝ := ![1, 1]
    ((∑ i : Fin 2, f_dest i) ^ 2 = 0 ∧ (∑ i : Fin 2, f_dest i ^ 2) = 2) ∧
    ((∑ i : Fin 2, f_const i) ^ 2 = 4 ∧ (∑ i : Fin 2, f_const i ^ 2) = 2) := by
  dsimp only
  simp [Fin.sum_univ_two]
  norm_num

/-! ## 3. Tetraedrischer Segmenttensor `(S, A, B, C)`, Isotropie, Positivität, Dimensionslücke & `R` -/

/-- Normierte tetraedrische Richtungsvektoren `n_a` (`a : Fin 4`) in `ℝ³`. -/
def tetN (a : Fin 4) : Fin 3 → ℝ :=
  match a with
  | 0 => (1 / Real.sqrt 3) • ![1, 1, 1]
  | 1 => (1 / Real.sqrt 3) • ![1, -1, -1]
  | 2 => (1 / Real.sqrt 3) • ![-1, 1, -1]
  | 3 => (1 / Real.sqrt 3) • ![-1, -1, 1]

/-- Äußeres Produkt `u ⊗ v` als `3×3`-Matrix. -/
def outer3 (u v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => u i * v j

/-- Gewichteter tetraedrischer Segmenttensor `T(w) = ∑_{a=0}^3 w_a (n_a ⊗ n_a)`. -/
def weightedTetMat (w : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ a : Fin 4, w a • outer3 (tetN a) (tetN a)

/-- Explizite `(S, A, B, C)`-Matrixdarstellung von `T(w)`. -/
theorem weightedTetMat_explicit_SABC (w : Fin 4 → ℝ) :
    let S := w 0 + w 1 + w 2 + w 3
    let A := w 0 - w 1 - w 2 + w 3
    let B := w 0 - w 1 + w 2 - w 3
    let C := w 0 + w 1 - w 2 - w 3
    weightedTetMat w = (1 / 3 : ℝ) • ![![S, A, B], ![A, S, C], ![B, C, S]] := by
  have hsq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (3 : ℝ)⁻¹ := by
    have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    calc
      (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (Real.sqrt 3 * Real.sqrt 3)⁻¹ := by rw [mul_inv]
      _ = (3 : ℝ)⁻¹ := by rw [h3]
  ext i j
  simp only [weightedTetMat, outer3, tetN, Matrix.sum_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] <;>
    (try rw [hsq]) <;>
    ring

/-- Exaktes Isotropie-Kriterium: `T(w)` ist genau dann ein Vielfaches der Einheitsmatrix,
    wenn alle vier Segmentgewichte gleich sind (`w 0 = w 1 = w 2 = w 3`). -/
theorem weightedTetMat_isotropic_iff (w : Fin 4 → ℝ) :
    (∃ c : ℝ, weightedTetMat w = c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) ↔
      (w 0 = w 1 ∧ w 1 = w 2 ∧ w 2 = w 3) := by
  rw [weightedTetMat_explicit_SABC]
  constructor
  · rintro ⟨c, hc⟩
    have h01 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) hc
    have h02 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 2) hc
    have h12 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 2) hc
    simp at h01 h02 h12
    refine ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨h01, h12, h23⟩
    refine ⟨(4 / 3 : ℝ) * w 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h01, h12, h23] <;> ring

/-- Positive Semidefinitheit für nichtnegative Gewichte `0 ≤ w_a`. -/
theorem weightedTetMat_posSemidef (w : Fin 4 → ℝ) (hw : ∀ a : Fin 4, 0 ≤ w a)
    (v : Fin 3 → ℝ) :
    0 ≤ dotProduct v ((weightedTetMat w) *ᵥ v) := by
  have hid : dotProduct v ((weightedTetMat w) *ᵥ v) =
      ∑ a : Fin 4, w a * (dotProduct v (tetN a)) ^ 2 := by
    simp only [weightedTetMat, outer3, dotProduct, Matrix.mulVec, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  rw [hid]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hw a) (sq_nonneg _)

/-- Strikte positive Definitheit für strikt positive Gewichte `0 < w_a`. -/
theorem weightedTetMat_posDef (w : Fin 4 → ℝ) (hw : ∀ a : Fin 4, 0 < w a)
    {v : Fin 3 → ℝ} (hv : v ≠ 0) :
    0 < dotProduct v ((weightedTetMat w) *ᵥ v) := by
  have hge := weightedTetMat_posSemidef w (fun a => le_of_lt (hw a)) v
  have hid : dotProduct v ((weightedTetMat w) *ᵥ v) =
      ∑ a : Fin 4, w a * (dotProduct v (tetN a)) ^ 2 := by
    simp only [weightedTetMat, outer3, dotProduct, Matrix.mulVec, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Fin.sum_univ_three, Fin.sum_univ_four]
    ring
  rw [hid] at hge ⊢
  by_contra hle
  have hzero : (∑ a : Fin 4, w a * (dotProduct v (tetN a)) ^ 2) = 0 := le_antisymm (not_lt.mp hle) hge
  have hterm : ∀ a : Fin 4, w a * (dotProduct v (tetN a)) ^ 2 = 0 := by
    intro a
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => mul_nonneg (le_of_lt (hw b)) (sq_nonneg _))).mp
      hzero a (Finset.mem_univ a)
  have hdot : ∀ a : Fin 4, dotProduct v (tetN a) = 0 := by
    intro a
    have hwa := hterm a
    rcases mul_eq_zero.mp hwa with h0 | hsq
    · exact ((ne_of_gt (hw a)) h0).elim
    · exact sq_eq_zero_iff.mp hsq
  have h0 := hdot 0
  have h1 := hdot 1
  have h2 := hdot 2
  have h3 := hdot 3
  simp [dotProduct, tetN, Fin.sum_univ_three] at h0 h1 h2 h3
  have hv0 : v 0 = 0 := by
    have hmul : 2 * (Real.sqrt 3)⁻¹ * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hv1 : v 1 = 0 := by
    have hmul : 2 * (Real.sqrt 3)⁻¹ * v 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  have hv2 : v 2 = 0 := by
    have hmul : 2 * (Real.sqrt 3)⁻¹ * v 2 = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  apply hv
  ext i
  fin_cases i <;> assumption

/-- Dimensionslücke 4D vs 6D: Alle drei Diagonaleinträge von `T(w)` sind identisch (`S/3`),
    sodass eine allgemeine symmetrische `3×3`-Matrix wie `diag(1, 2, 3)` nicht darstellbar ist. -/
theorem weightedTetMat_diag_equal_and_gap :
    (∀ w : Fin 4 → ℝ, weightedTetMat w 0 0 = weightedTetMat w 1 1 ∧
      weightedTetMat w 1 1 = weightedTetMat w 2 2) ∧
    ¬ ∃ w : Fin 4 → ℝ, weightedTetMat w = Matrix.diagonal ![1, 2, 3] := by
  constructor
  · intro w
    rw [weightedTetMat_explicit_SABC]
    simp
  · rintro ⟨w, hw⟩
    have h00 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) hw
    have h11 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 1 1) hw
    rw [weightedTetMat_explicit_SABC] at h00 h11
    simp at h00 h11
    linarith

/-- Antisymmetrischer Übergangstensor `R(q) = ∑_{a<b} q_{ab} (n_a ⊗ n_b - n_b ⊗ n_a)`. -/
def antiTransitionMat (q : Fin 4 → Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    if a < b then q a b • (outer3 (tetN a) (tetN b) - outer3 (tetN b) (tetN a)) else 0

theorem antiTransitionMat_antisym_and_nonunique :
    (∀ q : Fin 4 → Fin 4 → ℝ, (antiTransitionMat q)ᵀ = -antiTransitionMat q ∧
      Matrix.trace (antiTransitionMat q) = 0) ∧
    ∃ q₁ q₂ : Fin 4 → Fin 4 → ℝ, q₁ ≠ q₂ ∧ antiTransitionMat q₁ = antiTransitionMat q₂ := by
  constructor
  · intro q
    have hT : (antiTransitionMat q)ᵀ = -antiTransitionMat q := by
      ext i j
      simp only [antiTransitionMat, Matrix.transpose_apply, Matrix.neg_apply, Matrix.sum_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> (simp [outer3]; try ring)
    have htr : Matrix.trace (antiTransitionMat q) = 0 := by
      have h1 : Matrix.trace (antiTransitionMat q) = Matrix.trace (antiTransitionMat q)ᵀ :=
        (Matrix.trace_transpose _).symm
      rw [hT, Matrix.trace_neg] at h1
      linarith
    exact ⟨hT, htr⟩
  · refine ⟨fun _ _ => 0,
      fun a b => if a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3) then 1 else 0, ?_, ?_⟩
    · intro h
      have h01 := congr_fun (congr_fun h 0) 1
      simp at h01
    · ext i j
      simp only [antiTransitionMat, outer3, tetN, Matrix.sum_apply, Fin.sum_univ_four]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul]

end SSZ.BasicsFundament

#print axioms SSZ.BasicsFundament.quarter_turn_reference_four
#print axioms SSZ.BasicsFundament.clockRateInOut_pos_le_one
#print axioms SSZ.BasicsFundament.clockRateInOut_eq_one_iff
#print axioms SSZ.BasicsFundament.inner_outer_gauge_non_uniqueness
#print axioms SSZ.BasicsFundament.energy_frequency_no_double_correction
#print axioms SSZ.BasicsFundament.coherent_vs_incoherent_real
#print axioms SSZ.BasicsFundament.coherent_eq_incoherent_of_zero_cross
#print axioms SSZ.BasicsFundament.interference_counterexamples
#print axioms SSZ.BasicsFundament.weightedTetMat_explicit_SABC
#print axioms SSZ.BasicsFundament.weightedTetMat_isotropic_iff
#print axioms SSZ.BasicsFundament.weightedTetMat_posSemidef
#print axioms SSZ.BasicsFundament.weightedTetMat_posDef
#print axioms SSZ.BasicsFundament.weightedTetMat_diag_equal_and_gap
#print axioms SSZ.BasicsFundament.antiTransitionMat_antisym_and_nonunique
