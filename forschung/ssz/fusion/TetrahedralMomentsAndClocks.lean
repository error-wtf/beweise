import Mathlib

/-!
# SSZ-Fusion: Tetraedrische Momentenhierarchie, 14-Punkte-Quadratur und Uhren-Kovarianz

Eigenständiger Forschungszweig `SSZ-Fusion` (Carmens ursprünglicher SSZ-Kern bleibt unverändert).
Dieses Modul formalisiert die zentralen algebraischen Identitäten und No-Go-Resultate:

1. **Tetraedrische Momentenhierarchie (`F09`–`F12`, `F29`):**
   - `tet_first_moment_zero`: `∑_{a=1}^4 n_a = 0`.
   - `tet_second_moment_iso`: `(1/4) ∑_{a=1}^4 n_{a,i} n_{a,j} = (1/3) δ_{ij}`.
   - `tet_third_moment_nonzero`: `(1/4) ∑_{a=1}^4 n_{a,0} n_{a,1} n_{a,2} = 1 / (3√3) ≠ 0` (Gegenbeispiel).
   - `antipodal_third_moment_zero`: Antipodale Symmetrisierung `C = {±n_a}` tilgt alle ungeraden Momente (`x^i y^j z^k` mit `i+j+k` ungerade).
   - `tet_fourth_moment_defect`: `⟨x^4⟩_Tet = 1/9`, Abweichung zur Kugel `1/5 - 1/9 = 4/45`.
   - `lebedev14_fourth_moments`: Kombination aus 6 axialen (`α = 2/5`) und 8 kubischen (`1-α = 3/5`)
     Richtungen reproduziert exakt `⟨x^4⟩ = 1/5` und `⟨x^2 y^2⟩ = 1/15`.
   - `lebedev14_sixth_moment_defect`: `⟨x^6⟩_14 = 7/45`, Defekt zur Kugel `7/45 - 1/7 = 4/315`.
2. **Segmentierung, Kovarianz & No-Go-Resultate (`F04`, `F18`, `F24`, `F26`, `F33`, `F35`):**
   - `segmentation_log_additive`: `1 / ((1 + ξ_in)(1 + ξ_out)) = exp(-(log(1 + ξ_in) + log(1 + ξ_out)))`.
   - `torus_winding_clock_invariant`: `(D * ω₁) / (D * ω₂) = ω₁ / ω₂` für `D ≠ 0`.
   - `clock_covariance_identity`, `clock_constant_mean_invariant`, `inner_outer_covariance_split`.
   - `purity_energy_independence`: Zwei reine Zustände (`Tr(ρ₀²) = Tr(ρ₁²) = 1`) mit verschiedenen
     Energieerwartungswerten `E₀ ≠ E₁`.
-/

noncomputable section
namespace SSZ.Fusion

open scoped BigOperators

/-! ### 1. Tetraedrische Momentenhierarchie (`F09`–`F12`, `F29`) -/

/-- Die vier nicht-normierten tetraedrischen Richtungsvektoren in `ℝ³`. -/
def tetRaw (a : Fin 4) : Fin 3 → ℝ :=
  match a with
  | 0 => ![1, 1, 1]
  | 1 => ![1, -1, -1]
  | 2 => ![-1, 1, -1]
  | 3 => ![-1, -1, 1]

/-- Die vier normierten tetraedrischen Richtungsvektoren `n_a = (1/√3) tetRaw a`. -/
def tetVec (a : Fin 4) (i : Fin 3) : ℝ :=
  (1 / Real.sqrt 3) * tetRaw a i

/-- `F09a`: Das erste Moment der vier tetraedrischen Richtungen verschwindet: `∑_a n_{a,i} = 0`. -/
theorem tet_first_moment_zero (i : Fin 3) :
    (∑ a : Fin 4, tetVec a i) = 0 := by
  fin_cases i <;> simp [tetVec, tetRaw, Fin.sum_univ_four]

/-- `F09`: Isotropie zweiter Ordnung: `(1/4) ∑_a n_{a,i} n_{a,j} = (1/3) δ_{ij}`. -/
theorem tet_second_moment_iso (i j : Fin 3) :
    (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i * tetVec a j =
      if i = j then (1 / 3 : ℝ) else 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases i <;> fin_cases j <;>
    simp [tetVec, tetRaw, Fin.sum_univ_four] <;>
    · ring_nf
      try rw [inv_pow, hsq]
      norm_num

/-- `F10`: Gegenbeispiel zur Vollisotropie: Das gemischte dritte Moment
`(1/4) ∑_a n_{a,0} n_{a,1} n_{a,2} = 1 / (3√3) ≠ 0`. -/
theorem tet_third_moment_nonzero :
    (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a 0 * tetVec a 1 * tetVec a 2 =
      1 / (3 * Real.sqrt 3) ∧
      (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a 0 * tetVec a 1 * tetVec a 2 ≠ 0 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a 0 * tetVec a 1 * tetVec a 2 =
      1 / (3 * Real.sqrt 3) := by
    simp [tetVec, tetRaw, Fin.sum_univ_four]
    field_simp [hne]
    rw [hsq3]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  positivity

/-- `F11`: Antipodale Symmetrisierung `C = {±n_a}`: alle ungeraden Monomialmomente
`v ↦ v 0 ^ p * v 1 ^ q * v 2 ^ r` mit `Odd (p + q + r)` verschwinden. -/
theorem antipodal_odd_moments_zero {p q r : ℕ} (hodd : Odd (p + q + r)) :
    (1 / 8 : ℝ) * ∑ s : Bool, ∑ a : Fin 4,
      (if s then tetVec a 0 else -tetVec a 0) ^ p *
        (if s then tetVec a 1 else -tetVec a 1) ^ q *
        (if s then tetVec a 2 else -tetVec a 2) ^ r = 0 := by
  have hneg : ∀ a : Fin 4,
      (-tetVec a 0) ^ p * (-tetVec a 1) ^ q * (-tetVec a 2) ^ r =
        -(tetVec a 0 ^ p * tetVec a 1 ^ q * tetVec a 2 ^ r) := by
    intro a
    rw [neg_eq_neg_one_mul (tetVec a 0), neg_eq_neg_one_mul (tetVec a 1),
      neg_eq_neg_one_mul (tetVec a 2), mul_pow, mul_pow, mul_pow]
    have hpow : (-1 : ℝ) ^ p * (-1 : ℝ) ^ q * (-1 : ℝ) ^ r = (-1 : ℝ) ^ (p + q + r) := by
      rw [pow_add, pow_add]
    calc ((-1 : ℝ) ^ p * tetVec a 0 ^ p) * ((-1 : ℝ) ^ q * tetVec a 1 ^ q) *
          ((-1 : ℝ) ^ r * tetVec a 2 ^ r)
        = ((-1 : ℝ) ^ p * (-1 : ℝ) ^ q * (-1 : ℝ) ^ r) *
            (tetVec a 0 ^ p * tetVec a 1 ^ q * tetVec a 2 ^ r) := by ring
      _ = (-1 : ℝ) ^ (p + q + r) * (tetVec a 0 ^ p * tetVec a 1 ^ q * tetVec a 2 ^ r) := by
          rw [hpow]
      _ = -(tetVec a 0 ^ p * tetVec a 1 ^ q * tetVec a 2 ^ r) := by
          rw [hodd.neg_one_pow]; ring
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  have hsum : (∑ a : Fin 4, (-tetVec a 0) ^ p * (-tetVec a 1) ^ q * (-tetVec a 2) ^ r) =
      -(∑ a : Fin 4, tetVec a 0 ^ p * tetVec a 1 ^ q * tetVec a 2 ^ r) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => hneg a
  rw [hsum]
  ring

/-- Viertes diagonales Moment der Tetraederrichtungen `⟨x^4⟩_Tet = 1/9` und
Abweichung zur Kugel `1/5 - 1/9 = 4/45`. -/
theorem tet_fourth_moment_defect (i : Fin 3) :
    (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i ^ 4 = 1 / 9 ∧
      (1 / 5 : ℝ) - (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i ^ 4 = 4 / 45 := by
  have hsq : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 9 := by norm_num
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have heq : (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i ^ 4 = 1 / 9 := by
    fin_cases i <;>
      simp [tetVec, tetRaw, Fin.sum_univ_four] <;>
      · field_simp [hne]
        rw [hsq]
        norm_num
  exact ⟨heq, by rw [heq]; norm_num⟩

/-- Die sechs axialen Einheitsrichtungen `±e_0, ±e_1, ±e_2`. -/
def axialVec (s : Bool) (k : Fin 3) (i : Fin 3) : ℝ :=
  if i = k then (if s then 1 else -1) else 0

/-- `F12`: Gewichtete Kombination (`α = 2/5` axial, `3/5` kubisch) reproduziert die
isotropen vierten Momente `⟨x^4⟩ = 1/5` und `⟨x^2 y^2⟩ = 1/15` exakt. -/
theorem lebedev14_fourth_moments (i j : Fin 3) (hij : i ≠ j) :
    let m_ax4 := (1 / 6 : ℝ) * ∑ s : Bool, ∑ k : Fin 3, axialVec s k i ^ 4
    let m_cub4 := (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i ^ 4
    let m_ax22 := (1 / 6 : ℝ) * ∑ s : Bool, ∑ k : Fin 3, axialVec s k i ^ 2 * axialVec s k j ^ 2
    let m_cub22 := (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i ^ 2 * tetVec a j ^ 2
    (2 / 5 : ℝ) * m_ax4 + (3 / 5 : ℝ) * m_cub4 = 1 / 5 ∧
      (2 / 5 : ℝ) * m_ax22 + (3 / 5 : ℝ) * m_cub22 = 1 / 15 := by
  have hsq : Real.sqrt 3 ^ 4 = 9 := by
    calc Real.sqrt 3 ^ 4 = (Real.sqrt 3 ^ 2) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 9 := by norm_num
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hax4 : (1 / 6 : ℝ) * ∑ s : Bool, ∑ k : Fin 3, axialVec s k i ^ 4 = 1 / 3 := by
    fin_cases i <;> simp [axialVec] <;> norm_num
  have hcub4 : (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i ^ 4 = 1 / 9 :=
    (tet_fourth_moment_defect i).1
  have hax22 : (1 / 6 : ℝ) * ∑ s : Bool, ∑ k : Fin 3, axialVec s k i ^ 2 * axialVec s k j ^ 2 = 0 := by
    fin_cases i <;> fin_cases j <;> simp_all [axialVec]
  have hcub22 : (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i ^ 2 * tetVec a j ^ 2 = 1 / 9 := by
    fin_cases i <;> fin_cases j <;>
      simp_all [tetVec, tetRaw, Fin.sum_univ_four] <;>
      · field_simp
        norm_num
  constructor
  · rw [hax4, hcub4]; norm_num
  · rw [hax22, hcub22]; norm_num

/-- `F29`: Sechstes Moment der 14-Punkte-Quadratur ist `7/45`, Defekt zur Kugel `7/45 - 1/7 = 4/315`. -/
theorem lebedev14_sixth_moment_defect (i : Fin 3) :
    let m_ax6 := (1 / 6 : ℝ) * ∑ s : Bool, ∑ k : Fin 3, axialVec s k i ^ 6
    let m_cub6 := (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i ^ 6
    (2 / 5 : ℝ) * m_ax6 + (3 / 5 : ℝ) * m_cub6 = 7 / 45 ∧
      ((2 / 5 : ℝ) * m_ax6 + (3 / 5 : ℝ) * m_cub6) - 1 / 7 = 4 / 315 := by
  have hsq6 : Real.sqrt 3 ^ 6 = 27 := by
    calc Real.sqrt 3 ^ 6 = (Real.sqrt 3 ^ 2) ^ 3 := by ring
      _ = 3 ^ 3 := by rw [Real.sq_sqrt (by norm_num)]
      _ = 27 := by norm_num
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hax6 : (1 / 6 : ℝ) * ∑ s : Bool, ∑ k : Fin 3, axialVec s k i ^ 6 = 1 / 3 := by
    fin_cases i <;> simp [axialVec] <;> norm_num
  have hcub6 : (1 / 4 : ℝ) * ∑ a : Fin 4, tetVec a i ^ 6 = 1 / 27 := by
    fin_cases i <;>
      simp [tetVec, tetRaw, Fin.sum_univ_four] <;>
      · field_simp [hne]
        rw [hsq6]
        norm_num
  dsimp only
  rw [hax6, hcub6]
  constructor <;> norm_num

/-! ### 2. Segmentierungs-Kovarianz, Zeitreparametrisierung & No-Go-Sätze (`F04`, `F18`, `F24`, `F26`, `F33`, `F35`) -/

/-- `F04`: Logarithmische Additivität `D = 1 / ((1+ξ_in)(1+ξ_out)) = exp(-(log(1+ξ_in) + log(1+ξ_out)))`. -/
theorem segmentation_log_additive {ξ_in ξ_out : ℝ} (hin : -1 < ξ_in) (hout : -1 < ξ_out) :
    1 / ((1 + ξ_in) * (1 + ξ_out)) =
      Real.exp (-(Real.log (1 + ξ_in) + Real.log (1 + ξ_out))) := by
  have h1 : 0 < 1 + ξ_in := by linarith
  have h2 : 0 < 1 + ξ_out := by linarith
  rw [Real.exp_neg, Real.exp_add, Real.exp_log h1, Real.exp_log h2, one_div]

/-- `F18`: No-Go-Satz für Torus-Windungsverhältnis unter gemeinsamer Uhrenrate `D ≠ 0`. -/
theorem torus_winding_clock_invariant {D ω₁ ω₂ : ℝ} (hD : D ≠ 0) :
    (D * ω₁) / (D * ω₂) = ω₁ / ω₂ := by
  exact mul_div_mul_left ω₁ ω₂ hD

/-- `F24`: Exakte Kovarianzidentität für gewichtete endliche Erwartungswerte. -/
theorem clock_covariance_identity {ι : Type*} (s : Finset ι) (μ A W : ι → ℝ)
    (hμ : ∑ x ∈ s, μ x = 1) (hW : ∑ x ∈ s, μ x * W x ≠ 0) :
    (∑ x ∈ s, μ x * (A x * W x)) / (∑ x ∈ s, μ x * W x) - (∑ x ∈ s, μ x * A x) =
      ((∑ x ∈ s, μ x * (A x * W x)) - (∑ x ∈ s, μ x * A x) * (∑ x ∈ s, μ x * W x)) /
        (∑ x ∈ s, μ x * W x) := by
  have _ := hμ
  field_simp [hW]

/-- `F35`: Bei konstanter Uhrenrate `W = c ≠ 0` bleibt jeder normierte Mittelwert invariant. -/
theorem clock_constant_mean_invariant {ι : Type*} (s : Finset ι) (μ A : ι → ℝ) {c : ℝ}
    (hc : c ≠ 0) (hμ : ∑ x ∈ s, μ x = 1) :
    (∑ x ∈ s, μ x * (A x * c)) / (∑ x ∈ s, μ x * c) = ∑ x ∈ s, μ x * A x := by
  have h1 : (∑ x ∈ s, μ x * (A x * c)) = (∑ x ∈ s, μ x * A x) * c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => by ring
  have h2 : (∑ x ∈ s, μ x * c) = c := by
    rw [← Finset.sum_mul, hμ, one_mul]
  rw [h1, h2]
  exact mul_div_cancel_right₀ _ hc

/-- `F26`: Kovarianzzerlegung für Carmens Produktgewicht `W = (1 + ξ_in)(1 + ξ_out)`. -/
theorem inner_outer_covariance_split {ι : Type*} (s : Finset ι) (μ A ξ_in ξ_out : ι → ℝ)
    (hμ : ∑ x ∈ s, μ x = 1) :
    let W := fun x => (1 + ξ_in x) * (1 + ξ_out x)
    let cov := fun F G : ι → ℝ =>
      (∑ x ∈ s, μ x * (F x * G x)) - (∑ x ∈ s, μ x * F x) * (∑ x ∈ s, μ x * G x)
    cov A W = cov A ξ_in + cov A ξ_out + cov A (fun x => ξ_in x * ξ_out x) := by
  intro W cov
  have hW : ∀ x, W x = 1 + ξ_in x + ξ_out x + ξ_in x * ξ_out x := fun x => by dsimp [W]; ring
  have h1 : cov A (fun _ => 1) = 0 := by
    dsimp [cov]
    simp [hμ]
  dsimp [cov]
  simp_rw [hW]
  have hA1 : (∑ x ∈ s, μ x * (A x * (1 + ξ_in x + ξ_out x + ξ_in x * ξ_out x))) =
      (∑ x ∈ s, μ x * A x) + (∑ x ∈ s, μ x * (A x * ξ_in x)) +
      (∑ x ∈ s, μ x * (A x * ξ_out x)) + (∑ x ∈ s, μ x * (A x * (ξ_in x * ξ_out x))) := by
    have hpt : ∀ x, μ x * (A x * (1 + ξ_in x + ξ_out x + ξ_in x * ξ_out x)) =
        μ x * A x + μ x * (A x * ξ_in x) + μ x * (A x * ξ_out x) + μ x * (A x * (ξ_in x * ξ_out x)) :=
      fun x => by ring
    simp_rw [hpt, Finset.sum_add_distrib]
  have hW1 : (∑ x ∈ s, μ x * (1 + ξ_in x + ξ_out x + ξ_in x * ξ_out x)) =
      1 + (∑ x ∈ s, μ x * ξ_in x) + (∑ x ∈ s, μ x * ξ_out x) +
      (∑ x ∈ s, μ x * (ξ_in x * ξ_out x)) := by
    have hpt : ∀ x, μ x * (1 + ξ_in x + ξ_out x + ξ_in x * ξ_out x) =
        μ x + μ x * ξ_in x + μ x * ξ_out x + μ x * (ξ_in x * ξ_out x) :=
      fun x => by ring
    simp_rw [hpt, Finset.sum_add_distrib, hμ]
  rw [hA1, hW1]
  ring

/-- `F33`: No-Go-Satz — gleiche Reinheit `Tr(ρ²) = 1` impliziert nicht gleiche Energie `Tr(ρ H)`. -/
theorem purity_energy_independence {E₀ E₁ : ℝ} (hE : E₀ ≠ E₁) :
    let ρ₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let ρ₁ : Matrix (Fin 2) (Fin 2) ℝ := !![0, 0; 0, 1]
    let H  : Matrix (Fin 2) (Fin 2) ℝ := !![E₀, 0; 0, E₁]
    Matrix.trace (ρ₀ * ρ₀) = 1 ∧ Matrix.trace (ρ₁ * ρ₁) = 1 ∧
      Matrix.trace (ρ₀ * H) ≠ Matrix.trace (ρ₁ * H) := by
  intro ρ₀ ρ₁ H
  refine ⟨?_, ?_, ?_⟩
  · simp [ρ₀, Matrix.trace, Fin.sum_univ_two]
  · simp [ρ₁, Matrix.trace, Fin.sum_univ_two]
  · simp [ρ₀, ρ₁, H, Matrix.trace, Fin.sum_univ_two, hE]

end SSZ.Fusion

#print axioms SSZ.Fusion.tet_first_moment_zero
#print axioms SSZ.Fusion.tet_second_moment_iso
#print axioms SSZ.Fusion.tet_third_moment_nonzero
#print axioms SSZ.Fusion.antipodal_odd_moments_zero
#print axioms SSZ.Fusion.tet_fourth_moment_defect
#print axioms SSZ.Fusion.lebedev14_fourth_moments
#print axioms SSZ.Fusion.lebedev14_sixth_moment_defect
#print axioms SSZ.Fusion.segmentation_log_additive
#print axioms SSZ.Fusion.torus_winding_clock_invariant
#print axioms SSZ.Fusion.clock_covariance_identity
#print axioms SSZ.Fusion.clock_constant_mean_invariant
#print axioms SSZ.Fusion.inner_outer_covariance_split
#print axioms SSZ.Fusion.purity_energy_independence
