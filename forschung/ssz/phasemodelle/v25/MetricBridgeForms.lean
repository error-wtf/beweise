import Mathlib
import RelativePhaseMetric

/-!
# Formen, Tetraeder, reziproke Skalierung — exakte Bausteine der Metrikbrücke

Zugehörig zu `WORK/metric_bridge/METRIK_BRUECKE_20261218.md` (18.12.2026). Reine Algebra, keine Physik.

* **A. Invariante Formen in der Ebene.** Die einzige symmetrische Bilinearform, die unter der Vierteldrehung
  `J` invariant ist, ist ein Vielfaches der Kreisform `I`. Die einzige, die unter der reziproken Skalierung
  `(u, w) ↦ (λu, λ⁻¹w)` für ein festes `λ ≠ 0, ±1` invariant ist, ist ein Vielfaches der Lichtkegelform `K`.
  Beides zugleich nur für die Nullform. Eine einzige Skalierung genügt (`recip_invariant_one_is_lightcone`).
* **B. Tetraedrische Phasen.** Vier Phasen mit Gradienten `κ·t_a`, `t_a` die Ecken des regelmäßigen Tetraeders
  (unnormiert `±1`): Die Phasenmetrik `h^Φ` ist `(κ²)·I`, also isotrop.
* **C. Reziprok gegen Quadrat.** Für `D > 0` gilt `D⁻² = D²` genau für `D = 1`, und
  `D⁻² − D² = (1 − D⁴)·D⁻²`.

Nicht behauptet: dass eine dieser Formen eine Raumzeit-Metrik ist. HERMES / ZCode, 18.12.2026.
-/

open Matrix Real

set_option autoImplicit false

namespace CarmenCore.V25.MetricBridge

/-! ### A. Invariante Formen -/

/-- Vierteldrehung. -/
noncomputable def Jr : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

/-- Lichtkegelform `u·w`. -/
noncomputable def Kr : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Reziproke Skalierung `(u, w) ↦ (λu, λ⁻¹w)`. -/
noncomputable def recip (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![lam, lam⁻¹]

private theorem conjJ_entries (B : Matrix (Fin 2) (Fin 2) ℝ) :
    Jrᵀ * B * Jr = !![B 1 1, -(B 1 0); -(B 0 1), B 0 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jr, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

/-- Drehinvariante symmetrische Formen sind Vielfache der Kreisform. -/
theorem J_invariant_is_circle (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : Bᵀ = B)
    (hJ : Jrᵀ * B * Jr = B) : ∃ c : ℝ, B = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have e00 : B 1 1 = B 0 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) ((conjJ_entries B).symm.trans hJ)
    simpa using h
  have e01 : -(B 1 0) = B 0 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) ((conjJ_entries B).symm.trans hJ)
    simpa using h
  have hsymm : B 1 0 = B 0 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hB
    simpa using h
  have hq : B 0 1 = 0 := by linarith
  have hq10 : B 1 0 = 0 := by linarith
  refine ⟨B 0 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.smul_apply]
  · simp [Matrix.smul_apply,hq]
  · simp [Matrix.smul_apply,hq10]
  · simp [Matrix.smul_apply,e00]

private theorem recip_entries (B : Matrix (Fin 2) (Fin 2) ℝ) (lam : ℝ) :
    (recip lam)ᵀ * B * recip lam =
      !![lam * B 0 0 * lam, lam * B 0 1 * lam⁻¹; lam⁻¹ * B 1 0 * lam, lam⁻¹ * B 1 1 * lam⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recip, Matrix.mul_apply,Fin.sum_univ_two]

/-- Diagonalform mit verschwindenden Diagonaleinträgen, symmetrisch: Vielfaches der Lichtkegelform. -/
private theorem lightcone_of_diag_zero (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : Bᵀ = B)
    (hp : B 0 0 = 0) (hr : B 1 1 = 0) : ∃ c : ℝ, B = c • Kr := by
  have hsymm : B 1 0 = B 0 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) hB
    simpa using h
  refine ⟨B 0 1, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.smul_apply, Kr, hp]
  · simp [Matrix.smul_apply, Kr, mul_one]
  · simp [Matrix.smul_apply, Kr, mul_one, hsymm]
  · simp [Matrix.smul_apply, Kr, hr]

/-- Eine einzige reziproke Skalierung genügt: Ist `B` symmetrisch und invariant unter
`(u, w) ↦ (λu, λ⁻¹w)` für ein festes `λ ≠ 0, ±1`, so ist `B` ein Vielfaches der Lichtkegelform. -/
theorem recip_invariant_one_is_lightcone (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : Bᵀ = B)
    (lam : ℝ) (hl0 : lam ≠ 0) (hl1 : lam ≠ 1) (hlm : lam ≠ -1)
    (hS : (recip lam)ᵀ * B * recip lam = B) :
    ∃ c : ℝ, B = c • Kr := by
  have hp : B 0 0 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0)
      ((recip_entries B lam).symm.trans hS)
    have h' : lam * B 0 0 * lam = B 0 0 := by simpa using h
    have h2 : B 0 0 * (lam - 1) * (lam + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp h2 with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact h1
      · exact absurd (sub_eq_zero.mp h1) hl1
    · exact absurd (show lam = -1 by linarith) hlm
  have hr : B 1 1 = 0 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1)
      ((recip_entries B lam).symm.trans hS)
    have h' : lam⁻¹ * B 1 1 * lam⁻¹ = B 1 1 := by simpa using h
    have hm : B 1 1 * ((lam⁻¹) ^ 2 - 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hm with h0 | h0
    · exact h0
    · rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with h1 | h1
      · have h2 := congrArg (fun x : ℝ => lam * x) h1
        rw [mul_inv_cancel₀ hl0, mul_one] at h2
        exact absurd h2.symm hl1
      · have h2 := congrArg (fun x : ℝ => lam * x) h1
        rw [mul_inv_cancel₀ hl0] at h2
        exact absurd (show lam = -1 by nlinarith) hlm
  exact lightcone_of_diag_zero B hB hp hr

/-- Unter der reziproken Skalierung für alle `λ ≠ 0` invariante symmetrische Formen sind Vielfache der
Lichtkegelform (Folgerung: schon `λ = 2` erzwingt es). -/
theorem recip_invariant_is_lightcone (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : Bᵀ = B)
    (hS : ∀ lam : ℝ, lam ≠ 0 → (recip lam)ᵀ * B * recip lam = B) :
    ∃ c : ℝ, B = c • Kr :=
  recip_invariant_one_is_lightcone B hB 2 two_ne_zero (by norm_num) (by norm_num) (hS 2 two_ne_zero)

/-- Ausschluss mit einer einzigen Skalierung: Keine symmetrische Form ist zugleich drehinvariant und invariant
unter einer reziproken Skalierung mit `λ ≠ 0, ±1`, außer der Nullform. -/
theorem no_common_form_one (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : Bᵀ = B)
    (hJ : Jrᵀ * B * Jr = B) (lam : ℝ) (hl0 : lam ≠ 0) (hl1 : lam ≠ 1) (hlm : lam ≠ -1)
    (hS : (recip lam)ᵀ * B * recip lam = B) :
    B = 0 := by
  obtain ⟨c, hc⟩ := J_invariant_is_circle B hB hJ
  obtain ⟨d, hd⟩ := recip_invariant_one_is_lightcone B hB lam hl0 hl1 hlm hS
  have hc0 : c = 0 := by
    have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) (hd.symm.trans hc)
    simpa [Kr] using e.symm
  subst hc0
  rw [hc]
  simp

/-- Ausschluss: Keine symmetrische Form ist zugleich dreh- und skalierungsinvariant, außer der Nullform. -/
theorem no_common_form (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : Bᵀ = B)
    (hJ : Jrᵀ * B * Jr = B) (hS : ∀ lam : ℝ, lam ≠ 0 → (recip lam)ᵀ * B * recip lam = B) :
    B = 0 :=
  no_common_form_one B hB hJ 2 two_ne_zero (by norm_num) (by norm_num) (hS 2 two_ne_zero)

/-! ### B. Tetraedrische Phasen -/

/-- Ecken des regelmäßigen Tetraeders (unnormiert). -/
noncomputable def tetra : Fin 4 → (Fin 3 → ℝ) :=
  ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

theorem tetra_sum : ∑ a, tetra a = 0 := by
  funext i
  fin_cases i <;> simp [tetra, Fin.sum_univ_four]

theorem tetra_outer : (Matrix.of tetra)ᵀ * Matrix.of tetra = (4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, tetra,
      Fin.sum_univ_four] <;> ring

private theorem ones_mul (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : ∀ j, ∑ a, X a j = 0) :
    (Matrix.of fun _ _ : Fin 4 => (1 : ℝ)) * X = 0 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, one_mul, hX j, Matrix.zero_apply]

/-- Die gemeinsame Mode ist kein metrischer Freiheitsgrad: Für Gradienten mit verschwindender Summe wirkt
  der Projektor `P` als Identität. -/
theorem projP_of_sum_zero (X : Matrix (Fin 4) (Fin 3) ℝ) (hX : ∀ j, ∑ a, X a j = 0) : projP * X = X := by
  rw [projP_eq, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, ones_mul X hX]
  simp only [smul_zero, sub_zero]

/-- Tetraedrische Phasenkonfiguration: `h^Φ = κ²·I`. -/
theorem tetra_phaseMetric (κ : ℝ) :
    phaseMetricTensor (fun a => (κ : ℝ) • tetra a) = (κ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [phaseMetricTensor_projector]
  have hg : Matrix.of (fun a i => ((κ : ℝ) • tetra a) i) = κ • Matrix.of tetra := by
    ext a i
    simp [Matrix.smul_apply]
  rw [hg]
  have hX : ∀ j, ∑ a, (κ • Matrix.of tetra) a j = 0 := by
    intro j
    simp only [Matrix.smul_apply, ← Finset.smul_sum, Matrix.of_apply, ← Finset.sum_apply, tetra_sum, Pi.zero_apply,
      smul_zero]
  rw [Matrix.mul_assoc, projP_of_sum_zero _ hX, transpose_smul, Matrix.smul_mul, Matrix.mul_smul]
  simp only [Matrix.smul_mul]
  calc (1 / 4 : ℝ) • κ • (κ • ((Matrix.of tetra)ᵀ * Matrix.of tetra))
      = (1 / 4 : ℝ) • κ • (κ • ((4 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ))) := by rw [tetra_outer]
    _ = (κ ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
        simp only [smul_smul]
        congr 1
        ring

/-! ### C. Reziprok gegen Quadrat -/

theorem recip_eq_square_iff (D : ℝ) (hD : 0 < D) : D⁻¹ ^ 2 = D ^ 2 ↔ D = 1 := by
  constructor
  · intro h
    have h4 : D ^ 4 = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, mul_comm]
      nth_rewrite 1 [← h]
      rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt hD), one_pow]
    have hprod : (D ^ 2 - 1) * (D ^ 2 + 1) = 0 := by
      nlinarith [h4]
    rcases mul_eq_zero.mp hprod with h0 | h0
    · nlinarith [sq_eq_one_iff.mp (sub_eq_zero.mp h0)]
    · nlinarith
  · rintro rfl
    simp

theorem recip_minus_square (D : ℝ) (hD : D ≠ 0) : D⁻¹ ^ 2 - D ^ 2 = (1 - D ^ 4) * D⁻¹ ^ 2 := by
  rw [pow_two, pow_two]
  field_simp

end CarmenCore.V25.MetricBridge
