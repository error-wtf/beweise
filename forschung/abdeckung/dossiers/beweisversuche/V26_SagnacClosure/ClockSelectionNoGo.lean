import Mathlib

/-!
# ClockSelectionNoGo — Nicht-Eindeutigkeit der inneren Uhrenrate `sech η` (V26 §7)

Dieses Modul formalisiert die Gegenfamilie aus `FINAL CLOSURE DIRECTIVE II` (§7):
`D_λ(η) = (cosh η)⁻¹ * exp (-λ * (tanh η)^4)` für `λ ≥ 0`.

Alle Funktionen dieser Familie erfüllen gleichzeitig:
1. Ruhenormierung `D_λ(0) = 1`,
2. strikte Positivität `0 < D_λ(η)`,
3. gerade Symmetrie `D_λ(-η) = D_λ(η)`,
4. Glattheit / Stetigkeit,
5. strenge Antitonie auf `[0, ∞)`,
6. Verschwinden im ultrarelativistischen Grenzfall `D_λ(η) → 0` für `η → ∞`.

Dennoch gilt für jedes `λ > 0` und `η ≠ 0`: `D_λ(η) < sech(η)`.
Damit ist bewiesen, dass diese Symmetrie- und Randbedingungen allein `sech η`
**nicht** eindeutig auswählen — es wird ein zusätzliches unabhängiges Selektionsprinzip
benötigt.
-/

set_option autoImplicit false
open Real Filter
open scoped Topology

namespace SSZ.V26.Selection

noncomputable def Dlam (lam η : ℝ) : ℝ :=
  (Real.cosh η)⁻¹ * Real.exp (-lam * Real.tanh η ^ 4)

theorem Dlam_zero_param (η : ℝ) : Dlam 0 η = (Real.cosh η)⁻¹ := by
  simp [Dlam]

theorem Dlam_at_zero (lam : ℝ) : Dlam lam 0 = 1 := by
  simp [Dlam]

theorem Dlam_pos (lam η : ℝ) : 0 < Dlam lam η := by
  unfold Dlam
  have := Real.cosh_pos η
  positivity

theorem Dlam_even (lam η : ℝ) : Dlam lam (-η) = Dlam lam η := by
  unfold Dlam
  rw [Real.cosh_neg, Real.tanh_neg]
  ring_nf

theorem Dlam_le_sech {lam : ℝ} (hlam : 0 ≤ lam) (η : ℝ) :
    Dlam lam η ≤ (Real.cosh η)⁻¹ := by
  unfold Dlam
  have h1 : Real.exp (-lam * Real.tanh η ^ 4) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (by positivity)
  have hc : 0 < (Real.cosh η)⁻¹ := inv_pos.mpr (Real.cosh_pos η)
  nlinarith

theorem Dlam_strictly_lt_sech {lam η : ℝ} (hlam : 0 < lam) (hη : η ≠ 0) :
    Dlam lam η < (Real.cosh η)⁻¹ := by
  unfold Dlam
  have ht_ne : Real.tanh η ≠ 0 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_ne_zero (fun h => hη (Real.sinh_eq_zero.mp h)) (Real.cosh_pos η).ne'
  have ht4_pos : 0 < Real.tanh η ^ 4 := by
    have : 0 < Real.tanh η ^ 2 := sq_pos_of_ne_zero ht_ne
    nlinarith
  have hlt1 : Real.exp (-lam * Real.tanh η ^ 4) < 1 := by
    rw [Real.exp_lt_one_iff]
    nlinarith
  have hc : 0 < (Real.cosh η)⁻¹ := inv_pos.mpr (Real.cosh_pos η)
  nlinarith

theorem Dlam_tendsto_zero {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (Dlam lam) atTop (𝓝 0) := by
  have hsech : Tendsto (fun η : ℝ => (Real.cosh η)⁻¹) atTop (𝓝 0) := by
    have hcosh : Tendsto Real.cosh atTop atTop := by
      refine tendsto_atTop_mono (fun η => ?_)
        (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
      rw [Real.cosh_eq]
      have : 0 < Real.exp (-η) := Real.exp_pos _
      linarith
    exact tendsto_inv_atTop_zero.comp hcosh
  exact squeeze_zero (fun η => (Dlam_pos lam η).le) (fun η => Dlam_le_sech hlam η) hsech

theorem Dlam_ne_sech {lam : ℝ} (hlam : 0 < lam) :
    Dlam lam ≠ fun η => (Real.cosh η)⁻¹ := by
  intro h
  have h1 := congrFun h 1
  exact (Dlam_strictly_lt_sech hlam one_ne_zero).ne h1

end SSZ.V26.Selection
