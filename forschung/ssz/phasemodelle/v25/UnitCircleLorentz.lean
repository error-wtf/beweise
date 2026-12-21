import Mathlib
import UnitCircleTransition

/-!
# Einheitskreis und Lorentz-Hyperbel, goldener Boost, Interpolationsfreiheit

Zweiter Teil des Übergangs von der goldenen Spirale zum Einheitskreis (V25, 18.12.2026). Ergänzt
`CarmenCore.V25.UnitCircle` um die formale Fassung der Abschnitte 6 und 7 des Berichts
`EINHEITSKREIS_UEBERGANG_20261218.md` (offene Verpflichtung OB-14).

* **Wick-Identitäten.** `cos(iη) = cosh η`, `sin(iη) = i·sinh η`. Der Einheitspunkt `(cos θ, sin θ)` geht unter
  `θ ↦ iη` in `(cosh η, i·sinh η)` über; aus `cos² + sin² = 1` wird `cosh² − sinh² = 1`. Kreis und Hyperbel sind
  damit dieselbe Konstruktion an zwei Stellen der complexen Ebene. Das ist Algebra, keine physikalische Gleichsetzung.
* **Operatoren.** Vierteldrehung `J`, Lichtkegelform `K` (in Lichtkegelkoordinaten `u·w`), Diagonalmatrix `P`:
  `J² = −1`, `K² = 1`, `P⁻¹JP = −iK`, `JᵀKJ = −K`. Die Hyperbelform wechselt unter der Drehung das Vorzeichen.
* **Boost.** Der Lorentz-Boost mit Rapidität `η` ist in Lichtkegelkoordinaten die reziproke Skalierung
  `(u, w) ↦ (e^η u, e^{−η} w)`. Für `e^η = φ` ist das die goldene Entfaltung pro Vierteldrehung; geschlossen:
  `cosh(ln φ) = √5/2`, `sinh(ln φ) = 1/2`, `tanh(ln φ) = 1/√5`. Auch das ist eine algebraische Identifikation.
  Ob die Entfaltung physikalisch ein Boost ist, bleibt die vorausgesetzte Brücke (CC-B04, UC-H2).
* **Interpolationsfreiheit.** Die Viertelphasenpunkte legen die Kurve nicht fest: `R(θ)·(1 + ε·sin 4θ)` stimmt in
  allen Viertelphasen mit der goldenen Spirale überein, weicht aber sonst ab (für `ε ≠ 0`). Die Geschwindigkeits-
  und Bogenlängen-Aussagen des Berichts (Abschnitt 7) sind dort symbolisch geprüft (E), hier nicht formalisiert.

Nicht behauptet: dass Kreis und Hyperbel physikalisch gleichwertig sind, dass die Entfaltung ein Boost ist, dass eine
bestimmte Interpolation ausgezeichnet ist. HERMES / ZCode, 18.12.2026.
-/

open Matrix Real
open scoped goldenRatio

set_option autoImplicit false

namespace CarmenCore.V25.UnitCircleLorentz

open CarmenCore.V25.UnitCircle

/-! ### Wick-Identitäten -/

/-- `cos(iη) = cosh η`. -/
theorem wick_cos (η : ℝ) : Complex.cos ((η : ℂ) * Complex.I) = (Real.cosh η : ℂ) := by
  rw [Complex.cos_mul_I]
  exact (Complex.ofReal_cosh η).symm

/-- `sin(iη) = i·sinh η`. -/
theorem wick_sin (η : ℝ) : Complex.sin ((η : ℂ) * Complex.I) = (Real.sinh η : ℂ) * Complex.I := by
  rw [Complex.sin_mul_I, Complex.ofReal_sinh]

/-- Kreis: `cos² + sin² = 1`. -/
theorem circle_unit (θ : ℝ) : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ

/-- Hyperbel: `cosh² − sinh² = 1`. -/
theorem hyperbola_unit (η : ℝ) : Real.cosh η ^ 2 - Real.sinh η ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq η

/-- Wick-Drehung des Kreispunkts: `(cos(iη), sin(iη)) = (cosh η, i·sinh η)` erfüllt die Kreisgleichung;
  das zweite Quadrat ist negativ, also `cosh² − sinh² = 1`. -/
theorem wick_circle_point (η : ℝ) :
    (Real.cosh η : ℂ) ^ 2 + ((Real.sinh η : ℂ) * Complex.I) ^ 2 = 1 := by
  rw [← wick_cos, ← wick_sin, Complex.cos_sq_add_sin_sq]

/-- Lichtkegelkoordinaten des Hyperbelpunkts: `cos(iη) − i·sin(iη) = cosh η + sinh η = e^η`. -/
theorem wick_sum_exp (η : ℝ) :
    Complex.cos ((η : ℂ) * Complex.I) - Complex.I * Complex.sin ((η : ℂ) * Complex.I) = (Real.exp η : ℂ) := by
  rw [wick_cos, wick_sin, mul_left_comm Complex.I ((Real.sinh η : ℂ)) Complex.I, Complex.I_mul_I,
    mul_neg_one, sub_neg_eq_add, ← Complex.ofReal_add, Real.cosh_add_sinh]

/-- Zweite Lichtkegelkoordinate: `cos(iη) + i·sin(iη) = cosh η − sinh η = e^{−η}`. -/
theorem wick_sum_exp_neg (η : ℝ) :
    Complex.cos ((η : ℂ) * Complex.I) + Complex.I * Complex.sin ((η : ℂ) * Complex.I) = (Real.exp (-η) : ℂ) := by
  rw [wick_cos, wick_sin, mul_left_comm Complex.I ((Real.sinh η : ℂ)) Complex.I, Complex.I_mul_I,
    mul_neg_one, ← sub_eq_add_neg, ← Complex.ofReal_sub, Real.cosh_sub_sinh]

/-! ### Operatoren `J`, `K`, `P` über `ℂ` -/

/-- Vierteldrehung (Phasenoperator). -/
noncomputable def Jc : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- Lichtkegelform `u·w`, in Koordinaten `(u, w)`: `vᵀKv = 2uw`. -/
noncomputable def Kc : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Drehung der Koordinatenachsen um `π/4` (mit Faktor `i`). -/
noncomputable def Pc : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, Complex.I]

/-- Inverses von `Pc`. -/
noncomputable def PcInv : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -Complex.I]

theorem Jc_sq : Jc * Jc = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jc, Matrix.mul_apply, Fin.sum_univ_two]

theorem Kc_sq : Kc * Kc = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Kc, Matrix.mul_apply, Fin.sum_univ_two]

theorem Kc_transpose : Kcᵀ = Kc := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Kc]

theorem PcInv_mul_Pc : PcInv * Pc = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [PcInv, Pc, Matrix.mul_apply, Fin.sum_univ_two]

/-- Konjugation: `P⁻¹ J P = −i·K`. Die Drehung wird unter der Drehung der Achsen um `π/4` (multipliziert mit `i`)
zur Lichtkegelform. Beide Seiten quadrieren zu `−1`. -/
theorem conjugate_J : PcInv * Jc * Pc = -(Complex.I : ℂ) • Kc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [PcInv, Jc, Pc, Kc, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]

/-- Die Hyperbelform wechselt unter der Vierteldrehung das Vorzeichen. -/
theorem form_flip : Jcᵀ * Kc * Jc = -Kc := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jc, Kc, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

/-- Lichtkegelform als Funktion: `q(v) = vᵀKv = 2uv`. -/
noncomputable def qL (v : Fin 2 → ℂ) : ℂ := v ⬝ᵥ (Kc *ᵥ v)

theorem qL_apply (u w : ℂ) : qL ![u, w] = 2 * u * w := by
  simp [qL, Kc, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Vorzeichenwechsel der Hyperbelform unter der Drehung. -/
theorem qL_flip (v : Fin 2 → ℂ) : qL (Jc *ᵥ v) = -qL v := by
  have hv : v = ![v 0, v 1] := by funext i; fin_cases i <;> rfl
  have hJ : Jc *ᵥ v = ![-(v 1), v 0] := by simp [Jc, dotProduct, Fin.sum_univ_two]
  rw [hJ, qL_apply, hv, qL_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Beide Anteile: Kreisform `u² + w²` und Hyperbelform `2uw` sind durch `P` verbunden:
  `Kc = (Pc⁻¹ Jc Pc) / (−i)`, und `Jc` erhält die Kreisform. -/
theorem Jc_keeps_circle_form : Jcᵀ * Jc = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Jc, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

/-! ### Boost als reziproke Skalierung (reell) -/

/-- Lorentz-Boost in der `(t, x)`-Ebene mit Rapidität `η`. -/
noncomputable def boostR (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cosh η, Real.sinh η; Real.sinh η, Real.cosh η]

/-- Lichtkegelkoordinaten `(u, w) = (t + x, t − x)`. -/
noncomputable def lightCone (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![v 0 + v 1, v 0 - v 1]

/-- In Lichtkegelkoordinaten ist der Boost die reziproke Skalierung `(u, w) ↦ (e^η u, e^{−η} w)`. -/
private theorem lightcone_entries (η a b : ℝ) :
    lightCone (boostR η *ᵥ ![a, b]) 0 = (Real.cosh η * a + Real.sinh η * b) + (Real.sinh η * a + Real.cosh η * b) ∧
      lightCone (boostR η *ᵥ ![a, b]) 1 = (Real.cosh η * a + Real.sinh η * b) - (Real.sinh η * a + Real.cosh η * b) := by
  have e00 : boostR η 0 0 = Real.cosh η := rfl
  have e01 : boostR η 0 1 = Real.sinh η := rfl
  have e10 : boostR η 1 0 = Real.sinh η := rfl
  have e11 : boostR η 1 1 = Real.cosh η := rfl
  simp only [lightCone, Matrix.mulVec, dotProduct, Fin.sum_univ_two, e00, e01, e10, e11, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact ⟨trivial, trivial⟩

/-- In Lichtkegelkoordinaten ist der Boost die reziproke Skalierung `(u, w) ↦ (e^η u, e^{−η} w)`, erste Komponente. -/
theorem boost_lightcone_u (η a b : ℝ) :
    lightCone (boostR η *ᵥ ![a, b]) 0 = Real.exp η * (a + b) := by
  have hu : ∀ x y : ℝ, Real.cosh η * x + Real.sinh η * y = (Real.exp η * (x + y) + Real.exp (-η) * (x - y)) / 2 := by
    intro x y
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [(lightcone_entries η a b).1, hu a b, add_comm (Real.sinh η * a) (Real.cosh η * b), hu b a]
  ring

/-- Zweite Komponente: `w ↦ e^{−η} w`. -/
theorem boost_lightcone_w (η a b : ℝ) :
    lightCone (boostR η *ᵥ ![a, b]) 1 = Real.exp (-η) * (a - b) := by
  have hu : ∀ x y : ℝ, Real.cosh η * x + Real.sinh η * y = (Real.exp η * (x + y) + Real.exp (-η) * (x - y)) / 2 := by
    intro x y
    rw [Real.cosh_eq, Real.sinh_eq]; ring
  rw [(lightcone_entries η a b).2, hu a b, add_comm (Real.sinh η * a) (Real.cosh η * b), hu b a]
  ring

/-! ### Goldener Boost -/

/-- `1/φ = φ − 1`. -/
theorem inv_goldenRatio : (1 : ℝ) / φ = φ - 1 := by
  unfold Real.goldenRatio
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by norm_num)]
  norm_num

/-- Rapidität der goldenen Entfaltung: `e^η = φ` heißt `cosh η = √5/2`. -/
theorem cosh_log_goldenRatio : Real.cosh (Real.log φ) = Real.sqrt 5 / 2 := by
  have e1 : Real.exp (Real.log φ) = φ := Real.exp_log Real.goldenRatio_pos
  have e2 : Real.exp (-Real.log φ) = φ - 1 := by rw [Real.exp_neg, e1, show ((φ:ℝ))⁻¹ = 1 / φ from by simp, inv_goldenRatio]
  rw [Real.cosh_eq, e1, e2]
  unfold Real.goldenRatio
  ring

theorem sinh_log_goldenRatio : Real.sinh (Real.log φ) = 1 / 2 := by
  have e1 : Real.exp (Real.log φ) = φ := Real.exp_log Real.goldenRatio_pos
  have e2 : Real.exp (-Real.log φ) = φ - 1 := by rw [Real.exp_neg, e1, show ((φ:ℝ))⁻¹ = 1 / φ from by simp, inv_goldenRatio]
  rw [Real.sinh_eq, e1, e2]
  unfold Real.goldenRatio
  ring

/-- Geschwindigkeit des goldenen Boosts in Einheiten von `c`: `1/√5`. -/
theorem tanh_log_goldenRatio : Real.tanh (Real.log φ) = 1 / Real.sqrt 5 := by
  rw [Real.tanh_eq_sinh_div_cosh, cosh_log_goldenRatio, sinh_log_goldenRatio]
  field_simp

/-- Der Boost mit Rapidität `ln φ` in Zahlen. -/
theorem boost_goldenRatio : boostR (Real.log φ) = !![√5 / 2, 1 / 2; 1 / 2, √5 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [boostR, cosh_log_goldenRatio, sinh_log_goldenRatio]

theorem Pc_inv : Pc⁻¹ = PcInv := Matrix.inv_eq_left_inv PcInv_mul_Pc

/-! ### Interpolationsfreiheit -/

/-- Gestörte Interpolation: `R(θ)·(1 + ε·sin 4θ)` statt `R(θ)`. -/
noncomputable def pert (R0 ε : ℝ) (θ : ℝ) : ℂ :=
  (R0 : ℂ) * Complex.exp ((θ : ℂ) * ((kGolden : ℂ) + Complex.I)) * ((1 + ε * Real.sin (4 * θ) : ℝ) : ℂ)

/-- In allen Viertelphasen stimmt die gestörte Interpolation mit der goldenen Spirale überein. -/
theorem pert_quarter_phases (R0 ε : ℝ) (n : ℤ) :
    pert R0 ε (↑n * (Real.pi / 2)) = goldenSpiral R0 (↑n * (Real.pi / 2)) := by
  unfold pert goldenSpiral
  have hsin : Real.sin (4 * (↑n * (Real.pi / 2))) = 0 := by
    have h : (4 : ℝ) * (↑n * (Real.pi / 2)) = (2 * n : ℤ) * Real.pi := by push_cast; ring
    rw [h, Real.sin_int_mul_pi]
  have h1 : ((1 + ε * (0 : ℝ) : ℝ) : ℂ) = 1 := by simp
  rw [hsin, h1, mul_one]

/-- An einer Zwischenstelle weicht sie ab (für `ε ≠ 0`). -/
theorem pert_ne (ε : ℝ) (hε : ε ≠ 0) : pert 1 ε (Real.pi / 8) ≠ goldenSpiral 1 (Real.pi / 8) := by
  unfold pert goldenSpiral
  have hsin : Real.sin (4 * (Real.pi / 8)) = 1 := by
    rw [show (4 : ℝ) * (Real.pi / 8) = Real.pi / 2 from by ring, Real.sin_pi_div_two]
  have hnz : Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * ((kGolden : ℂ) + Complex.I)) ≠ 0 :=
    Complex.exp_ne_zero _
  intro h
  rw [hsin] at h
  simp only [Complex.ofReal_one, one_mul, mul_one, Complex.ofReal_add] at h
  have h2 : Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * ((kGolden : ℂ) + Complex.I)) * (ε : ℂ) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp h2 with h0 | h0
  · exact hnz h0
  · exact hε (Complex.ofReal_eq_zero.mp h0)

end CarmenCore.V25.UnitCircleLorentz
