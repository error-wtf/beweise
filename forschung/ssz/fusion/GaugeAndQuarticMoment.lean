import Mathlib

/-!
# SSZ-Fusion: Logarithmische Eichfreiheit und Tetraedrisches Viertes Moment (P5)

Dieses Modul formalisiert zwei zentrale fundamentale Strukturaussagen aus P5:
1. **Logarithmische Segmentierungskoordinaten und Eichfreiheit:**
   Für `ξ_in, ξ_out > -1` setzen wir `u = log(1 + ξ_in)`, `v = log(1 + ξ_out)`,
   `S = u + v` und `A = u - v`. Dann gilt `D = 1 / ((1 + ξ_in)(1 + ξ_out)) = exp(-S)`,
   die Eichtransformation `(u, v) ↦ (u + a, v - a)` lässt `D` invariant und verschiebt
   `A ↦ A + 2a`, sodass `A` aus `D` allein nicht identifizierbar ist.
2. **Richtungsabhängiges tetraedrisches viertes Moment:**
   Für die vier tetraedrischen Einheitsrichtungen `nₐ` und einen Vektor `k ∈ ℝ³` gilt
   $$M_4(k) = \frac{1}{4}\sum_{a=1}^4 (n_a \cdot k)^4 = \frac{1}{3}|k|^4 - \frac{2}{9}\sum_{i=1}^3 k_i^4.$$
   Für Einheitsvektoren (`|k|² = 1`) gilt exakt
   $$\frac{1}{9} \le M_4(k) \le \frac{7}{27},$$
   mit exakter Gleichheit bei den Achsenrichtungen `(1, 0, 0)` bzw. den Tetraederrichtungen `(1/√3, 1/√3, 1/√3)`.
-/

set_option autoImplicit false
noncomputable section

namespace SSZ.Fusion

/-! ### 1. Logarithmische Eichkoordinaten der Segmentierung -/

/-- Gemeinsame Uhrenrate `D = 1 / ((1 + ξ_in)(1 + ξ_out))`. -/
def clockRate (xiIn xiOut : ℝ) : ℝ :=
  1 / ((1 + xiIn) * (1 + xiOut))

/-- Logarithmische Koordinaten `u = log(1 + ξ_in)` und `v = log(1 + ξ_out)`. -/
def logSegCoord (xi : ℝ) : ℝ := Real.log (1 + xi)

/-- Beobachtbare Gesamtsumme `S = u + v`. -/
def segSum (xiIn xiOut : ℝ) : ℝ :=
  logSegCoord xiIn + logSegCoord xiOut

/-- Verborgene Differenzkoordinate `A = u - v`. -/
def segDiff (xiIn xiOut : ℝ) : ℝ :=
  logSegCoord xiIn - logSegCoord xiOut

/-- Exakte Exponentialdarstellung `D = exp(-S)` für `1 + ξ_in > 0`, `1 + ξ_out > 0`. -/
theorem clockRate_eq_exp_neg_segSum {xiIn xiOut : ℝ}
    (hIn : 0 < 1 + xiIn) (hOut : 0 < 1 + xiOut) :
    clockRate xiIn xiOut = Real.exp (-segSum xiIn xiOut) := by
  unfold clockRate segSum logSegCoord
  rw [Real.exp_neg, Real.exp_add, Real.exp_log hIn, Real.exp_log hOut, one_div]

/-- Eichtransformation `(u, v) ↦ (u + a, v - a)` auf den Parametern `(ξ_in, ξ_out)`. -/
def gaugeTransform (xiIn xiOut a : ℝ) : ℝ × ℝ :=
  (Real.exp (logSegCoord xiIn + a) - 1, Real.exp (logSegCoord xiOut - a) - 1)

theorem gaugeTransform_domain {xiIn xiOut : ℝ} (a : ℝ) :
    0 < 1 + (gaugeTransform xiIn xiOut a).1 ∧
    0 < 1 + (gaugeTransform xiIn xiOut a).2 := by
  unfold gaugeTransform
  refine ⟨?_, ?_⟩ <;> simp [Real.exp_pos]

/-- Die Eichtransformation lässt `S` und die beobachtbare Uhrenrate `D` exakt invariant,
während sie `A` um `2a` verschiebt. -/
theorem gaugeTransform_invariance {xiIn xiOut : ℝ}
    (hIn : 0 < 1 + xiIn) (hOut : 0 < 1 + xiOut) (a : ℝ) :
    let p := gaugeTransform xiIn xiOut a
    segSum p.1 p.2 = segSum xiIn xiOut ∧
    clockRate p.1 p.2 = clockRate xiIn xiOut ∧
    segDiff p.1 p.2 = segDiff xiIn xiOut + 2 * a := by
  have hp := gaugeTransform_domain (xiIn := xiIn) (xiOut := xiOut) a
  have hS : segSum (gaugeTransform xiIn xiOut a).1 (gaugeTransform xiIn xiOut a).2 =
      segSum xiIn xiOut := by
    unfold segSum logSegCoord gaugeTransform
    simp only [add_sub_cancel, Real.log_exp]
    dsimp [logSegCoord]
    ring
  have hD : clockRate (gaugeTransform xiIn xiOut a).1 (gaugeTransform xiIn xiOut a).2 =
      clockRate xiIn xiOut := by
    rw [clockRate_eq_exp_neg_segSum hp.1 hp.2, hS,
      ← clockRate_eq_exp_neg_segSum hIn hOut]
  have hA : segDiff (gaugeTransform xiIn xiOut a).1 (gaugeTransform xiIn xiOut a).2 =
      segDiff xiIn xiOut + 2 * a := by
    unfold segDiff logSegCoord gaugeTransform
    simp only [add_sub_cancel, Real.log_exp]
    dsimp [logSegCoord]
    ring
  exact ⟨hS, hD, hA⟩

/-- **Nicht-Identifizierbarkeit von `A` aus `D` allein:**
Zu jeder positiven Uhrenrate `D > 0` und jedem beliebigen `A ∈ ℝ` existiert ein zulässiges
Paar `(ξ_in, ξ_out)` mit `clockRate ξ_in ξ_out = D` und `segDiff ξ_in ξ_out = A`. -/
theorem segDiff_unidentifiable_from_clockRate {D : ℝ} (hD : 0 < D) (A : ℝ) :
    ∃ xiIn xiOut : ℝ,
      0 < 1 + xiIn ∧ 0 < 1 + xiOut ∧
      clockRate xiIn xiOut = D ∧ segDiff xiIn xiOut = A := by
  let S : ℝ := -Real.log D
  let u : ℝ := (S + A) / 2
  let v : ℝ := (S - A) / 2
  refine ⟨Real.exp u - 1, Real.exp v - 1, ?_, ?_, ?_, ?_⟩
  · simp [Real.exp_pos]
  · simp [Real.exp_pos]
  · have hIn : 0 < 1 + (Real.exp u - 1) := by simp [Real.exp_pos]
    have hOut : 0 < 1 + (Real.exp v - 1) := by simp [Real.exp_pos]
    rw [clockRate_eq_exp_neg_segSum hIn hOut]
    unfold segSum logSegCoord
    simp only [add_sub_cancel, Real.log_exp]
    have huv : -(u + v) = Real.log D := by dsimp [u, v, S]; ring
    rw [huv, Real.exp_log hD]
  · unfold segDiff logSegCoord
    simp only [add_sub_cancel, Real.log_exp]
    dsimp [u, v]; ring

/-! ### 2. Richtungsabhängiges tetraedrisches viertes Moment -/

/-- Die vier tetraedrischen Einheitsvektoren in `ℝ³`. -/
def tetDir (a : Fin 4) (i : Fin 3) : ℝ :=
  let s : ℝ := 1 / Real.sqrt 3
  match a, i with
  | ⟨0, _⟩, ⟨0, _⟩ => s
  | ⟨0, _⟩, ⟨1, _⟩ => s
  | ⟨0, _⟩, ⟨2, _⟩ => s
  | ⟨1, _⟩, ⟨0, _⟩ => s
  | ⟨1, _⟩, ⟨1, _⟩ => -s
  | ⟨1, _⟩, ⟨2, _⟩ => -s
  | ⟨2, _⟩, ⟨0, _⟩ => -s
  | ⟨2, _⟩, ⟨1, _⟩ => s
  | ⟨2, _⟩, ⟨2, _⟩ => -s
  | ⟨3, _⟩, ⟨0, _⟩ => -s
  | ⟨3, _⟩, ⟨1, _⟩ => -s
  | ⟨3, _⟩, ⟨2, _⟩ => s

/-- Das vierte Richtungs-Moment `M₄(k) = (1/4) ∑_{a=0}^3 (n_a · k)^4`. -/
def tetMoment4 (k : Fin 3 → ℝ) : ℝ :=
  (1 / 4 : ℝ) * ∑ a : Fin 4, (∑ i : Fin 3, tetDir a i * k i) ^ 4

/-- Exakte algebraische Formel:
`M₄(k) = |k|⁴ / 3 - (2 / 9) ∑ kᵢ⁴`. -/
theorem tetMoment4_explicit (k : Fin 3 → ℝ) :
    tetMoment4 k =
      (1 / 3 : ℝ) * (∑ i : Fin 3, k i ^ 2) ^ 2 - (2 / 9 : ℝ) * ∑ i : Fin 3, k i ^ 4 := by
  unfold tetMoment4
  rw [Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_three,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [tetDir]
  have hs4 : (1 / Real.sqrt 3) ^ 4 = (1 / 9 : ℝ) := by
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    calc
      (1 / Real.sqrt 3) ^ 4 = 1 / ((Real.sqrt 3) ^ 2) ^ 2 := by ring
      _ = 1 / 3 ^ 2 := by rw [h3]
      _ = 1 / 9 := by norm_num
  have h0 : (1 / Real.sqrt 3 * k 0 + 1 / Real.sqrt 3 * k 1 + 1 / Real.sqrt 3 * k 2) ^ 4 =
      (1 / Real.sqrt 3) ^ 4 * (k 0 + k 1 + k 2) ^ 4 := by ring
  have h1 : (1 / Real.sqrt 3 * k 0 + -(1 / Real.sqrt 3) * k 1 + -(1 / Real.sqrt 3) * k 2) ^ 4 =
      (1 / Real.sqrt 3) ^ 4 * (k 0 - k 1 - k 2) ^ 4 := by ring
  have h2 : (-(1 / Real.sqrt 3) * k 0 + 1 / Real.sqrt 3 * k 1 + -(1 / Real.sqrt 3) * k 2) ^ 4 =
      (1 / Real.sqrt 3) ^ 4 * (-k 0 + k 1 - k 2) ^ 4 := by ring
  have h3 : (-(1 / Real.sqrt 3) * k 0 + -(1 / Real.sqrt 3) * k 1 + 1 / Real.sqrt 3 * k 2) ^ 4 =
      (1 / Real.sqrt 3) ^ 4 * (-k 0 - k 1 + k 2) ^ 4 := by ring
  rw [h0, h1, h2, h3, hs4]
  ring

/-- Scharfe Schranken für Einheitsvektoren (`|k|² = 1`):
`1 / 9 ≤ M₄(k) ≤ 7 / 27`. -/
theorem tetMoment4_unit_bounds (k : Fin 3 → ℝ) (hk : ∑ i : Fin 3, k i ^ 2 = 1) :
    (1 / 9 : ℝ) ≤ tetMoment4 k ∧ tetMoment4 k ≤ (7 / 27 : ℝ) := by
  rw [tetMoment4_explicit, hk, one_pow, mul_one]
  rw [Fin.sum_univ_three] at hk ⊢
  have hupper : k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4 ≤ 1 := by
    have hsq : (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 2 = 1 := by rw [hk]; norm_num
    nlinarith [sq_nonneg (k 0), sq_nonneg (k 1), sq_nonneg (k 2)]
  have hlower : (1 / 3 : ℝ) ≤ k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4 := by
    have hcs : (k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2) ^ 2 ≤ 3 * (k 0 ^ 4 + k 1 ^ 4 + k 2 ^ 4) := by
      have h01 := sq_nonneg (k 0 ^ 2 - k 1 ^ 2)
      have h12 := sq_nonneg (k 1 ^ 2 - k 2 ^ 2)
      have h20 := sq_nonneg (k 2 ^ 2 - k 0 ^ 2)
      linarith
    rw [hk] at hcs
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Gleichheitsfall der unteren Schranke `M₄(e₀) = 1 / 9`. -/
theorem tetMoment4_axis_eq :
    tetMoment4 (fun i => if i = 0 then 1 else 0) = (1 / 9 : ℝ) := by
  rw [tetMoment4_explicit, Fin.sum_univ_three, Fin.sum_univ_three]
  norm_num

/-- Gleichheitsfall der oberen Schranke `M₄(n₀) = 7 / 27`. -/
theorem tetMoment4_tet_eq :
    tetMoment4 (tetDir 0) = (7 / 27 : ℝ) := by
  rw [tetMoment4_explicit, Fin.sum_univ_three, Fin.sum_univ_three]
  dsimp [tetDir]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : (1 / Real.sqrt 3) ^ 2 = (1 / 3 : ℝ) := by
    rw [div_pow, one_pow, h3]
  have hs4 : (1 / Real.sqrt 3) ^ 4 = (1 / 9 : ℝ) := by
    calc
      (1 / Real.sqrt 3) ^ 4 = ((1 / Real.sqrt 3) ^ 2) ^ 2 := by ring
      _ = (1 / 3 : ℝ) ^ 2 := by rw [hs2]
      _ = 1 / 9 := by norm_num
  rw [hs2, hs4]
  norm_num

end SSZ.Fusion

#print axioms SSZ.Fusion.clockRate_eq_exp_neg_segSum
#print axioms SSZ.Fusion.gaugeTransform_invariance
#print axioms SSZ.Fusion.segDiff_unidentifiable_from_clockRate
#print axioms SSZ.Fusion.tetMoment4_explicit
#print axioms SSZ.Fusion.tetMoment4_unit_bounds
#print axioms SSZ.Fusion.tetMoment4_axis_eq
#print axioms SSZ.Fusion.tetMoment4_tet_eq
