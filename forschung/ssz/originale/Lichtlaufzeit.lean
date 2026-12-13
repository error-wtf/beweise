import Mathlib

/-! D045, S. 2–3. Hier wird die Schwelle im angegebenen Energiemodell
berechnet. Das Modell liefert von sich aus keine Beobachtungsdaten. -/
noncomputable section

namespace SSZ.D045

def fallSpeed (G M r : ℝ) : ℝ := Real.sqrt (2 * G * M / r)

def gravityEnergy (G M m r : ℝ) : ℝ := m * fallSpeed G M r ^ 2

def threshold (G M m E r : ℝ) : Prop := E = gravityEnergy G M m r

def radius (G M m E : ℝ) : ℝ := 2 * G * M / (E / m)

theorem gravity_energy_eq {G M m r : ℝ} (hGM : 0 < G * M) (hr : 0 < r) :
    gravityEnergy G M m r = 2 * G * M * m / r := by
  have h : 0 < 2 * G * M := by rw [mul_assoc]; positivity
  unfold gravityEnergy fallSpeed
  rw [Real.sq_sqrt (div_pos h hr).le]
  ring

theorem radius_eq {G M m E : ℝ} :
    radius G M m E = 2 * G * M * m / E := by
  rw [radius, div_div_eq_mul_div]

/-- D045-C017, mit der Positivität von E als Folgerung. -/
theorem threshold_formula {G M m E r : ℝ} (hGM : 0 < G * M) (hm : 0 < m)
    (hr : 0 < r) (ht : threshold G M m E r) :
    0 < E ∧ r = 2 * G * M / (E / m) ∧ r = 2 * G * M * m / E := by
  have h : 0 < 2 * G * M := by rw [mul_assoc]; positivity
  have he := (show E = gravityEnergy G M m r from ht).trans (gravity_energy_eq hGM hr)
  have hp : 0 < E := he.symm ▸ div_pos (mul_pos h hm) hr
  have hsol : r = 2 * G * M * m / E := by
    rw [eq_div_iff hp.ne', mul_comm, ← eq_div_iff hr.ne']
    exact he
  exact ⟨hp, hsol.trans radius_eq.symm, hsol⟩

/-- D045-C017, beide Schreibweisen der Radiusgleichung. -/
theorem threshold_radius {G M m E r : ℝ} (hGM : 0 < G * M) (hm : 0 < m)
    (hr : 0 < r) (ht : threshold G M m E r) :
    r = 2 * G * M / (E / m) ∧ r = 2 * G * M * m / E :=
  (threshold_formula hGM hm hr ht).2

/-- Nichtvakuum und Eindeutigkeit im positiven Bereich. -/
theorem threshold_unique {G M m E : ℝ} (hGM : 0 < G * M) (hm : 0 < m)
    (he : 0 < E) : ∃! r : ℝ, 0 < r ∧ threshold G M m E r := by
  have h : 0 < 2 * G * M := by rw [mul_assoc]; positivity
  have hr : 0 < radius G M m E := div_pos h (div_pos he hm)
  refine ⟨radius G M m E, ⟨hr, ?_⟩, fun _ hy => (threshold_formula hGM hm hy.1 hy.2).2.1⟩
  rw [threshold, gravity_energy_eq hGM hr, eq_div_iff hr.ne', mul_comm,
    ← eq_div_iff he.ne', radius_eq]

theorem above_threshold_iff {G M m E r : ℝ} (hGM : 0 < G * M)
    (he : 0 < E) (hr : 0 < r) :
    gravityEnergy G M m r < E ↔ radius G M m E < r := by
  rw [gravity_energy_eq hGM hr, radius_eq, div_lt_iff₀ hr, div_lt_iff₀ he, mul_comm E r]

theorem fall_speed_decreases {G M a b : ℝ} (hGM : 0 < G * M)
    (ha : 0 < a) (hab : a < b) : fallSpeed G M b < fallSpeed G M a := by
  have h : 0 < 2 * G * M := by rw [mul_assoc]; positivity
  exact Real.sqrt_lt_sqrt (div_pos h (ha.trans hab)).le (div_lt_div_of_pos_left h ha hab)

/-- D045-C018 mit explizitem Proportionalitätsfaktor. -/
theorem radius_scale {G M m E v k : ℝ} (hm : 0 < m) (hk : E = k * m * v ^ 2) :
    radius G M m E = 2 * G * M / (k * v ^ 2) := by
  rw [radius, hk, mul_right_comm k m, mul_div_cancel_right₀ _ hm.ne']

theorem radius_scale_exact {G M m E v : ℝ} (hm : 0 < m) (hv : E = m * v ^ 2) :
    radius G M m E = 2 * G * M / v ^ 2 := by
  rw [radius, hv, mul_div_cancel_left₀ _ hm.ne']

theorem scale_coefficient_iff {G M m E v k : ℝ} (hGM : 0 < G * M)
    (hm : 0 < m) (hv : 0 < v) (hk : 0 < k) (he : E = k * m * v ^ 2) :
    radius G M m E = 2 * G * M / v ^ 2 ↔ k = 1 := by
  have h : 0 < 2 * G * M := by rw [mul_assoc]; positivity
  rw [radius_scale hm he, div_eq_div_iff (by positivity) (by positivity)]
  constructor
  · intro hEq
    apply mul_right_cancel₀ (show 2 * G * M * v ^ 2 ≠ 0 by positivity)
    linear_combination -hEq
  · intro hEq
    rw [hEq, one_mul]

theorem radius_energy_decreases {G M m a b : ℝ} (hGM : 0 < G * M)
    (hm : 0 < m) (ha : 0 < a) (hab : a < b) : radius G M m b < radius G M m a := by
  have h : 0 < 2 * G * M := by rw [mul_assoc]; positivity
  rw [radius_eq, radius_eq]
  exact div_lt_div_of_pos_left (mul_pos h hm) ha hab

theorem radius_speed_decreases {G M a b : ℝ} (hGM : 0 < G * M)
    (ha : 0 < a) (hab : a < b) : 2 * G * M / b ^ 2 < 2 * G * M / a ^ 2 := by
  have h : 0 < 2 * G * M := by rw [mul_assoc]; positivity
  exact div_lt_div_of_pos_left h (by positivity) (by nlinarith)

/-- Beliebig große Radien für hinreichend kleine positive Energie. -/
theorem radius_unbounded_at_zero {G M m : ℝ} (hGM : 0 < G * M) (hm : 0 < m)
    (R : ℝ) : ∃ δ > 0, ∀ E : ℝ, 0 < E → E < δ → R < radius G M m E := by
  have h : 0 < 2 * G * M := by rw [mul_assoc]; positivity
  have hp : 0 < |R| + 1 := by positivity
  refine ⟨2 * G * M * m / (|R| + 1), by positivity, ?_⟩
  intro E he heδ
  rw [radius_eq, lt_div_iff₀ he, mul_comm]
  exact (mul_lt_mul_of_pos_left ((le_abs_self R).trans_lt (by linarith)) he).trans
    ((lt_div_iff₀ hp).mp heδ)

/-- C013. Die Gleichungen auf S. 1–2 lassen sämtliche Kombinationen
von Gleichheit der Laufzeitanteile und strenger Energieordnung zu.
Die positiven Faktoren und die Geschwindigkeit sind fest vorgegeben. -/
theorem balance_independent {G M m r c v γGR γSR L : ℝ}
    (hGM : 0 < G * M) (hm : 0 < m) (hr : 0 < r)
    (hc : 0 < c) (hv : 0 < v) (hg : 0 < γGR) (hs : 0 < γSR) (hL : 0 < L)
    (greater balanced : Prop) :
    ∃ E τ t : ℝ, 0 < E ∧ 0 < τ ∧ 0 < t ∧
      c * t = γGR * L + γSR * v * τ ∧
      (E > gravityEnergy G M m r ↔ greater) ∧ (γSR * v * τ = γGR * L ↔ balanced) := by
  classical
  have h : 0 < 2 * G * M := by rw [mul_assoc]; positivity
  have hp : 0 < gravityEnergy G M m r := by rw [gravity_energy_eq hGM hr]; positivity
  let E := if greater then 2 * gravityEnergy G M m r else gravityEnergy G M m r
  let D := if balanced then γGR * L else 2 * (γGR * L)
  have hd : 0 < D := by unfold D; split <;> positivity
  let τ := D / (γSR * v)
  have hτ : 0 < τ := div_pos hd (mul_pos hs hv)
  have hsτ : γSR * v * τ = D := mul_div_cancel₀ _ (mul_pos hs hv).ne'
  refine ⟨E, τ, (γGR * L + γSR * v * τ) / c, ?_, hτ, by positivity,
    mul_div_cancel₀ _ hc.ne', ?_, ?_⟩
  · unfold E
    split <;> positivity
  · by_cases hb : greater
    · simp [E, hb, show gravityEnergy G M m r < 2 * gravityEnergy G M m r by linarith]
    · simp [E, hb]
  · rw [hsτ]
    by_cases hb : balanced
    · simp [D, hb]
    · have hne : 2 * (γGR * L) ≠ γGR * L := by linarith [mul_pos hg hL]
      simp [D, hb, hne]

/-- Zusatzannahme einer gemeinsamen positiven Umrechnung. Hier
entspricht gleiche Länge der Schwelle, striktes Überwiegen der strikten Ordnung. -/
theorem common_conversion {Egr Esr k γGR γSR L v τ : ℝ} (hk : 0 < k)
    (hgr : Egr = k * (γGR * L)) (hsr : Esr = k * (γSR * v * τ)) :
    (Esr = Egr ↔ γSR * v * τ = γGR * L) ∧
    (Esr > Egr ↔ γSR * v * τ > γGR * L) := by
  rw [hgr, hsr]
  exact ⟨mul_right_inj' hk.ne', mul_lt_mul_iff_right₀ hk⟩

end SSZ.D045
#print axioms SSZ.D045.gravity_energy_eq
#print axioms SSZ.D045.radius_eq
#print axioms SSZ.D045.threshold_formula
#print axioms SSZ.D045.threshold_radius
#print axioms SSZ.D045.threshold_unique
#print axioms SSZ.D045.above_threshold_iff
#print axioms SSZ.D045.fall_speed_decreases
#print axioms SSZ.D045.radius_scale
#print axioms SSZ.D045.radius_scale_exact
#print axioms SSZ.D045.scale_coefficient_iff
#print axioms SSZ.D045.radius_energy_decreases
#print axioms SSZ.D045.radius_speed_decreases
#print axioms SSZ.D045.radius_unbounded_at_zero
#print axioms SSZ.D045.balance_independent
#print axioms SSZ.D045.common_conversion
