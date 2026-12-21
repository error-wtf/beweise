import Mathlib

/-!
# DiscreteSagnacTicks — Diskrete ganzzahlige Sagnac-Ticks und endliche Raster

Dieses Modul formalisiert die diskrete Sagnac-Kinematik aus positiven ganzzahligen
Tick-Anzahlen `n₊, n₋ : ℕ` (`0 < n₊`, `0 < n₋`) und einer positiven Zeiteinheit `τ : ℝ`:

- `t₊ = n₊ · τ`, `t₋ = n₋ · τ`.
- Exakte Ausdrücke für `β`, `D` und `γ` und deren Unabhängigkeit von `τ`.
- Exakte Einheitskreisidentität `β² + D² = 1`.
- Kanonische Kürzung durch `g = gcd(n₊, n₋)`.
- Endliches Segmentbudget `N = n₊ + n₋ ≥ 2`: genau `N - 1` Geschwindigkeitsstufen,
  konstante Schrittweite `2 / N`, Maximum `β = 1 - 2 / N`, Ruhezustand `β = 0` genau für gerades `N`.
- Dichtheit der rationalen Tick-Geschwindigkeiten in `(-1, 1)`.
-/

set_option autoImplicit false

namespace SSZ.V27

/-- Geschwindigkeitsparameter `β` aus zwei positiven reellen Laufzeiten. -/
noncomputable def tickBeta (nPlus nMinus : ℕ) : ℝ :=
  ((nPlus : ℝ) - (nMinus : ℝ)) / ((nPlus : ℝ) + (nMinus : ℝ))

/-- Einheitskreisfaktor `D` aus zwei positiven Tick-Anzahlen. -/
noncomputable def tickD (nPlus nMinus : ℕ) : ℝ :=
  2 * Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ)) / ((nPlus : ℝ) + (nMinus : ℝ))

/-- Lorentzfaktor `γ = 1 / D` aus zwei positiven Tick-Anzahlen. -/
noncomputable def tickGamma (nPlus nMinus : ℕ) : ℝ :=
  ((nPlus : ℝ) + (nMinus : ℝ)) / (2 * Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ)))

private lemma add_pos_cast {a b : ℕ} (ha : 0 < a) :
    (0 : ℝ) < (a : ℝ) + (b : ℝ) := by
  exact_mod_cast Nat.add_pos_left ha b

private lemma mul_pos_cast {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    (0 : ℝ) < (a : ℝ) * (b : ℝ) := by
  exact_mod_cast Nat.mul_pos ha hb

/-- Unabhängigkeit von `β` von der absoluten Tick-Zeiteinheit `τ > 0`. -/
theorem tickBeta_indep_tau {τ : ℝ} (hτ : 0 < τ) (nPlus nMinus : ℕ) :
    (((nPlus : ℝ) * τ) - ((nMinus : ℝ) * τ)) /
      (((nPlus : ℝ) * τ) + ((nMinus : ℝ) * τ)) = tickBeta nPlus nMinus := by
  unfold tickBeta
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have h1 : (nPlus : ℝ) * τ - (nMinus : ℝ) * τ = ((nPlus : ℝ) - (nMinus : ℝ)) * τ := by ring
  have h2 : (nPlus : ℝ) * τ + (nMinus : ℝ) * τ = ((nPlus : ℝ) + (nMinus : ℝ)) * τ := by ring
  rw [h1, h2, mul_div_mul_right _ _ hτ_ne]

/-- Unabhängigkeit von `D` von der absoluten Tick-Zeiteinheit `τ > 0`. -/
theorem tickD_indep_tau {τ : ℝ} (hτ : 0 < τ) (nPlus nMinus : ℕ) :
    2 * Real.sqrt (((nPlus : ℝ) * τ) * ((nMinus : ℝ) * τ)) /
      (((nPlus : ℝ) * τ) + ((nMinus : ℝ) * τ)) = tickD nPlus nMinus := by
  unfold tickD
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hsqrt : Real.sqrt (((nPlus : ℝ) * τ) * ((nMinus : ℝ) * τ)) =
      Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ)) * τ := by
    have : ((nPlus : ℝ) * τ) * ((nMinus : ℝ) * τ) = ((nPlus : ℝ) * (nMinus : ℝ)) * τ ^ 2 := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hτ)]
  have hnum : 2 * Real.sqrt (((nPlus : ℝ) * τ) * ((nMinus : ℝ) * τ)) =
      (2 * Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ))) * τ := by rw [hsqrt]; ring
  have hden : (nPlus : ℝ) * τ + (nMinus : ℝ) * τ = ((nPlus : ℝ) + (nMinus : ℝ)) * τ := by ring
  rw [hnum, hden, mul_div_mul_right _ _ hτ_ne]

/-- Unabhängigkeit von `γ` von der absoluten Tick-Zeiteinheit `τ > 0`. -/
theorem tickGamma_indep_tau {τ : ℝ} (hτ : 0 < τ) (nPlus nMinus : ℕ) :
    (((nPlus : ℝ) * τ) + ((nMinus : ℝ) * τ)) /
      (2 * Real.sqrt (((nPlus : ℝ) * τ) * ((nMinus : ℝ) * τ))) = tickGamma nPlus nMinus := by
  unfold tickGamma
  have hτ_ne : τ ≠ 0 := ne_of_gt hτ
  have hsqrt : Real.sqrt (((nPlus : ℝ) * τ) * ((nMinus : ℝ) * τ)) =
      Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ)) * τ := by
    have : ((nPlus : ℝ) * τ) * ((nMinus : ℝ) * τ) = ((nPlus : ℝ) * (nMinus : ℝ)) * τ ^ 2 := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hτ)]
  have hnum : (nPlus : ℝ) * τ + (nMinus : ℝ) * τ = ((nPlus : ℝ) + (nMinus : ℝ)) * τ := by ring
  have hden : 2 * Real.sqrt (((nPlus : ℝ) * τ) * ((nMinus : ℝ) * τ)) =
      (2 * Real.sqrt ((nPlus : ℝ) * (nMinus : ℝ))) * τ := by rw [hsqrt]; ring
  rw [hnum, hden, mul_div_mul_right _ _ hτ_ne]

/-- Exakte Einheitskreisidentität `β² + D² = 1` für positive Tick-Anzahlen. -/
theorem tick_unit_circle {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tickBeta a b ^ 2 + tickD a b ^ 2 = 1 := by
  unfold tickBeta tickD
  have hsum : (0 : ℝ) < (a : ℝ) + (b : ℝ) := add_pos_cast ha
  have hprod : (0 : ℝ) ≤ (a : ℝ) * (b : ℝ) := le_of_lt (mul_pos_cast ha hb)
  have hsq : Real.sqrt ((a : ℝ) * (b : ℝ)) ^ 2 = (a : ℝ) * (b : ℝ) := Real.sq_sqrt hprod
  field_simp [ne_of_gt hsum]
  nlinarith [hsq]

/-- Strikte Schranke `|β| < 1` für positive Tick-Anzahlen. -/
theorem abs_tickBeta_lt_one {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    |tickBeta a b| < 1 := by
  unfold tickBeta
  have hsum : (0 : ℝ) < (a : ℝ) + (b : ℝ) := add_pos_cast ha
  have ha' : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hb' : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [abs_div, abs_of_pos hsum, div_lt_one hsum, abs_lt]
  constructor <;> linarith

/-- Reziprozität: `D · γ = 1`. -/
theorem tickD_mul_tickGamma {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    tickD a b * tickGamma a b = 1 := by
  unfold tickD tickGamma
  have hsum : (0 : ℝ) < (a : ℝ) + (b : ℝ) := add_pos_cast ha
  have hsqrt : (0 : ℝ) < Real.sqrt ((a : ℝ) * (b : ℝ)) :=
    Real.sqrt_pos.mpr (mul_pos_cast ha hb)
  field_simp [ne_of_gt hsum, ne_of_gt hsqrt]

/-- Gemeinsames Kürzen durch `g > 0` lässt `β` invariant. -/
theorem tickBeta_div_factor {a b g : ℕ} (hg : 0 < g) (hga : g ∣ a) (hgb : g ∣ b) :
    tickBeta (a / g) (b / g) = tickBeta a b := by
  unfold tickBeta
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hg
  have ha : (a : ℝ) = (g : ℝ) * ((a / g : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hga).symm
  have hb : (b : ℝ) = (g : ℝ) * ((b / g : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgb).symm
  rw [ha, hb]
  have h1 : (g : ℝ) * ((a / g : ℕ) : ℝ) - (g : ℝ) * ((b / g : ℕ) : ℝ) =
      (g : ℝ) * (((a / g : ℕ) : ℝ) - ((b / g : ℕ) : ℝ)) := by ring
  have h2 : (g : ℝ) * ((a / g : ℕ) : ℝ) + (g : ℝ) * ((b / g : ℕ) : ℝ) =
      (g : ℝ) * (((a / g : ℕ) : ℝ) + ((b / g : ℕ) : ℝ)) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hgR]

/-- Gemeinsames Kürzen durch `g > 0` lässt `D` invariant. -/
theorem tickD_div_factor {a b g : ℕ} (hg : 0 < g) (hga : g ∣ a) (hgb : g ∣ b) :
    tickD (a / g) (b / g) = tickD a b := by
  unfold tickD
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg
  have hgR : (g : ℝ) ≠ 0 := ne_of_gt hg_pos
  have ha : (a : ℝ) = (g : ℝ) * ((a / g : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hga).symm
  have hb : (b : ℝ) = (g : ℝ) * ((b / g : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hgb).symm
  rw [ha, hb]
  have hsqrt : Real.sqrt (((g : ℝ) * ((a / g : ℕ) : ℝ)) * ((g : ℝ) * ((b / g : ℕ) : ℝ))) =
      (g : ℝ) * Real.sqrt (((a / g : ℕ) : ℝ) * ((b / g : ℕ) : ℝ)) := by
    have : ((g : ℝ) * ((a / g : ℕ) : ℝ)) * ((g : ℝ) * ((b / g : ℕ) : ℝ)) =
        (g : ℝ) ^ 2 * (((a / g : ℕ) : ℝ) * ((b / g : ℕ) : ℝ)) := by ring
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hg_pos)]
  rw [hsqrt]
  have h1 : 2 * ((g : ℝ) * Real.sqrt (((a / g : ℕ) : ℝ) * ((b / g : ℕ) : ℝ))) =
      (g : ℝ) * (2 * Real.sqrt (((a / g : ℕ) : ℝ) * ((b / g : ℕ) : ℝ))) := by ring
  have h2 : (g : ℝ) * ((a / g : ℕ) : ℝ) + (g : ℝ) * ((b / g : ℕ) : ℝ) =
      (g : ℝ) * (((a / g : ℕ) : ℝ) + ((b / g : ℕ) : ℝ)) := by ring
  rw [h1, h2, mul_div_mul_left _ _ hgR]

/-- Kanonische `gcd`-Kürzung erhält `β` und erzeugt teilerfremde Tick-Zahlen. -/
theorem canonical_gcd_reduction {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    let g := Nat.gcd a b
    0 < a / g ∧ 0 < b / g ∧ Nat.Coprime (a / g) (b / g) ∧
      tickBeta (a / g) (b / g) = tickBeta a b ∧
      tickD (a / g) (b / g) = tickD a b := by
  have hg : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b ha
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b)) hg
  · exact Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)) hg
  · exact Nat.coprime_div_gcd_div_gcd hg
  · exact tickBeta_div_factor hg (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)
  · exact tickD_div_factor hg (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_right a b)

/-- Anzahl der positiven Stufen bei festem Segmentbudget `N = n₊ + n₋ ≥ 2`: genau `N - 1`. -/
theorem fixed_budget_level_count {N : ℕ} (hN : 2 ≤ N) :
    (Finset.Icc 1 (N - 1)).card = N - 1 := by
  rw [Nat.card_Icc]
  omega

/-- Konstante Schrittweite `2 / N` zwischen benachbarten Stufen bei festem Budget `N`. -/
theorem fixed_budget_step {N k : ℕ} (hk : k + 1 < N) :
    tickBeta (k + 1) (N - (k + 1)) - tickBeta k (N - k) = 2 / (N : ℝ) := by
  unfold tickBeta
  have h1 : (k + 1 : ℕ) + (N - (k + 1)) = N := by omega
  have h2 : k + (N - k) = N := by omega
  have h1R : ((k + 1 : ℕ) : ℝ) + ((N - (k + 1) : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h1
  have h2R : (k : ℝ) + ((N - k : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast h2
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  rw [h1R, h2R]
  have hsub1 : ((k + 1 : ℕ) : ℝ) - ((N - (k + 1) : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) - (N : ℝ) := by
    linarith [h1R]
  have hsub2 : (k : ℝ) - ((N - k : ℕ) : ℝ) = 2 * (k : ℝ) - (N : ℝ) := by
    linarith [h2R]
  rw [hsub1, hsub2]
  push_cast
  field_simp [ne_of_gt hNpos]
  ring

/-- Maximale Geschwindigkeit bei festem Budget `N ≥ 2`: `β_max = 1 - 2 / N`. -/
theorem fixed_budget_max_beta {N : ℕ} (hN : 2 ≤ N) :
    tickBeta (N - 1) 1 = 1 - 2 / (N : ℝ) := by
  unfold tickBeta
  have hsum : (N - 1 : ℕ) + 1 = N := by omega
  have hsumR : ((N - 1 : ℕ) : ℝ) + (1 : ℝ) = (N : ℝ) := by exact_mod_cast hsum
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hsub : ((N - 1 : ℕ) : ℝ) - (1 : ℝ) = (N : ℝ) - 2 := by linarith [hsumR]
  push_cast
  rw [hsumR, hsub]
  field_simp [ne_of_gt hNpos]

/-- Der Ruhezustand `β = 0` liegt genau dann im Budgetraster `N ≥ 2`, wenn `N` gerade ist. -/
theorem fixed_budget_rest_iff_even {N : ℕ} (hN : 2 ≤ N) :
    (∃ k : ℕ, 1 ≤ k ∧ k ≤ N - 1 ∧ tickBeta k (N - k) = 0) ↔ Even N := by
  constructor
  · rintro ⟨k, hk1, hk2, hzero⟩
    unfold tickBeta at hzero
    have hsum : (0 : ℝ) < (k : ℝ) + ((N - k : ℕ) : ℝ) := by
      have : k + (N - k) = N := by omega
      have : (k : ℝ) + ((N - k : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast this
      rw [this]; exact_mod_cast (by omega : 0 < N)
    have heqR : (k : ℝ) = ((N - k : ℕ) : ℝ) := by
      have := (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hsum)
      linarith
    have heq : k = N - k := by exact_mod_cast heqR
    refine ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    refine ⟨k, by omega, by omega, ?_⟩
    unfold tickBeta
    have hsub : N - k = k := by omega
    rw [hsub]
    simp

/-- Dichtheit der rationalen Tick-Geschwindigkeiten in `(-1, 1)`. -/
theorem tickBeta_dense_in_open_unit_interval {x ε : ℝ} (hx : |x| < 1) (hε : 0 < ε) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ |tickBeta a b - x| < ε := by
  have hx1 : -1 < x := (abs_lt.mp hx).1
  have hx2 : x < 1 := (abs_lt.mp hx).2
  set lo := max (-1 : ℝ) (x - ε)
  set hi := min (1 : ℝ) (x + ε)
  have hlt : lo < hi := by
    simp only [lo, hi, lt_min_iff, max_lt_iff]
    refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨r, hr_lo, hr_hi⟩ := exists_rat_btwn hlt
  have hr_gt : (-1 : ℚ) < r := by
    have : (-1 : ℝ) < (r : ℝ) := lt_of_le_of_lt (le_max_left _ _) hr_lo
    exact_mod_cast this
  have hr_lt : r < (1 : ℚ) := by
    have : (r : ℝ) < (1 : ℝ) := lt_of_lt_of_le hr_hi (min_le_left _ _)
    exact_mod_cast this
  -- Schreibe r = (a - b) / (a + b) mittels q = (1 + r) / (1 - r) > 0
  set q : ℚ := (1 + r) / (1 - r)
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq_pos
  set a : ℕ := q.num.toNat
  set b : ℕ := q.den
  have ha_pos : 0 < a := by
    dsimp [a]; omega
  have hb_pos : 0 < b := q.pos
  have ha_cast : (a : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (le_of_lt hnum_pos)
  have hqR : (q : ℝ) = (a : ℝ) / (b : ℝ) := by
    rw [Rat.cast_def, ha_cast]
  have hbeta_eq : tickBeta a b = (r : ℝ) := by
    unfold tickBeta
    have h1 : (1 - (r : ℝ)) ≠ 0 := by
      have : (r : ℝ) < 1 := by exact_mod_cast hr_lt
      linarith
    have hq_eq : (q : ℝ) = (1 + (r : ℝ)) / (1 - (r : ℝ)) := by
      simp [q]
    have hb_ne : (b : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hb_pos
    have hsum_ne : (a : ℝ) + (b : ℝ) ≠ 0 := ne_of_gt (add_pos_cast ha_pos)
    have hab : (a : ℝ) / (b : ℝ) = (1 + (r : ℝ)) / (1 - (r : ℝ)) := by
      rw [← hqR, hq_eq]
    have hmul : (a : ℝ) * (1 - (r : ℝ)) = (b : ℝ) * (1 + (r : ℝ)) := by
      field_simp [hb_ne, h1] at hab
      linarith
    field_simp [hsum_ne]
    linarith
  refine ⟨a, b, ha_pos, hb_pos, ?_⟩
  rw [hbeta_eq, abs_lt]
  constructor
  · linarith [lt_of_le_of_lt (le_max_right (-1 : ℝ) (x - ε)) hr_lo]
  · linarith [lt_of_lt_of_le hr_hi (min_le_right (1 : ℝ) (x + ε))]

end SSZ.V27
