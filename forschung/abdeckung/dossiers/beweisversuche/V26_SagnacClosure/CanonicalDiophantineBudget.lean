import RationalLorentzGroup

/-!
# CanonicalDiophantineBudget — Kanonische minimale diophantische Repräsentation (V27)

Für teilerfremde positive natürliche Zahlen `a, b : ℕ` (`0 < a`, `0 < b`, `Nat.Coprime a b`)
besitzt jede ganzzahlige Repräsentation des Verhältnisses `a / b` die Form
`(n₊, n₋) = (k·a, k·b)` (`k > 0`).

Bewiesene Hauptsätze (alle ohne `sorry`, ausschließlich Standardaxiome):
1. `coprime_add_mul`: `Nat.Coprime (a + b) (a * b)`.
2. `gcd_add_two_mul`: `Nat.gcd (a + b) (2 * a * b) = Nat.gcd (a + b) 2`.
3. `kMin_pos`, `mMin_pos`, `nMin_pos`: Definition und Positivität von
   `k_min = (a + b) / gcd(a + b, 2)`,
   `m_min = (2 * a * b) / gcd(a + b, 2)`,
   `N_min = (a + b)^2 / gcd(a + b, 2)`.
4. `canonical_diophantine_holds`: `(k_min * a, k_min * b)` löst `2 * n₊ * n₋ = m_min * (n₊ + n₋)`
   und erfüllt `k_min * a + k_min * b = N_min`.
5. **`diophantine_scale_iff_dvd_kMin`**: Genau dann existiert ein `m : ℕ` mit
   `2 * (k * a) * (k * b) = m * (k * a + k * b)`, wenn `k_min ∣ k`.
   Damit ist die kanonische Repräsentation eindeutig und minimal, und alle weiteren
   Lösungen sind ganzzahlige Vielfache `k = t * k_min`.
6. **`posRat_finite_subgroup_trivial`**: Jede endliche Untergruppe der positiven
   rationalen Multiplikationsgruppe `PosRat` ist trivial (`∀ x ∈ H, x = 1`).
-/

set_option autoImplicit false

namespace SSZ.V27.CanonicalBudget

open SSZ.V27.RationalGroup

/-- Für teilerfremde `a, b` sind `a + b` und `a * b` teilerfremd. -/
theorem coprime_add_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.Coprime (a + b) (a * b) := by
  refine Nat.Coprime.mul_right ?_ ?_
  · exact Nat.coprime_self_add_left.mpr hcop.symm
  · rw [add_comm]; exact Nat.coprime_self_add_left.mpr hcop

/-- Für teilerfremde `a, b` gilt `gcd(a + b, 2ab) = gcd(a + b, 2)`. -/
theorem gcd_add_two_mul {a b : ℕ} (hcop : Nat.Coprime a b) :
    Nat.gcd (a + b) (2 * a * b) = Nat.gcd (a + b) 2 := by
  have h1 : 2 * a * b = a * b * 2 := by ring
  rw [h1]
  have hcop_ab : Nat.Coprime (a * b) (a + b) := (coprime_add_mul hcop).symm
  exact hcop_ab.gcd_mul_left_cancel_right 2

/-- Kanonische minimale Skalierung `k_min = (a + b) / gcd(a + b, 2)`. -/
def kMin (a b : ℕ) : ℕ := (a + b) / Nat.gcd (a + b) 2

/-- Kanonische minimale diophantische Skala `m_min = (2ab) / gcd(a + b, 2)`. -/
def mMin (a b : ℕ) : ℕ := (2 * a * b) / Nat.gcd (a + b) 2

/-- Kanonisches minimales ganzzahliges Budget `N_min = (a + b)² / gcd(a + b, 2)`. -/
def nMin (a b : ℕ) : ℕ := (a + b) ^ 2 / Nat.gcd (a + b) 2

private lemma gcd_two_dvd_two_mul (a b : ℕ) : Nat.gcd (a + b) 2 ∣ 2 * a * b := by
  have hd : Nat.gcd (a + b) 2 ∣ 2 := Nat.gcd_dvd_right (a + b) 2
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd a) b

private lemma gcd_two_pos (a b : ℕ) : 0 < Nat.gcd (a + b) 2 :=
  Nat.gcd_pos_of_pos_right (a + b) (by norm_num : 0 < 2)

/-- Die kanonische minimale Repräsentation `(k_min · a, k_min · b)` erfüllt exakt
    die diophantische Gleichung mit Skala `m_min` und Gesamtbudget `N_min`. -/
theorem canonical_diophantine_holds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < kMin a b ∧ 0 < mMin a b ∧
      2 * (kMin a b * a) * (kMin a b * b) =
        mMin a b * (kMin a b * a + kMin a b * b) ∧
      kMin a b * a + kMin a b * b = nMin a b := by
  set g := Nat.gcd (a + b) 2
  have hg_pos : 0 < g := gcd_two_pos a b
  have hg_sum : g ∣ a + b := Nat.gcd_dvd_left (a + b) 2
  have hg_2ab : g ∣ 2 * a * b := gcd_two_dvd_two_mul a b
  have hk_mul : g * kMin a b = a + b := Nat.mul_div_cancel' hg_sum
  have hm_mul : g * mMin a b = 2 * a * b := Nat.mul_div_cancel' hg_2ab
  have hsum_pos : 0 < a + b := Nat.add_pos_left ha b
  have hk_pos : 0 < kMin a b := by
    exact Nat.div_pos (Nat.le_of_dvd hsum_pos hg_sum) hg_pos
  have hm_pos : 0 < mMin a b := by
    exact Nat.div_pos (Nat.le_of_dvd (by positivity) hg_2ab) hg_pos
  refine ⟨hk_pos, hm_pos, ?_, ?_⟩
  · have hmul : g * (2 * (kMin a b * a) * (kMin a b * b)) =
        g * (mMin a b * (kMin a b * a + kMin a b * b)) := by
      calc g * (2 * (kMin a b * a) * (kMin a b * b))
          = (g * kMin a b) * (kMin a b * (2 * a * b)) := by ring
        _ = (a + b) * (kMin a b * (2 * a * b)) := by rw [hk_mul]
        _ = (2 * a * b) * (kMin a b * (a + b)) := by ring
        _ = (g * mMin a b) * (kMin a b * (a + b)) := by rw [hm_mul]
        _ = g * (mMin a b * (kMin a b * a + kMin a b * b)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  · have hmul : g * (kMin a b * a + kMin a b * b) = g * nMin a b := by
      calc g * (kMin a b * a + kMin a b * b)
          = (g * kMin a b) * (a + b) := by ring
        _ = (a + b) ^ 2 := by rw [hk_mul]; ring
        _ = g * nMin a b := (Nat.mul_div_cancel' (dvd_trans hg_sum (dvd_pow_self (a + b) (by norm_num)))).symm
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul

/-- **Charakterisierung & Minimalität:**
    Für teilerfremde `a, b > 0` und `k > 0` existiert genau dann ein ganzzahliges `m`
    mit `2(ka)(kb) = m(ka + kb)`, wenn `k_min(a, b) ∣ k`. -/
theorem diophantine_scale_iff_dvd_kMin {a b k : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hk : 0 < k) :
    (∃ m : ℕ, 2 * (k * a) * (k * b) = m * (k * a + k * b)) ↔ kMin a b ∣ k := by
  set g := Nat.gcd (a + b) 2
  have hg_pos : 0 < g := gcd_two_pos a b
  have hg_sum : g ∣ a + b := Nat.gcd_dvd_left (a + b) 2
  have hg_2ab : g ∣ 2 * a * b := gcd_two_dvd_two_mul a b
  have hk_mul : g * kMin a b = a + b := Nat.mul_div_cancel' hg_sum
  have hm_mul : g * mMin a b = 2 * a * b := Nat.mul_div_cancel' hg_2ab
  have hcop_min : Nat.Coprime (kMin a b) (mMin a b) := by
    have hgcd := gcd_add_two_mul hcop
    change Nat.gcd (a + b) (2 * a * b) = g at hgcd
    rw [← hk_mul, ← hm_mul, Nat.gcd_mul_left] at hgcd
    have h1 : Nat.gcd (kMin a b) (mMin a b) = 1 := by
      have : g * Nat.gcd (kMin a b) (mMin a b) = g * 1 := by simpa using hgcd
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    exact h1
  constructor
  · rintro ⟨m, hm⟩
    have hsum_eq : k * a + k * b = k * (a + b) := by ring
    rw [hsum_eq] at hm
    have hcancel : k * (2 * a * b) = m * (a + b) := by
      have : k * (k * (2 * a * b)) = k * (m * (a + b)) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hk this
    rw [← hk_mul, ← hm_mul] at hcancel
    have hcancel_g : k * mMin a b = m * kMin a b := by
      have : g * (k * mMin a b) = g * (m * kMin a b) := by linarith
      exact Nat.eq_of_mul_eq_mul_left hg_pos this
    have hdvd : kMin a b ∣ k * mMin a b := ⟨m, by linarith⟩
    exact hcop_min.dvd_of_dvd_mul_right hdvd
  · rintro ⟨t, rfl⟩
    refine ⟨t * mMin a b, ?_⟩
    have hcan := (canonical_diophantine_holds ha hb).2.2.1
    calc 2 * (kMin a b * t * a) * (kMin a b * t * b)
        = t ^ 2 * (2 * (kMin a b * a) * (kMin a b * b)) := by ring
      _ = t ^ 2 * (mMin a b * (kMin a b * a + kMin a b * b)) := by rw [hcan]
      _ = t * mMin a b * (kMin a b * t * a + kMin a b * t * b) := by ring

/-- **Keine nichttriviale endliche Untergruppe in `PosRat`:**
    Jedes Element endlicher Ordnung in der positiven rationalen Multiplikationsgruppe
    ist gleich `1`. Damit kann kein festes endliches Tick-Budget eine nichttriviale
    abgeschlossene Boost-Untergruppe tragen. -/
theorem posRat_eq_one_of_isOfFinOrder {r : PosRat} (hr : IsOfFinOrder r) : r = 1 := by
  obtain ⟨n, hn_pos, hn_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hr
  have hq : r.1 ^ n = 1 := congrArg Subtype.val hn_pow
  apply Subtype.ext
  rcases lt_trichotomy r.1 1 with hlt | heq | hgt
  · exfalso
    have : r.1 ^ n < 1 ^ n := pow_lt_pow_left₀ hlt (le_of_lt r.2) (Nat.ne_of_gt hn_pos)
    rw [one_pow, hq] at this
    exact lt_irrefl 1 this
  · exact heq
  · exfalso
    have : 1 ^ n < r.1 ^ n := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℚ) ≤ 1) (Nat.ne_of_gt hn_pos)
    rw [one_pow, hq] at this
    exact lt_irrefl 1 this

theorem posRat_finite_subgroup_trivial (H : Subgroup PosRat) [Finite H] :
    ∀ x ∈ H, x = 1 := by
  intro x hx
  have hfin : IsOfFinOrder (⟨x, hx⟩ : H) := isOfFinOrder_of_finite _
  obtain ⟨n, hn_pos, hn_pow⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hx_pow : x ^ n = 1 := by
    have := congrArg Subtype.val hn_pow
    simpa using this
  exact posRat_eq_one_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn_pos, hx_pow⟩)

end SSZ.V27.CanonicalBudget
