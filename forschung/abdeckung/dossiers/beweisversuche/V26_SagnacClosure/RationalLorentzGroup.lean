import Mathlib

/-!
# RationalLorentzGroup — Rationale Boostgruppe, Nicht-Abgeschlossenheit und Goldene Irrationalität

Dieses Modul formalisiert die gruppentheoretische Struktur der rationalen
Sagnac-Verhältnisse `r = n₊ / n₋ ∈ ℚ_{>0}` unter Multiplikation
(entsprechend `(a, b) ⋆ (p, q) = (a·p, b·q)`):

1. `CommGroup PosRat`: die positiven rationalen Verhältnisse bilden eine abelsche Gruppe.
2. `betaOfRatio_mul`: Gruppenhomomorphismus auf die Möbius- und Einstein-Geschwindigkeitsaddition
   `β(r₁ · r₂) = (β(r₁) + β(r₂)) / (1 + β(r₁) · β(r₂))`.
3. `posRat_dense`: Dichtheit in `ℝ_{>0}`.
4. `fixed_budget_not_closed`: Gegenbeispiel — festes Segmentbudget `N = n₊ + n₋ = 4`
   ist nicht abgeschlossen unter `(a, b) ⋆ (p, q) = (ap, bq)` (auch nach `gcd`-Kürzung).
5. `fixed_diophantine_not_closed`: Gegenbeispiel — feste diophantische Skala `m = 6`
   ist nicht abgeschlossen unter Komposition.
6. `goldenRatio_pow_even_irrational`: Für jedes `n : ℤ` mit `n ≠ 0` ist `φ^(2n)` irrational.
   Damit ist kein nichttrivialer goldener Rapiditätsschritt `η = n · log φ` mit einem
   rationalen Tick-Verhältnis `n₊ / n₋` vereinbar.
-/

set_option autoImplicit false
open scoped goldenRatio

namespace SSZ.V27.RationalGroup

/-- Positive rationale Sagnac-Verhältnisse `r = n₊ / n₋ > 0`. -/
abbrev PosRat := { r : ℚ // 0 < r }

instance : Mul PosRat := ⟨fun x y => ⟨x.1 * y.1, mul_pos x.2 y.2⟩⟩
instance : One PosRat := ⟨⟨1, by norm_num⟩⟩
instance : Inv PosRat := ⟨fun x => ⟨x.1⁻¹, inv_pos.mpr x.2⟩⟩
instance : Div PosRat := ⟨fun x y => ⟨x.1 / y.1, div_pos x.2 y.2⟩⟩
instance : Pow PosRat ℕ := ⟨fun x n => ⟨x.1 ^ n, pow_pos x.2 n⟩⟩
instance : Pow PosRat ℤ := ⟨fun x n => ⟨x.1 ^ n, zpow_pos x.2 n⟩⟩

instance : CommGroup PosRat where
  mul_assoc a b c := Subtype.ext (mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (one_mul a.1)
  mul_one a := Subtype.ext (mul_one a.1)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel₀ (ne_of_gt a.2))
  mul_comm a b := Subtype.ext (mul_comm a.1 b.1)
  div_eq_mul_inv a b := Subtype.ext (div_eq_mul_inv a.1 b.1)
  npow n a := a ^ n
  npow_zero a := Subtype.ext (pow_zero a.1)
  npow_succ n a := Subtype.ext (pow_succ a.1 n)
  zpow n a := a ^ n
  zpow_zero' a := Subtype.ext (zpow_zero a.1)
  zpow_succ' n a := Subtype.ext (by
    change a.1 ^ (↑(n.succ) : ℤ) = a.1 ^ (↑n : ℤ) * a.1
    rw [zpow_natCast, zpow_natCast, pow_succ])
  zpow_neg' n a := Subtype.ext (by
    change a.1 ^ (Int.negSucc n) = (a.1 ^ (n.succ))⁻¹
    rw [zpow_negSucc])

/-- Geschwindigkeitsparameter `β(r) = (r - 1) / (r + 1)` eines rationalen Verhältnisses. -/
def betaOfRatio (r : PosRat) : ℚ := (r.1 - 1) / (r.1 + 1)

/-- Die Multiplikation auf `PosRat` induziert exakt die Möbius- und Einstein-Geschwindigkeitsaddition. -/
theorem betaOfRatio_mul (r₁ r₂ : PosRat) :
    betaOfRatio (r₁ * r₂) =
      (betaOfRatio r₁ + betaOfRatio r₂) / (1 + betaOfRatio r₁ * betaOfRatio r₂) := by
  unfold betaOfRatio
  change (r₁.1 * r₂.1 - 1) / (r₁.1 * r₂.1 + 1) =
    ((r₁.1 - 1) / (r₁.1 + 1) + (r₂.1 - 1) / (r₂.1 + 1)) /
      (1 + (r₁.1 - 1) / (r₁.1 + 1) * ((r₂.1 - 1) / (r₂.1 + 1)))
  have h1 : r₁.1 + 1 ≠ 0 := by linarith [r₁.2]
  have h2 : r₂.1 + 1 ≠ 0 := by linarith [r₂.2]
  have h12 : r₁.1 * r₂.1 + 1 ≠ 0 := by
    have : 0 < r₁.1 * r₂.1 := mul_pos r₁.2 r₂.2
    linarith
  have hnum : (r₁.1 - 1) / (r₁.1 + 1) + (r₂.1 - 1) / (r₂.1 + 1) =
      2 * (r₁.1 * r₂.1 - 1) / ((r₁.1 + 1) * (r₂.1 + 1)) := by
    field_simp [h1, h2]; ring
  have hden : 1 + (r₁.1 - 1) / (r₁.1 + 1) * ((r₂.1 - 1) / (r₂.1 + 1)) =
      2 * (r₁.1 * r₂.1 + 1) / ((r₁.1 + 1) * (r₂.1 + 1)) := by
    field_simp [h1, h2]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ (mul_ne_zero h1 h2),
      mul_div_mul_left _ _ (by norm_num : (2 : ℚ) ≠ 0)]

/-- Dichtheit von `PosRat` in `ℝ_{>0}`. -/
theorem posRat_dense {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    ∃ r : PosRat, |(r.1 : ℝ) - x| < ε := by
  set lo := max (0 : ℝ) (x - ε)
  have hlt : lo < x + ε := by
    simp only [lo, max_lt_iff]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlt
  have hq_pos : 0 < q := by
    have : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
    exact_mod_cast this
  refine ⟨⟨q, hq_pos⟩, ?_⟩
  rw [abs_lt]
  constructor
  · linarith [lt_of_le_of_lt (le_max_right (0 : ℝ) (x - ε)) hq_lo]
  · linarith

/-- Gegenbeispiel: festes Segmentbudget `N = 4` ist unter `(a, b) ⋆ (p, q) = (ap, bq)`
selbst nach `gcd`-Kürzung nicht abgeschlossen. -/
theorem fixed_budget_not_closed :
    ∃ a b p q : ℕ, 0 < a ∧ 0 < b ∧ 0 < p ∧ 0 < q ∧
      a + b = 4 ∧ p + q = 4 ∧
      ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u + v = 4 ∧ u * (b * q) = v * (a * p) := by
  refine ⟨1, 3, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  rintro ⟨u, v, hu, hv, huv, heq⟩
  omega

/-- Gegenbeispiel: feste diophantische Skala `m = 6` ist unter Komposition nicht abgeschlossen.
`(4, 12)` löst `2ab = 6(a+b)`, aber das komponierte Verhältnis `(4·4, 12·12)` = `1 : 9`
besitzt kein positives ganzzahliges Vielfaches `(u, v)` mit `2uv = 6(u+v)`. -/
theorem fixed_diophantine_not_closed :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ 2 * a * b = 6 * (a + b) ∧
      ¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ 2 * u * v = 6 * (u + v) ∧
        u * (b * b) = v * (a * a) := by
  refine ⟨4, 12, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨u, v, hu, hv, hdioph, hratio⟩
  -- Aus u * 144 = v * 16 folgt v = 9 * u, also 18 * u^2 = 60 * u, d.h. 3 * u = 10.
  have hv_eq : v = 9 * u := by omega
  rw [hv_eq] at hdioph
  have h1 : 3 * u = 10 := by
    have hmul : 6 * u * (3 * u) = 6 * u * 10 := by linarith
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < 6 * u) hmul
  omega

/-- Fibonacci-Darstellung positiver Potenzen des Goldenen Schnitts:
`φ^(n+1) = F_{n+1} · φ + F_n`. -/
theorem goldenRatio_pow_eq_fib (n : ℕ) :
    φ ^ (n + 1) = (Nat.fib (n + 1) : ℝ) * φ + (Nat.fib n : ℝ) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
    calc φ ^ (k + 2)
        = φ ^ (k + 1) * φ := by rw [pow_succ]
      _ = ((Nat.fib (k + 1) : ℝ) * φ + (Nat.fib k : ℝ)) * φ := by rw [ih]
      _ = (Nat.fib (k + 1) : ℝ) * φ ^ 2 + (Nat.fib k : ℝ) * φ := by ring
      _ = (Nat.fib (k + 1) : ℝ) * (φ + 1) + (Nat.fib k : ℝ) * φ := by rw [hsq]
      _ = ((Nat.fib k : ℝ) + (Nat.fib (k + 1) : ℝ)) * φ + (Nat.fib (k + 1) : ℝ) := by ring
      _ = (Nat.fib (k + 2) : ℝ) * φ + (Nat.fib (k + 1) : ℝ) := by
        congr 2; exact_mod_cast (Nat.fib_add_two (n := k)).symm

/-- `φ^n` ist für jedes `n : ℕ` mit `n ≥ 1` irrational. -/
theorem goldenRatio_pow_nat_irrational {n : ℕ} (hn : 1 ≤ n) :
    Irrational (φ ^ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hrep := goldenRatio_pow_eq_fib k
  rw [add_comm 1 k, hrep]
  have hfib_pos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
  have hfib_ne : ((Nat.fib (k + 1) : ℚ) : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hfib_pos
  have h1 : Irrational ((Nat.fib (k + 1) : ℚ) * φ) :=
    Irrational.ratCast_mul Real.goldenRatio_irrational (by exact_mod_cast Nat.ne_of_gt hfib_pos)
  have h2 := h1.add_ratCast (Nat.fib k : ℚ)
  simpa using h2

/-- Für jedes `n : ℤ` mit `n ≠ 0` ist `φ^(2n)` irrational.
Insbesondere entspricht kein nichttrivialer goldener Rapiditätsschritt `η = n · log φ`
einem rationalen Sagnac-Laufzeitverhältnis `t₊ / t₋ = q² = φ^(2n)`. -/
theorem goldenRatio_zpow_even_irrational {n : ℤ} (hn : n ≠ 0) :
    Irrational (φ ^ (2 * n)) := by
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · set m : ℕ := (-n).toNat
    have hm_pos : 1 ≤ m := by omega
    have h2m : 2 * n = -((2 * m : ℕ) : ℤ) := by omega
    rw [h2m, zpow_neg, zpow_natCast]
    exact (goldenRatio_pow_nat_irrational (by omega : 1 ≤ 2 * m)).inv
  · set m : ℕ := n.toNat
    have hm_pos : 1 ≤ m := by omega
    have h2m : 2 * n = ((2 * m : ℕ) : ℤ) := by omega
    rw [h2m, zpow_natCast]
    exact goldenRatio_pow_nat_irrational (by omega : 1 ≤ 2 * m)

end SSZ.V27.RationalGroup
