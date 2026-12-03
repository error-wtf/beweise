import Mathlib

namespace SSZKineticPos

/-! ## Positivität der kinetischen Form — analytische Hüllsätze

Numerischer Befund (V4_DOF_ARCHITECTURE_REAUDIT_V2, 2026-10-07, und
V4_PHYSICAL_RESONANCE_EXPORT_V2_3DOF.json): Für die Branch (a1, eps) = (-0.5, -0.3)
ist die 3x3-kinetische Matrix K(r) auf dem Gebiet (r in [0.05, 60], 4100 Knoten)
durchgehend positiv definit; minimale Eigenzahl +4.2043e-06.

Diese Datei beweist die analytischen Kernsätze, an die ein solcher numerischer
Befund gekoppelt wird: (1) Positivität der quadratischen Form einer 2x2-Matrix
aus det > 0 und a > 0 (Sylvester-Kriterium fuer n=2), (2) strenge diagonale
Dominanz impliziert die Determinanten-Bedingung. Vollständig bewiesen, kein sorry. -/

/-- Quadratische Form einer symmetrischen 2x2-Matrix [a b; b c] mit
a > 0 und b^2 < ac ist streng positiv fuer (u,v) != (0,0).
Beweis: Zerlegung Q = (au+bv)^2/a + ((ac-b^2)/a) v^2. -/
theorem quadForm_2x2_pos (a b c u v : ℝ) (ha : 0 < a) (hdet : b * b < a * c)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < a * u * u + 2 * b * u * v + c * v * v := by
  have hB : 0 < (a * c - b * b) / a := div_pos (by linarith) ha
  have e : a * u * u + 2 * b * u * v + c * v * v
      = (a * u + b * v) ^ 2 / a + (a * c - b * b) / a * v * v := by
    field_simp
    ring
  rcases huv with hu | hv
  · -- Fall v = 0: Form reduziert sich auf a * u^2 > 0.
    rcases eq_or_ne v 0 with hv0 | hvne
    · subst hv0
      have h1 : 0 < a * (u * u) :=
        mul_pos ha (by rw [← pow_two]; exact sq_pos_of_ne_zero hu)
      have h2 : a * u * u + 2 * b * u * 0 + c * 0 * 0 = a * (u * u) := by ring
      rwa [h2]
    · -- Fall v != 0: zweiter Summand strikt positiv.
      have hv2 : 0 < v * v := by
        rw [← pow_two]; exact sq_pos_of_ne_zero hvne
      have h2 : 0 < (a * c - b * b) / a * v * v := by
        have := mul_pos hB hv2
        simpa [mul_assoc] using this
      have : 0 ≤ (a * u + b * v) ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
      linarith
  · -- Fall v != 0 (u beliebig): wie oben.
    have hv2 : 0 < v * v := by
      rw [← pow_two]; exact sq_pos_of_ne_zero hv
    have h2 : 0 < (a * c - b * b) / a * v * v := by
      have := mul_pos hB hv2
      simpa [mul_assoc] using this
    have : 0 ≤ (a * u + b * v) ^ 2 / a := div_nonneg (sq_nonneg _) ha.le
    linarith

/-- Aus strikter diagonaler Dominanz (|b| < a, |b| < c) und a, c > 0 folgt
 die Determinanten-Bedingung b^2 < ac. -/
theorem det_of_row_dominance (a b c : ℝ) (_ha : 0 < a) (_hc : 0 < c)
    (hdom : |b| < a ∧ |b| < c) :
    b * b < a * c := by
  have h1 : b * b ≤ |b| * |b| := by
    rw [← pow_two, ← pow_two, sq_abs]
  have h2 : |b| * |b| < a * c :=
    mul_lt_mul'' hdom.1 hdom.2 (abs_nonneg b) (abs_nonneg b)
  linarith

end SSZKineticPos
