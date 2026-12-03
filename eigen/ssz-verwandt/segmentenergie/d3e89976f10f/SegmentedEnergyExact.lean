import Mathlib

/-!
# Segmentierte Energie: exakte Identitäten (P0 "own energy", gepinnt @94cb573)

Zwei Konventionen im gepinnten Stand:
  - linear:      r_n = a + (n - 1/2) * h,  h = (b-a)/N      (uniform dr)
  - geometrisch: r_n = a * q^((n-1/2)/N),  q = b/a          (uniform dr/r)

EXAKT (rein algebraisch, keine Numerik):

1) `geometric_midpoint_sum` — geschlossene Form der geometrischen
   Mittelpunkt-Summe für den GR-Anteil f(r) = -GM/r:
   mit x := q^(1/(2N)) (d.h. x^(2N) = q, x ≠ 1) gilt
     Σ_{k=0}^{N-1} 1/(a x^(2k+1)) = (1/a) * x⁻¹ * (1 - q⁻¹) / (1 - (x^2)⁻¹).
   (Der Grenzwert N→∞ der Segment-Summe = -GMm (1/a - 1/b)/ln q ist die
   unmittelbare Folge; hier ist der algebraische Kern zertifiziert.)

2) `telescoping_potential` — Teleskop-Identität der Potentialdifferenzen,
   exaktes Zertifikat der korrigierten Validierung (P0-Reparatur 2):
   Σ_{k<N} (1/c_k - 1/c_{k+1}) = 1/c_0 - 1/c_N.
-/

namespace SegmentedEnergyExact

/-- Endliche geometrische Reihe (Selbstbeweis). -/
theorem sum_range_geom (r : ℝ) (n : ℕ) (hr : r ≠ 1) :
    ∑ k ∈ Finset.range n, r ^ k = (1 - r ^ n) / (1 - r) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [hr]
    ring

/-- Geschlossene Form der geometrischen Mittelpunkt-Summe (GR-Anteil, pro Masse).
`x` ist q^(1/(2N)): Hypothese `x ^ (2*N) = q`. -/
theorem geometric_midpoint_sum (a q : ℝ) (ha : 0 < a) (hq : 1 < q)
    (N : ℕ) (_hN : 0 < N) (x : ℝ) (hxq : x ^ (2 * N) = q) :
    (∑ k ∈ Finset.range N, 1 / (a * x ^ (2 * k + 1)))
      = 1 / a * (x⁻¹ * (1 - q⁻¹) / (1 - (x ^ 2)⁻¹)) := by
  have hx2 : x ^ 2 ≠ 1 := by
    intro h
    have h4 : (x ^ 2) ^ N = (1:ℝ) ^ N := by rw [h, one_pow]
    rw [← pow_mul] at h4
    rw [hxq] at h4
    simp only [one_pow] at h4
    exact hq.ne h4.symm
  have hx2n : (x ^ 2)⁻¹ ≠ 1 := by
    intro h
    rw [inv_eq_one] at h
    exact hx2 h
  have hqinv : ((x ^ 2)⁻¹) ^ N = q⁻¹ := by
    rw [inv_pow, ← pow_mul, hxq]
  have hterm : ∀ k ∈ Finset.range N,
      1 / (a * x ^ (2 * k + 1)) = (1/a) * x⁻¹ * ((x ^ 2)⁻¹) ^ k := by
    intro k _
    field_simp [ha.ne']
    ring
  rw [Finset.sum_congr rfl (fun k hk => hterm k hk)]
  rw [← Finset.mul_sum, sum_range_geom ((x ^ 2)⁻¹) N hx2n, hqinv]
  ring

/-- Teleskop-Identität der Potentialdifferenzen (Zertifikat P0-Reparatur 2). -/
theorem telescoping_potential (c : ℕ → ℝ) (hc : ∀ k, c k ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / c k - 1 / c (k + 1)))
      = 1 / c 0 - 1 / c N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp [hc 0, hc n, hc (n + 1)]
    ring

end SegmentedEnergyExact
