import Mathlib

/-!
# Golden Phase Cat Map – Teil 1: Fibonacci-Operator, Arnold-Cat-Map, Eigenwerte φ² und φ⁻²

Auftrag „BINGSI² – GOLDEN PHASE DYNAMICS & ARNOLD CAT MAP CLOSURE", Teil 1 (18.12.2026).

* `fibQ` ist der Fibonacci-Operator `Q = [[1,1],[1,0]]`, `catM` die Arnold-Cat-Map `M = Q² = [[2,1],[1,1]]`.
* `Q² = Q + I`, `det M = 1`, charakteristisches Polynom `λ² − 3λ + 1`,
* Eigenwerte `φ²` und `φ⁻²` mit `φ = (1+√5)/2` (`Real.goldenRatio`), Eigenvektoren `(φ,1)` und `(1,−φ)`,
* `Qⁿ` und `Mⁿ` in Fibonacci-Zahlen, Lyapunov-Exponenten `± 2 ln φ`,
* keine positive Potenz von `M` ist die Identität; `M^k − I` ist für `k ≥ 1` über `ℝ` invertibel.

Reine Algebra über `ℤ` und `ℝ`; die Dynamik auf dem Torus steht in `CatMapDynamics.lean`,
die modularen Wiederkehrperioden in `FibonacciModularPeriod.lean`.
-/

open Matrix Real

-- Notation `φ` = `Real.goldenRatio` (Mathlib-Scope `goldenRatio`; `open Real` allein aktiviert sie nicht).
open scoped goldenRatio

namespace CarmenCore.V25

/-- Fibonacci-Operator `Q = [[1,1],[1,0]]`. -/
def fibQ : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

/-- Arnold-Cat-Map `M = Q² = [[2,1],[1,1]]`. -/
def catM : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]

/-- Reelle Fassung der Cat-Map. -/
def catMR : Matrix (Fin 2) (Fin 2) ℝ := catM.map (algebraMap ℤ ℝ)

/-- Reelle Fassung des Fibonacci-Operators. -/
def fibQR : Matrix (Fin 2) (Fin 2) ℝ := fibQ.map (algebraMap ℤ ℝ)

/-- `Q² = Q + I`. -/
theorem fibQ_sq : fibQ * fibQ = fibQ + 1 := by decide

/-- `M = Q²`. -/
theorem catM_eq_fibQ_sq : catM = fibQ * fibQ := by decide

/-- `det M = 1`: die Cat-Map ist flächenerhaltend und invertierbar. -/
theorem catM_det : catM.det = 1 := by decide

/-- Ganzzahlige Inverse `M⁻¹ = [[1,−1],[−1,2]]`. -/
theorem catM_inv : catM⁻¹ = !![1, -1; -1, 2] := by
  exact Matrix.inv_eq_right_inv (by decide)

theorem catMR_det : catMR.det = 1 := by
  simp only [catMR, catM, Matrix.map_apply, Matrix.det_fin_two, Matrix.of_apply]
  norm_num

/-- Charakteristisches Polynom: `det(λ·I − M) = λ² − 3λ + 1`. -/
theorem catMR_charpoly (x : ℝ) :
    (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - catMR).det = x ^ 2 - 3 * x + 1 := by
  have o00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := Matrix.one_apply_eq 0
  have o01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have o10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  have o11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := Matrix.one_apply_eq 1
  have hE : (x • (1 : Matrix (Fin 2) (Fin 2) ℝ) - catMR) = !![(x - 2 : ℝ), -1; -1, x - 1] := by
    ext i j
    all_goals fin_cases i
    all_goals fin_cases j
    all_goals simp [catMR, catM, Matrix.map_apply, Matrix.sub_apply,
      Matrix.smul_apply, o00, o01, o10, o11]
  rw [hE, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `Q^{k+1} = [[F_{k+2}, F_{k+1}], [F_{k+1}, F_k]]`. -/
theorem fibQ_pow (k : ℕ) :
    fibQ ^ (k + 1) = !![(Nat.fib (k + 2) : ℤ), (Nat.fib (k + 1) : ℤ); (Nat.fib (k + 1) : ℤ), (Nat.fib k : ℤ)] := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, ih]
    have h2b : ((Nat.fib (n + 2) : ℕ) : ℤ) = (Nat.fib n : ℕ) + (Nat.fib (n + 1) : ℕ) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    have h2 : ((Nat.fib (n + 1 + 1) : ℕ) : ℤ) = (Nat.fib (n + 2) : ℕ) := rfl
    have h3 : ((Nat.fib (n + 1 + 2) : ℕ) : ℤ) = (Nat.fib (n + 1) : ℕ) + (Nat.fib (n + 2) : ℕ) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    ext i j
    all_goals fin_cases i
    all_goals fin_cases j
    all_goals simp [Matrix.mul_apply, Fin.sum_univ_two, fibQ, h3, h2, h2b]
    all_goals ring

/-- Potenzformel für das Fibonacci-Quadrat: `(Q·Q)^n = Q^{2n}`. -/
theorem fibQ_sq_pow (n : ℕ) : (fibQ * fibQ) ^ n = fibQ ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, show ((2 : ℕ) * (n + 1)) = 2 * n + 2 from by omega, pow_add, pow_two]

/-- `M^{k+1} = [[F_{2k+3}, F_{2k+2}], [F_{2k+2}, F_{2k+1}]]`. -/
theorem catM_pow (k : ℕ) :
    catM ^ (k + 1) =
      !![(Nat.fib (2 * k + 3) : ℤ), (Nat.fib (2 * k + 2) : ℤ); (Nat.fib (2 * k + 2) : ℤ), (Nat.fib (2 * k + 1) : ℤ)] := by
  rw [catM_eq_fibQ_sq, fibQ_sq_pow, show ((2 : ℕ) * (k + 1)) = 2 * k + 2 from by omega]
  exact fibQ_pow (2 * k + 1)

/-- Die reelle Cat-Map-Potenz in Fibonacci-Zahlen. -/
theorem catMR_pow_fib (k : ℕ) :
    catMR ^ (k + 1) =
      !![(Nat.fib (2 * k + 3) : ℝ), (Nat.fib (2 * k + 2) : ℝ); (Nat.fib (2 * k + 2) : ℝ), (Nat.fib (2 * k + 1) : ℝ)] := by
  rw [show catMR = RingHom.mapMatrix (algebraMap ℤ ℝ) catM from rfl, ← map_pow, catM_pow]
  ext i j
  all_goals fin_cases i
  all_goals fin_cases j
  all_goals simp [RingHom.mapMatrix_apply, Matrix.map_apply, Int.cast_natCast]

/-- Determinante von `A − I` für eine symmetrische 2×2-Matrix über `ℝ`. -/
theorem det_sub_one_2x2 (a b c : ℝ) :
    (!![(a : ℝ), b; b, c] - (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = a * c - b * b - a - c + 1 := by
  have o00 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 1 := Matrix.one_apply_eq 0
  have o01 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := Matrix.one_apply_ne (by decide)
  have o10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := Matrix.one_apply_ne (by decide)
  have o11 : (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = 1 := Matrix.one_apply_eq 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, o00, o01, o10, o11, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- `catMR` in expliziter Matrixform. -/
theorem catMR_eq : catMR = !![(2 : ℝ), 1; 1, 1] := by
  ext i j
  all_goals fin_cases i
  all_goals fin_cases j
  all_goals simp [catMR, catM, Matrix.map_apply]

/-- Expandierender Eigenvektor `(φ,1)` zum Eigenwert `φ²`. -/
theorem catM_eigvec_expanding : catMR *ᵥ ![φ, 1] = (φ ^ 2) • ![φ, 1] := by
  rw [catMR_eq]
  ext i
  all_goals fin_cases i
  all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply,
    Real.goldenRatio_sq]
  all_goals nlinarith [Real.goldenRatio_sq]

/-- Kontrahierender Eigenvektor `(1,−φ)` zum Eigenwert `φ⁻²`. -/
theorem catM_eigvec_contracting : catMR *ᵥ ![1, -φ] = (((φ : ℝ)⁻¹) ^ 2) • ![1, -φ] := by
  rw [catMR_eq]
  have hphi : φ⁻¹ = φ - 1 := by
    rw [Real.inv_goldenRatio]
    linarith [Real.goldenRatio_add_goldenConj]
  have hsq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
  have hcu : φ ^ 3 = φ ^ 2 + φ := by
    have h := Real.goldenRatio_pow_sub_goldenRatio_pow 1
    rw [show ((1 : ℕ) + 2) = 3 from rfl, show ((1 : ℕ) + 1) = 2 from rfl, pow_one] at h
    linarith
  ext i
  all_goals fin_cases i
  all_goals simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, hphi]
  all_goals nlinarith [hsq, hcu]

/-- `φ² · φ⁻² = 1`: gleichzeitige Expansion und Kontraktion bei erhaltener Fläche. -/
theorem eigenvalue_product : φ ^ 2 * ((φ : ℝ)⁻¹) ^ 2 = 1 := by
  rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow]

/-- Hyperbolizität: `φ⁻² < 1 < φ²`. -/
theorem hyperbolic : 1 < φ ^ 2 ∧ ((φ : ℝ)⁻¹) ^ 2 < 1 ∧ 0 < ((φ : ℝ)⁻¹) ^ 2 := by
  refine ⟨?_, pow_lt_one₀ (le_of_lt (inv_pos.mpr Real.goldenRatio_pos))
    (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio) (by norm_num),
    pow_pos (inv_pos.mpr Real.goldenRatio_pos) 2⟩
  rw [Real.goldenRatio_sq]
  linarith [Real.one_lt_goldenRatio]

/-- Lyapunov-Exponenten der Cat-Map: `ln λ± = ± 2 ln φ`. -/
theorem lyapunov_exponents :
    Real.log (φ ^ 2) = 2 * Real.log φ ∧ Real.log (((φ : ℝ)⁻¹) ^ 2) = -(2 * Real.log φ) ∧ 0 < Real.log φ := by
  refine ⟨?_, ?_, Real.log_pos Real.one_lt_goldenRatio⟩
  · rw [Real.log_pow]; norm_num
  · rw [Real.log_pow, Real.log_inv]; norm_num

/-- Keine positive Potenz der Cat-Map ist die Identität. -/
theorem catM_pow_ne_one (k : ℕ) (hk : 1 ≤ k) : catM ^ k ≠ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [catM_pow n]
  intro h
  have h01 : ((Nat.fib (2 * n + 2) : ℕ) : ℤ) = 0 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 0 1) h
  exact absurd (Nat.cast_eq_zero.mp h01) (Nat.ne_of_gt (Nat.fib_pos.mpr (by omega)))

theorem catMR_pow_ne_one (k : ℕ) (hk : 1 ≤ k) : catMR ^ k ≠ 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [catMR_pow_fib n]
  intro h
  have h01 : ((Nat.fib (2 * n + 2) : ℕ) : ℝ) = 0 := by
    simpa using congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  exact absurd (Nat.cast_eq_zero.mp h01) (Nat.ne_of_gt (Nat.fib_pos.mpr (by omega)))

/-- `det(M^k − I) = 2 − L_{2k}` mit den Lucas-Zahlen `L_n`; insbesondere ist `M^k − I` für `k ≥ 1`
invertibel: auf dem kontinuierlichen Torus `ℝ²/ℤ²` hat `M^k` nur endlich viele Fixpunkte
(der Zahl nach `L_{2k} − 2`, der Index des Gitters `(M^k − I)ℤ²`; die Zählung selbst ist nicht formalisiert). -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | (n + 2) => lucas (n + 1) + lucas n

/-- Cassini-Identität über `ℤ`: `F_n·F_{n+2} − F_{n+1}² = (−1)^{n+1}`. -/
theorem fib_cassini (n : ℕ) :
    (Nat.fib n : ℤ) * Nat.fib (n + 2) - (Nat.fib (n + 1) : ℤ) ^ 2 = (-1 : ℤ) ^ (n + 1) := by
  induction n with
  | zero => norm_num [Nat.fib]
  | succ n ih =>
    rw [show ((n : ℕ) + 1 + 2) = n + 3 from rfl, show ((n : ℕ) + 1 + 1) = n + 2 from rfl]
    have h3 : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := by
      rw [show ((n : ℕ) + 3) = n + 1 + 2 from rfl, Nat.fib_add_two,
        show ((n : ℕ) + 1 + 1) = n + 2 from rfl]
    have hp : ((-1 : ℤ)) ^ (n + 2) = ((-1 : ℤ)) ^ (n + 1) * (-1) := by
      rw [show ((n : ℕ) + 2) = n + 1 + 1 from rfl, pow_succ]
    have hh : ((Nat.fib (n + 2) : ℕ) : ℤ) = (Nat.fib n : ℕ) + (Nat.fib (n + 1) : ℕ) := by
      rw [Nat.fib_add_two, Nat.cast_add]
    rw [h3, hp, ← ih]
    push_cast
    linear_combination (-((Nat.fib (n + 2) : ℕ) : ℤ)) * hh

/-- Cassini-Identität über `ℝ`: `F_n·F_{n+2} − F_{n+1}² = (−1)^{n+1}`. -/
theorem fib_cassini_real (n : ℕ) :
    (Nat.fib n : ℝ) * (Nat.fib (n + 2) : ℝ) - (Nat.fib (n + 1) : ℝ) ^ 2 = ((-1 : ℝ)) ^ (n + 1) := by
  have h2 := congrArg (fun z : ℤ => (z : ℝ)) (fib_cassini n)
  push_cast at h2
  exact h2

/-- Cassini für ungerade Indizes über `ℝ`: `F_{2n+1}·F_{2n+3} − F_{2n+2}² = 1`. -/
theorem fib_cassini_real_odd (n : ℕ) :
    (Nat.fib (2 * n + 1) : ℝ) * (Nat.fib (2 * n + 3) : ℝ) - (Nat.fib (2 * n + 2) : ℝ) ^ 2 = 1 := by
  rw [show ((2 : ℕ) * n + 3) = 2 * n + 1 + 2 from rfl,
      show ((2 : ℕ) * n + 2) = 2 * n + 1 + 1 from rfl,
      fib_cassini_real (2 * n + 1),
      show ((2 : ℕ) * n + 1 + 1) = 2 * n + 2 from rfl,
      show ((2 : ℕ) * n + 2) = 2 * (n + 1) from by omega,
      pow_mul, pow_two]
  norm_num

/-- Grundpaar der Lucas-Fibonacci-Relation:
`L_{n+1} = F_{n+2} + F_n` und `L_{n+2} = F_{n+3} + F_{n+1}`. -/
theorem lucas_fib_pair (n : ℕ) :
    (lucas (n + 1) = Nat.fib (n + 2) + Nat.fib n ∧
      lucas (n + 2) = Nat.fib (n + 3) + Nat.fib (n + 1)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    constructor
    · exact ih.2
    · have hl : lucas (n + 3) = lucas (n + 2) + lucas (n + 1) := by
        rw [show ((n : ℕ) + 3) = n + 1 + 2 from rfl]
        simp only [lucas]
      have h4 : Nat.fib (n + 4) = Nat.fib (n + 2) + Nat.fib (n + 3) := by
        rw [show ((n : ℕ) + 4) = n + 2 + 2 from rfl, Nat.fib_add_two,
          show ((n : ℕ) + 2 + 1) = n + 3 from rfl]
      rw [show ((n : ℕ) + 1 + 2) = n + 3 from rfl, show ((n : ℕ) + 1 + 3) = n + 4 from rfl,
        show ((n : ℕ) + 1 + 1) = n + 2 from rfl, hl, ih.2, ih.1, h4, Nat.fib_add_two (n := n)]
      linarith

theorem catM_pow_sub_one_det (k : ℕ) (hk : 1 ≤ k) :
    (catMR ^ k - 1).det = 2 - (lucas (2 * k) : ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [catMR_pow_fib n, show ((2 : ℕ) * (n + 1)) = 2 * n + 2 from by omega, det_sub_one_2x2]
  have hL : ((lucas (2 * n + 2) : ℕ) : ℝ) =
      (Nat.fib (2 * n + 3) : ℝ) + (Nat.fib (2 * n + 1) : ℝ) := by
    rw [← Nat.cast_add]
    exact congrArg (fun m : ℕ => (m : ℝ)) (lucas_fib_pair (2 * n)).2
  rw [hL]
  linear_combination fib_cassini_real_odd n

/-- Lucas-Zahlen wachsen streng ab `n ≥ 2`; deshalb `det(M^k − I) ≠ 0`. -/
theorem lucas_lt (n : ℕ) : 2 ≤ n → 2 < lucas n := by
  intro hn
  rcases Nat.eq_or_lt_of_le hn with rfl | h
  · norm_num [lucas]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have hl : lucas (m + 3) = lucas (m + 2) + lucas (m + 1) := by
      rw [show ((m : ℕ) + 3) = m + 1 + 2 from rfl]
      simp only [lucas]
    rw [hl]
    exact lt_of_lt_of_le (lucas_lt (m + 2) (by omega)) (Nat.le_add_right _ _)

theorem catM_pow_sub_one_det_ne_zero (k : ℕ) (hk : 1 ≤ k) : (catMR ^ k - 1).det ≠ 0 := by
  rw [catM_pow_sub_one_det k hk]
  intro h
  have h2 : (2 : ℝ) < (lucas (2 * k) : ℝ) :=
    Nat.cast_lt.mpr (lucas_lt (2 * k) (by omega))
  linarith

/-- `L_{2k} = F_{2k+1} + F_{2k−1}` (k ≥ 1): die Fixpunktanzahl-Formel in Fibonacci-Zahlen. -/
theorem lucas_even (k : ℕ) (hk : 1 ≤ k) : lucas (2 * k) = Nat.fib (2 * k + 1) + Nat.fib (2 * k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [show ((2 : ℕ) * (m + 1)) = 2 * m + 2 from by omega]
  exact (lucas_fib_pair (2 * m)).2

/-- Video-Raster: `F₁₂ = 144`. -/
theorem fib_twelve : Nat.fib 12 = 144 := by decide

end CarmenCore.V25
