import Mathlib
import ArithmeticThetaSeparation

/-!
# Revision 6 — Coupled Möbius–Trapezoid Cancellation

For `1 ≤ H ≤ X`, sets `N_d = ⌊X / d⌋` (`X / d` in `ℕ`) and applies the
unconditional Revision 5 trapezoid continuation term-by-term to each `d ≤ H`:

    M_H(s) * ζ(s) = ∑_{d=1}^H μ(d) d^(-s) Z_{N_d}(s) + E_{X,H}(s).

Main algebraic results proved unconditionally (zero `sorry`, standard axioms):
1. `cH H n = ∑_{d | n, d ≤ H} μ(d)` satisfies `cH H 1 = 1` and `cH H n = 0` for `1 < n ≤ H`.
2. Exact main-sum cancellation:
   `∑_{d=1}^H μ(d) d^(-s) ∑_{m=1}^{N_d} m^(-s) = 1 + ∑_{H < n ≤ X} c_H(n) n^(-s)`.
3. Full decomposition keeping all explicit trapezoid boundary terms intact:
   `M_H(s) * ζ(s) = 1 + ∑_{H < n ≤ X} c_H(n) n^(-s) + coupledBoundary X H s + coupledRem X H s`.
4. Unconditional remainder bound:
   `‖coupledRem X H s‖ ≤ ‖s(s+1)‖ / (8(σ+1)) * ∑_{d=1}^H |μ(d)| d^(-σ) N_d^(-σ-1)`.

Note: The classical Prime Number Theorem is already proved. This module does NOT
prove RH or the open RH-equivalent error bound `T_*(X) ≥ -C_ε X^(-1/2+ε)`.
-/

noncomputable section
namespace GreenV6.CoupledTrap

open Complex Finset
open scoped BigOperators
open GreenV5.Arithmetic

/-- Truncated divisor Möbius sum `c_H(n) = ∑_{1 ≤ d ≤ H, d ∣ n} μ(d)`. -/
def cH (H n : ℕ) : ℤ :=
  ∑ d ∈ Finset.Icc 1 H, if d ∣ n then ArithmeticFunction.moebius d else 0

/-- Constant coefficient `c_H(1) = 1` for `H ≥ 1`. -/
theorem cH_one {H : ℕ} (hH : 1 ≤ H) : cH H 1 = 1 := by
  unfold cH
  rw [Finset.sum_eq_single 1]
  · simp
  · intro d _ hd1
    have hnd : ¬ (d ∣ 1) := fun h => hd1 (Nat.dvd_one.mp h)
    simp [hnd]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hH⟩) h

/-- Exact finite Möbius cancellation: `c_H(n) = 0` for all `1 < n ≤ H`. -/
theorem cH_eq_zero {H n : ℕ} (hn1 : 1 < n) (hnH : n ≤ H) : cH H n = 0 := by
  unfold cH
  have heq : (∑ d ∈ Finset.Icc 1 H, if d ∣ n then ArithmeticFunction.moebius d else 0) =
      ∑ d ∈ n.divisors, ArithmeticFunction.moebius d := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
    · rintro ⟨hd, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hnH⟩, hd⟩
  rw [heq]
  have hmul : ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) *
      (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n = 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
    simp [show n ≠ 1 by omega]
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d q =>
    ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) q)] at hmul
  rw [← hmul]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Nat.mem_divisors.mp hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd'.1 (by omega)
  have hq : n / d ≠ 0 := by
    have := Nat.div_pos (Nat.le_of_dvd (by omega) hd'.1) hd_pos; omega
  rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, ite_eq_right hq,
    Nat.cast_one, mul_one]

/-- Coupled trapezoid main sum `∑_{1 ≤ d ≤ H} μ(d) d^(-s) Z_{⌊X/d⌋}(s)`. -/
def coupledMain (X H : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * Z_N (X / d) s

/-- Explicit coupled Dirichlet partial sum `∑_{1 ≤ d ≤ H} μ(d) d^(-s) ∑_{1 ≤ m ≤ ⌊X/d⌋} m^(-s)`. -/
def coupledDirichlet (X H : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
    ∑ m ∈ Finset.Icc 1 (X / d), (m : ℂ) ^ (-s)

/-- Explicit coupled trapezoid boundary correction terms (preserved without dropping). -/
def coupledBoundary (X H : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
    (((X / d : ℕ) : ℂ) ^ (-s) * (((X / d : ℕ) : ℂ) / (s - 1) - 1 / 2))

/-- Signed coupled trapezoid remainder `E_{X,H}(s) = ∑_{1 ≤ d ≤ H} μ(d) d^(-s) trapRem(⌊X/d⌋, s)`. -/
def coupledRem (X H : ℕ) (s : ℂ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * trapRem (X / d) s

/-- Split `coupledMain = coupledDirichlet + coupledBoundary`. -/
theorem coupledMain_eq_dirichlet_add_boundary (X H : ℕ) (s : ℂ) :
    coupledMain X H s = coupledDirichlet X H s + coupledBoundary X H s := by
  unfold coupledMain coupledDirichlet coupledBoundary Z_N
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- **Exact coupled Möbius–Dirichlet identity**:
`∑_{d=1}^H μ(d) d^(-s) ∑_{m=1}^{⌊X/d⌋} m^(-s) = ∑_{n=1}^X c_H(n) n^(-s)`. -/
theorem coupledDirichlet_eq_sum_cH (X H : ℕ) (s : ℂ) :
    coupledDirichlet X H s = ∑ n ∈ Finset.Icc 1 X, (cH H n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold coupledDirichlet
  calc ∑ d ∈ Finset.Icc 1 H, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) *
          ∑ m ∈ Finset.Icc 1 (X / d), (m : ℂ) ^ (-s)
      = ∑ d ∈ Finset.Icc 1 H, ∑ m ∈ Finset.Icc 1 (X / d),
          (ArithmeticFunction.moebius d : ℂ) * ((d * m : ℕ) : ℂ) ^ (-s) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
        rw [mul_assoc, ← nat_cpow_neg_mul hd1 hm1 s]
    _ = ∑ d ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Icc 1 X,
          (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) * (n : ℂ) ^ (-s) := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
        symm
        calc ∑ n ∈ Finset.Icc 1 X,
                (if d ∣ n then (ArithmeticFunction.moebius d : ℂ) else 0) * (n : ℂ) ^ (-s)
            = ∑ n ∈ (Finset.Icc 1 X).filter (fun n => d ∣ n),
                (ArithmeticFunction.moebius d : ℂ) * (n : ℂ) ^ (-s) := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ => ?_; split_ifs <;> simp
          _ = ∑ m ∈ Finset.Icc 1 (X / d),
                (ArithmeticFunction.moebius d : ℂ) * ((d * m : ℕ) : ℂ) ^ (-s) := by
              refine Finset.sum_nbij (fun n => n / d) ?_ ?_ ?_ ?_
              · intro n hn
                simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
                refine ⟨?_, Nat.div_le_div_right hn.1.2⟩
                obtain ⟨q, rfl⟩ := hn.2
                rw [Nat.mul_div_cancel_left q hd_pos]
                by_contra hq
                have : q = 0 := by omega
                subst this; simp at hn
              · intro n₁ hn₁ n₂ hn₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn₁ hn₂
                dsimp only at heq
                rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
              · intro m hm
                have hm' := Finset.mem_Icc.mp (Finset.mem_coe.mp hm)
                refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
                simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
                exact ⟨⟨Nat.mul_pos hd_pos hm'.1,
                  (Nat.mul_le_mul_left d hm'.2).trans (Nat.mul_div_le X d)⟩, dvd_mul_right d m⟩
              · intro n hn
                simp only [Finset.mem_filter] at hn
                rw [Nat.mul_div_cancel' hn.2]
    _ = ∑ n ∈ Finset.Icc 1 X, (cH H n : ℂ) * (n : ℂ) ^ (-s) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.sum_mul]; congr 1
        rw [cH, Int.cast_sum]
        refine Finset.sum_congr rfl fun d _ => ?_; split_ifs <;> simp

/-- **Exact main-term cancellation**: for `1 ≤ H ≤ X`,
`coupledDirichlet X H s = 1 + ∑_{H < n ≤ X} c_H(n) n^(-s)`. -/
theorem coupledDirichlet_cancelled {X H : ℕ} (hH : 1 ≤ H) (hHX : H ≤ X) (s : ℂ) :
    coupledDirichlet X H s = 1 + ∑ n ∈ Finset.Ioc H X, (cH H n : ℂ) * (n : ℂ) ^ (-s) := by
  rw [coupledDirichlet_eq_sum_cH]
  have hsplit : Finset.Icc 1 X = Finset.Icc 1 H ∪ Finset.Ioc H X := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Ioc H X) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have := (Finset.mem_Icc.mp hn1).2
    have := (Finset.mem_Ioc.mp hn2).1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  rw [Finset.sum_eq_single 1]
  · simp [cH_one hH]
  · intro n hn hn1
    have hn' := Finset.mem_Icc.mp hn
    simp [cH_eq_zero (by omega : 1 < n) hn'.2]
  · intro h; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hH⟩) h

/-- **Exact coupled Möbius–Trapezoid identity**: for `1 ≤ H ≤ X`, `0 < Re(s)`, `s ≠ 1`,
`M_H(s) ζ(s) = coupledMain X H s + coupledRem X H s`. -/
theorem moebius_mul_zeta_eq_coupled {X H : ℕ} (hH : 1 ≤ H) (hHX : H ≤ X) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    moebiusPoly H s * riemannZeta s = coupledMain X H s + coupledRem X H s := by
  have _ := hH
  unfold moebiusPoly coupledMain coupledRem
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_le : d ≤ H := (Finset.mem_Icc.mp hd).2
  have hNd : 1 ≤ X / d := Nat.div_pos (hd_le.trans hHX) (Finset.mem_Icc.mp hd).1
  rw [riemannZeta_eq_Z_N_add_trapRem hNd hs hs1]
  ring

/-- **Full cancelled representation keeping all boundary and remainder terms explicit**. -/
theorem moebius_mul_zeta_cancelled {X H : ℕ} (hH : 1 ≤ H) (hHX : H ≤ X) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    moebiusPoly H s * riemannZeta s =
      1 + (∑ n ∈ Finset.Ioc H X, (cH H n : ℂ) * (n : ℂ) ^ (-s)) +
        coupledBoundary X H s + coupledRem X H s := by
  rw [moebius_mul_zeta_eq_coupled hH hHX hs hs1, coupledMain_eq_dirichlet_add_boundary,
    coupledDirichlet_cancelled hH hHX s]

/-- **Unconditional remainder bound** for `coupledRem X H s` (`1 ≤ H ≤ X`, `0 < Re(s)`):
`‖E_{X,H}(s)‖ ≤ ‖s(s+1)‖ / (8(σ+1)) * ∑_{d=1}^H |μ(d)| d^(-σ) ⌊X/d⌋^(-σ-1)`. -/
theorem norm_coupledRem_le {X H : ℕ} (hHX : H ≤ X) {s : ℂ} (hs : 0 < s.re) :
    ‖coupledRem X H s‖ ≤
      ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
        ∑ d ∈ Finset.Icc 1 H,
          |(ArithmeticFunction.moebius d : ℝ)| * (d : ℝ) ^ (-s.re) *
            ((X / d : ℕ) : ℝ) ^ (-s.re - 1) := by
  unfold coupledRem
  rw [Finset.mul_sum]
  calc ‖∑ d ∈ Finset.Icc 1 H,
          (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * trapRem (X / d) s‖
      ≤ ∑ d ∈ Finset.Icc 1 H,
          ‖(ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s) * trapRem (X / d) s‖ :=
        norm_sum_le _ _
    _ ≤ ∑ d ∈ Finset.Icc 1 H,
          ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
            (|(ArithmeticFunction.moebius d : ℝ)| * (d : ℝ) ^ (-s.re) *
              ((X / d : ℕ) : ℝ) ^ (-s.re - 1)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd_pos : 0 < (d : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hd).1
        have hNd : 1 ≤ X / d := Nat.div_pos ((Finset.mem_Icc.mp hd).2.trans hHX) (Finset.mem_Icc.mp hd).1
        rw [norm_mul, norm_mul, Complex.norm_intCast, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hd_pos, Complex.neg_re]
        have hrem := norm_trapRem_le hNd hs
        unfold D_N at hrem
        calc |(ArithmeticFunction.moebius d : ℝ)| * (d : ℝ) ^ (-s.re) * ‖trapRem (X / d) s‖
            ≤ |(ArithmeticFunction.moebius d : ℝ)| * (d : ℝ) ^ (-s.re) *
                (‖s * (s + 1)‖ * ((X / d : ℕ) : ℝ) ^ (-s.re - 1) / (8 * (s.re + 1))) :=
              mul_le_mul_of_nonneg_left hrem (by positivity)
          _ = ‖s * (s + 1)‖ / (8 * (s.re + 1)) *
                (|(ArithmeticFunction.moebius d : ℝ)| * (d : ℝ) ^ (-s.re) *
                  ((X / d : ℕ) : ℝ) ^ (-s.re - 1)) := by ring

end GreenV6.CoupledTrap
