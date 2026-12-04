/-
GcdSplit.lean — algebraic core of the Nat.gcd decomposition of the bilinear Moebius sum (RH line).
T_W(X) = -Σ_{a,b} μ(a)μ(b)/(ab) K_W(ab/X),  a = d r, b = d s, d = Nat.gcd a b.
Everything here is finite combinatorics of Moebius values; no analytic input.
-/
import Mathlib

open Nat ArithmeticFunction

/-- μ(a)μ(b) = μ(d)² μ(r) μ(s) for squarefree a, b with d = Nat.gcd a b, r = a/d, s = b/d. -/
theorem moebius_gcd_split {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    ((moebius (Nat.gcd a b) : ℤ)) ^ 2 * moebius (a / Nat.gcd a b) * moebius (b / Nat.gcd a b)
      = moebius a * moebius b := by
  have hd : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hdb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have hm : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' hd
  have hm2 : Nat.gcd a b * (b / Nat.gcd a b) = b := Nat.mul_div_cancel' hdb
  have hsqa : Squarefree (Nat.gcd a b * (a / Nat.gcd a b)) := by rw [hm]; exact ha
  have hsqb : Squarefree (Nat.gcd a b * (b / Nat.gcd a b)) := by rw [hm2]; exact hb
  have hc : Coprime (Nat.gcd a b) (a / Nat.gcd a b) := (Nat.squarefree_mul_iff.mp hsqa).1
  have hc2 : Coprime (Nat.gcd a b) (b / Nat.gcd a b) := (Nat.squarefree_mul_iff.mp hsqb).1
  have ha' : moebius a = moebius (Nat.gcd a b) * moebius (a / Nat.gcd a b) :=
    calc moebius a = moebius (Nat.gcd a b * (a / Nat.gcd a b)) := by rw [hm]
      _ = _ := isMultiplicative_moebius.map_mul_of_coprime hc
  have hb' : moebius b = moebius (Nat.gcd a b) * moebius (b / Nat.gcd a b) :=
    calc moebius b = moebius (Nat.gcd a b * (b / Nat.gcd a b)) := by rw [hm2]
      _ = _ := isMultiplicative_moebius.map_mul_of_coprime hc2
  rw [ha', hb']
  ring

/-- The index sets match: squarefree pairs (a,b) ↔ triples (d,r,s) with d,r,s squarefree,
(r,s)=1 and (rs,d)=1. -/
theorem gcd_split_structure {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) ∧ Coprime (Nat.gcd a b) (a / Nat.gcd a b)
      ∧ Coprime (Nat.gcd a b) (b / Nat.gcd a b) := by
  have hd : Nat.gcd a b ∣ a := Nat.gcd_dvd_left a b
  have hdb : Nat.gcd a b ∣ b := Nat.gcd_dvd_right a b
  have hm : Nat.gcd a b * (a / Nat.gcd a b) = a := Nat.mul_div_cancel' hd
  have hm2 : Nat.gcd a b * (b / Nat.gcd a b) = b := Nat.mul_div_cancel' hdb
  have hg : 0 < Nat.gcd a b := Nat.pos_of_ne_zero (fun h => ha.ne_zero (Nat.gcd_eq_zero_iff.mp h).1)
  have hsqa : Squarefree (Nat.gcd a b * (a / Nat.gcd a b)) := by rw [hm]; exact ha
  have hsqb : Squarefree (Nat.gcd a b * (b / Nat.gcd a b)) := by rw [hm2]; exact hb
  exact ⟨Nat.coprime_div_gcd_div_gcd hg, (Nat.squarefree_mul_iff.mp hsqa).1,
    (Nat.squarefree_mul_iff.mp hsqb).1⟩

/-- Under coprimality, Squarefree (d * r) ↔ Squarefree d ∧ Squarefree r. -/
theorem gcd_split_squarefree {d r : ℕ} :
    Squarefree (d * r) ↔ Coprime d r ∧ Squarefree d ∧ Squarefree r := Nat.squarefree_mul_iff

/-- Conversely every admissible triple yields a squarefree pair with Nat.gcd d. -/
theorem gcd_split_reconstruct {d r s : ℕ} (hrs : Nat.gcd r s = 1) :
    Nat.gcd (d * r) (d * s) = d := by
  rw [gcd_mul_left, hrs, mul_one]

#print axioms moebius_gcd_split
#print axioms gcd_split_structure
#print axioms gcd_split_squarefree
#print axioms gcd_split_reconstruct
