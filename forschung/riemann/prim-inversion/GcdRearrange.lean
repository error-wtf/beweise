/-
GcdRearrange.lean — the SUM rearrangement of the bilinear Moebius sum over the Nat.gcd decomposition (RH line).
Closes the "Finset bijection" gap listed in README: GcdSplit.lean carries the algebraic core only.

For squarefree a, b: d = Nat.gcd a b, r = a / d, s = b / d are pairwise coprime, a = d r, b = d s and
μ a * μ b = μ d ^ 2 * μ r * μ s.  Here (a, b) ↦ (d, r, s) is a kernel-checked bijection between the squarefree
pairs in [1, N]² and the admissible triples (pairwise coprime, squarefree, d r ≤ N, d s ≤ N). For any W : ℕ → ℂ:

  Σ_{a, b ≤ N} μ(a) μ(b) W(a b)  =  Σ_{(d,r,s) admissible} μ(d)^2 μ(r) μ(s) W(d^2 r s)          (gcd_rearrange_full)
  Σ_{a, b ≤ N} μ(a) μ(b)/(a b) W(a b) = Σ μ(d)^2 μ(r) μ(s)/(d^2 r s) W(d^2 r s)                    (gcd_rearrange_weighted)

The squarefree restriction on the left is free because μ vanishes off the squarefree numbers.
Regrouping the right side as Σ_d μ(d)^2 / d^2 · Q_d (Q_d the inner (r, s)-sum) is notation.
No analytic input. -/

import Mathlib

open Nat ArithmeticFunction

namespace GcdRearrange

/-- Algebraic core, as in GcdSplit.lean (repeated: modules build standalone). -/
private theorem moebius_gcd_split {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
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
  have ha' : moebius a = moebius (Nat.gcd a b * (a / Nat.gcd a b)) := by rw [hm]
  have hb' : moebius b = moebius (Nat.gcd a b * (b / Nat.gcd a b)) := by rw [hm2]
  rw [ha', hb', isMultiplicative_moebius.map_mul_of_coprime hc, isMultiplicative_moebius.map_mul_of_coprime hc2]
  ring

/-- Algebraic core, as in GcdSplit.lean. -/
private theorem gcd_split_reconstruct {d r s : ℕ} (hrs : Nat.gcd r s = 1) : Nat.gcd (d * r) (d * s) = d := by
  rw [gcd_mul_left, hrs, mul_one]

/-- Squarefree pairs (a, b) with 1 ≤ a, b ≤ N. -/
def pairSet (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => Squarefree p.1 ∧ Squarefree p.2)

/-- Admissible triples (d, r, s): 1 ≤ d, r, s ≤ N, pairwise coprime, squarefree, d r ≤ N, d s ≤ N. -/
def tripleSet (N : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Finset.Icc 1 N ×ˢ Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter
    (fun t => Coprime t.1 t.2.1 ∧ Coprime t.1 t.2.2 ∧ Coprime t.2.1 t.2.2 ∧ Squarefree t.1
      ∧ Squarefree t.2.1 ∧ Squarefree t.2.2 ∧ t.1 * t.2.1 ≤ N ∧ t.1 * t.2.2 ≤ N)

/-- (a, b) ↦ (Nat.gcd a b, a / Nat.gcd a b, b / Nat.gcd a b). -/
def toTriple (p : ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)

/-- (d, r, s) ↦ (d r, d s). -/
def toPair (t : ℕ × ℕ × ℕ) : ℕ × ℕ := (t.1 * t.2.1, t.1 * t.2.2)

lemma bounds_of_mem_pair {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairSet N) :
    1 ≤ p.1 ∧ p.1 ≤ N ∧ 1 ≤ p.2 ∧ p.2 ≤ N ∧ Squarefree p.1 ∧ Squarefree p.2 := by
  rw [pairSet, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
  exact ⟨hp.1.1.1, hp.1.1.2, hp.1.2.1, hp.1.2.2, hp.2.1, hp.2.2⟩

theorem toTriple_mem {N : ℕ} {p : ℕ × ℕ} (hp : p ∈ pairSet N) : toTriple p ∈ tripleSet N := by
  obtain ⟨ha1, haN, hb1, hbN, hsq, hsqb⟩ := bounds_of_mem_pair hp
  have hda : Nat.gcd p.1 p.2 ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
  have hdb : Nat.gcd p.1 p.2 ∣ p.2 := Nat.gcd_dvd_right p.1 p.2
  have hm : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) = p.1 := Nat.mul_div_cancel' hda
  have hm2 : Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) = p.2 := Nat.mul_div_cancel' hdb
  have hd0 : 0 < Nat.gcd p.1 p.2 := Nat.gcd_pos_of_pos_left p.2 ha1
  have hdN : Nat.gcd p.1 p.2 ≤ N := (Nat.gcd_le_left p.2 ha1).trans haN
  have hr1 : 1 ≤ p.1 / Nat.gcd p.1 p.2 := (Nat.one_le_div_iff hd0).mpr (Nat.gcd_le_left p.2 ha1)
  have hs1 : 1 ≤ p.2 / Nat.gcd p.1 p.2 := (Nat.one_le_div_iff hd0).mpr (Nat.gcd_le_right p.1 hb1)
  have hrN : p.1 / Nat.gcd p.1 p.2 ≤ N := (Nat.div_le_self p.1 _).trans haN
  have hsN : p.2 / Nat.gcd p.1 p.2 ≤ N := (Nat.div_le_self p.2 _).trans hbN
  have hsqa : Squarefree (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)) := by rw [hm]; exact hsq
  have hsqb' : Squarefree (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by rw [hm2]; exact hsqb
  obtain ⟨hc1, hsqd, hsqr⟩ := Nat.squarefree_mul_iff.mp hsqa
  obtain ⟨hc2, _, hsqs⟩ := Nat.squarefree_mul_iff.mp hsqb'
  have hrs : Coprime (p.1 / Nat.gcd p.1 p.2) (p.2 / Nat.gcd p.1 p.2) := Nat.coprime_div_gcd_div_gcd hd0
  rw [toTriple, tripleSet, Finset.mem_filter]
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd0, hdN⟩,
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr1, hrN⟩, Finset.mem_Icc.mpr ⟨hs1, hsN⟩⟩⟩, ?_⟩
  exact ⟨hc1, hc2, hrs, hsqd, hsqr, hsqs, by rw [hm]; exact haN, by rw [hm2]; exact hbN⟩

theorem toPair_mem {N : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ tripleSet N) : toPair t ∈ pairSet N := by
  rw [tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc, Finset.mem_Icc] at ht
  obtain ⟨⟨⟨hd1, _⟩, ⟨⟨hr1, _⟩, ⟨hs1, _⟩⟩⟩, ⟨hc1, hc2, _, hsqd, hsqr, hsqs, hle1, hle2⟩⟩ := ht
  rw [toPair, pairSet, Finset.mem_filter]
  refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hr1, hle1⟩,
    Finset.mem_Icc.mpr ⟨Nat.mul_pos hd1 hs1, hle2⟩⟩, ?_⟩
  exact ⟨Nat.squarefree_mul_iff.mpr ⟨hc1, hsqd, hsqr⟩, Nat.squarefree_mul_iff.mpr ⟨hc2, hsqd, hsqs⟩⟩

theorem toPair_toTriple {N : ℕ} {p : ℕ × ℕ} (_hp : p ∈ pairSet N) : toPair (toTriple p) = p := by
  rw [toPair, toTriple, Nat.mul_div_cancel' (Nat.gcd_dvd_left p.1 p.2),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right p.1 p.2)]

theorem toTriple_toPair {N : ℕ} {t : ℕ × ℕ × ℕ} (ht : t ∈ tripleSet N) : toTriple (toPair t) = t := by
  rw [tripleSet, Finset.mem_filter, Finset.mem_product, Finset.mem_product, Finset.mem_Icc,
    Finset.mem_Icc, Finset.mem_Icc] at ht
  obtain ⟨⟨⟨hd1, _⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩, ⟨_, _, hrs, _, _, _, _, _⟩⟩ := ht
  have hg : Nat.gcd (t.1 * t.2.1) (t.1 * t.2.2) = t.1 := gcd_split_reconstruct (Nat.coprime_iff_gcd_eq_one.mp hrs)
  rw [toTriple, toPair, hg, Nat.mul_div_cancel_left _ hd1, Nat.mul_div_cancel_left _ hd1]

/-- The rearrangement on the squarefree index sets, as a bijection of sums. -/
theorem gcd_rearrange (N : ℕ) (W : ℕ → ℂ) :
    (∑ p ∈ pairSet N, ((moebius p.1 : ℂ)) * (moebius p.2 : ℂ) * W (p.1 * p.2))
      = ∑ t ∈ tripleSet N, ((moebius t.1 : ℂ)) * (moebius t.1 : ℂ) * (moebius t.2.1 : ℂ)
          * (moebius t.2.2 : ℂ) * W (t.1 * t.1 * t.2.1 * t.2.2) := by
  apply Finset.sum_nbij' toTriple toPair
  · intro p hp; exact toTriple_mem hp
  · intro t ht; exact toPair_mem ht
  · intro p hp; exact toPair_toTriple hp
  · intro t ht; exact toTriple_toPair ht
  · intro p hp
    obtain ⟨_, _, _, _, hsq, hsqb⟩ := bounds_of_mem_pair hp
    have hda : Nat.gcd p.1 p.2 ∣ p.1 := Nat.gcd_dvd_left p.1 p.2
    have hdb : Nat.gcd p.1 p.2 ∣ p.2 := Nat.gcd_dvd_right p.1 p.2
    have hm : Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) = p.1 := Nat.mul_div_cancel' hda
    have hm2 : Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2) = p.2 := Nat.mul_div_cancel' hdb
    have hab : p.1 * p.2 = Nat.gcd p.1 p.2 * Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2)
        * (p.2 / Nat.gcd p.1 p.2) :=
      calc p.1 * p.2 = (Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2))
          * (Nat.gcd p.1 p.2 * (p.2 / Nat.gcd p.1 p.2)) := by rw [hm, hm2]
        _ = _ := by ring
    have hsplit := moebius_gcd_split hsq hsqb
    have hsplit' : ((moebius (Nat.gcd p.1 p.2) : ℂ)) ^ 2 * (moebius (p.1 / Nat.gcd p.1 p.2) : ℂ)
        * (moebius (p.2 / Nat.gcd p.1 p.2) : ℂ) = ((moebius p.1 : ℂ)) * (moebius p.2 : ℂ) :=
      by exact_mod_cast hsplit
    show ((moebius p.1 : ℂ)) * (moebius p.2 : ℂ) * W (p.1 * p.2)
      = ((moebius (Nat.gcd p.1 p.2) : ℂ)) * (moebius (Nat.gcd p.1 p.2) : ℂ)
        * ((moebius (p.1 / Nat.gcd p.1 p.2) : ℂ)) * ((moebius (p.2 / Nat.gcd p.1 p.2) : ℂ))
        * W (Nat.gcd p.1 p.2 * Nat.gcd p.1 p.2 * (p.1 / Nat.gcd p.1 p.2) * (p.2 / Nat.gcd p.1 p.2))
    rw [hab, ← hsplit']
    ring

/-- Full-range form: the squarefree restriction on the left is free (μ vanishes off the squarefree numbers). -/
theorem gcd_rearrange_full (N : ℕ) (W : ℕ → ℂ) :
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ((moebius a : ℂ)) * (moebius b : ℂ) * W (a * b))
      = ∑ t ∈ tripleSet N, ((moebius t.1 : ℂ)) * (moebius t.1 : ℂ) * (moebius t.2.1 : ℂ)
          * (moebius t.2.2 : ℂ) * W (t.1 * t.1 * t.2.1 * t.2.2) := by
  rw [(Finset.sum_product' (Finset.Icc 1 N) (Finset.Icc 1 N)
      (fun a b => ((moebius a : ℂ)) * (moebius b : ℂ) * W (a * b))).symm, ← gcd_rearrange N W, pairSet]
  show ∑ p ∈ Finset.Icc 1 N ×ˢ Finset.Icc 1 N, ((moebius p.1 : ℂ)) * (moebius p.2 : ℂ) * W (p.1 * p.2) = _
  refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro p hmem hp
  rw [Finset.mem_filter] at hp
  push_neg at hp
  rcases hp hmem with h
  by_cases h1 : Squarefree p.1
  · have h0 : (moebius p.2 : ℂ) = 0 :=
      by exact_mod_cast ArithmeticFunction.moebius_eq_zero_of_not_squarefree (h h1)
    simp [h0]
  · have h0 : (moebius p.1 : ℂ) = 0 :=
      by exact_mod_cast ArithmeticFunction.moebius_eq_zero_of_not_squarefree h1
    simp [h0]

/-- The 1/(a b) weight of T_W: the triple side carries 1/(d^2 r s). -/
theorem gcd_rearrange_weighted (N : ℕ) (W : ℕ → ℂ) :
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N, ((moebius a : ℂ)) * (moebius b : ℂ)
        * (((a * b : ℕ) : ℂ))⁻¹ * W (a * b))
      = ∑ t ∈ tripleSet N, ((moebius t.1 : ℂ)) * (moebius t.1 : ℂ) * (moebius t.2.1 : ℂ)
          * (moebius t.2.2 : ℂ) * (((t.1 * t.1 * t.2.1 * t.2.2 : ℕ) : ℂ))⁻¹
          * W (t.1 * t.1 * t.2.1 * t.2.2) := by
  simpa only [mul_assoc] using gcd_rearrange_full N (fun n => (((n : ℕ) : ℂ))⁻¹ * W n)

end GcdRearrange

#print axioms GcdRearrange.toTriple_mem
#print axioms GcdRearrange.toPair_mem
#print axioms GcdRearrange.toPair_toTriple
#print axioms GcdRearrange.toTriple_toPair
#print axioms GcdRearrange.gcd_rearrange
#print axioms GcdRearrange.gcd_rearrange_full
#print axioms GcdRearrange.gcd_rearrange_weighted
