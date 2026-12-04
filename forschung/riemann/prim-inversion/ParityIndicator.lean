/-
ParityIndicator.lean — 04.12.2026 (RH-03, exakte Paritätszerlegung auf dem quadratfreien Träger)
Für quadratfreie a, b ist μ(a)·μ(b) = (−1)^(Ω(a)+Ω(b)); damit ist der Indikator der geraden
Paritätsklasse auf dem quadratfreien Träger exakt (1 + μ(a)μ(b))/2, und die endliche Summe über die
gerade Klasse ist das arithmetische Mittel aus vorzeichenloser Summe und signierter (Möbius-)Summe:
    Σ_{gerade} w  =  ½ ( Σ_{alle quadratfreien} w  +  Σ μ(a)μ(b) w ).
Das ist die in README/RH_GRENZEN verwendete Zerlegung; hier kernel-geprüft (nur Standard-Axiome).
-/
import Mathlib

open ArithmeticFunction

/-- (-1)^n nach Parität, ohne Rückgriff auf benannte Mathlib-Lemmata (nur pow_mul/pow_two/pow_succ). -/
theorem neg_one_pow_parity (n : ℕ) : (-1 : ℤ) ^ n = if n % 2 = 0 then 1 else -1 := by
  by_cases h : n % 2 = 0
  · rw [if_pos h]
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [hk, pow_mul, pow_two]; ring
  · rw [if_neg h]
    obtain ⟨k, hk⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [hk, pow_succ, pow_mul, pow_two]; ring

/-- Indikatorform der Paritätsbuchhaltung: auf quadratfreien a, b ist (1 + μ(a)μ(b))/2 genau der
Indikator von „Ω(a)+Ω(b) gerade". -/
theorem parity_indicator (a b : ℕ) (ha : Squarefree a) (hb : Squarefree b) :
    ((1 + moebius a * moebius b : ℤ) : ℚ) / 2 =
      if (cardFactors a + cardFactors b) % 2 = 0 then 1 else 0 := by
  rw [moebius_apply_of_squarefree ha, moebius_apply_of_squarefree hb, ← pow_add,
    neg_one_pow_parity]
  split_ifs <;> push_cast <;> norm_num

/-- Endliche Zerlegung: die Summe über die gerade Paritätsklasse des quadratfreien Trägers
(a, b ≤ N) ist das Mittel aus vorzeichenloser und signierter Summe. -/
theorem even_class_decomp (N : ℕ) (w : ℕ → ℕ → ℚ) :
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        if Squarefree a ∧ Squarefree b ∧ (cardFactors a + cardFactors b) % 2 = 0 then w a b
        else 0) =
    (∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        if Squarefree a ∧ Squarefree b then ((1 + moebius a * moebius b : ℤ) : ℚ) / 2 * w a b
        else 0) := by
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : Squarefree a ∧ Squarefree b
  · rw [if_pos hab, parity_indicator a b hab.1 hab.2]
    by_cases h : (cardFactors a + cardFactors b) % 2 = 0
    · rw [if_pos ⟨hab.1, hab.2, h⟩, if_pos h]; ring
    · rw [if_neg (fun hc => h hc.2.2), if_neg h, zero_mul]
  · have hab' : ¬ (Squarefree a ∧ Squarefree b ∧ (cardFactors a + cardFactors b) % 2 = 0) :=
      fun hc => hab ⟨hc.1, hc.2.1⟩
    rw [if_neg hab', if_neg hab]

#print axioms neg_one_pow_parity
#print axioms parity_indicator
#print axioms even_class_decomp
