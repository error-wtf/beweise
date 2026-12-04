/-
Multilinear.lean — 04.12.2026 (RH: „Multilineare Möbius-Arithmetik")
Paritätsbuchhaltung für beliebig viele Faktoren: für eine Liste quadratfreier Zahlen ist das Produkt
der Möbius-Werte exakt (−1)^(Summe der Ω). Für k = 2 ist das die in VaughanIdentity.lean/ParityIndicator.lean
verwendete Buchhaltung; die Verallgemeinerung zeigt, dass die Multilinearität KEINE neue Paritätsinformation
liefert: jede k-lineare Form hat dieselbe ℤ/2-Struktur (Summe der Ω mod 2). Nur Standard-Axiome.
-/
import Mathlib

open ArithmeticFunction

/-- Produkt der Möbius-Werte über eine Liste quadratfreier Zahlen = (−1)^(Summe der Ω). -/
theorem multilinear_parity (l : List ℕ) (hsq : ∀ a ∈ l, Squarefree a) :
    (l.map (fun a => moebius a)).prod = (-1 : ℤ) ^ (l.map (fun a => cardFactors a)).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, pow_add,
      moebius_apply_of_squarefree (hsq a List.mem_cons_self),
      ih (fun b hb => hsq b (List.mem_cons_of_mem a hb))]

/-- Spezialfall k = 2: μ(a)·μ(b) = (−1)^(Ω(a)+Ω(b)) auf quadratfreien a, b. -/
theorem multilinear_parity_two (a b : ℕ) (ha : Squarefree a) (hb : Squarefree b) :
    moebius a * moebius b = (-1 : ℤ) ^ (cardFactors a + cardFactors b) := by
  have h := multilinear_parity [a, b] (by simp [ha, hb])
  simpa using h

#print axioms multilinear_parity
#print axioms multilinear_parity_two
