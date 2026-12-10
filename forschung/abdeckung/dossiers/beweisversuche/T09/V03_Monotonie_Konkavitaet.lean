import SSZPaperAll

set_option autoImplicit false

/-! T09 Beweisversuch V03 (Teilbeweise, Kategorie (a)):
    Reine Strukturaussagen ueber jede totale Zeugfunktion
    `e : ℝ → ℝ` mit `∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q)`
    – unabhaengig vom Zielsatz:
      1. e ist als Funktion von Q monoton wachsend auf (0, ∞)
         (infimum_monotone + concrete_energy_identity).
      2. e ist als Funktion von Q^2 konkav auf (0, ∞)
         (infimum_concave + affine_energy-Struktur des Funktionals).
    Beides sind noetige Bedingungen fuer jede Plateau-Form wie in
    FinitePlateauTarget; sie reichen aber nicht fuer die Konstanz (D). -/

namespace T09V03

open SSZPaper SSZPaper.Analytic SSZPaper.Plateau

/-- Transfer der Zeugeigenschaft auf die `energy`-Form. -/
theorem zeug_energy (p : Parameters) (Q e : ℝ)
    (h : InfimumWitness (quarticFunctional p Q) e) :
    InfimumWitness (SSZPaper.Plateau.energy (J4 p) (H4 p) (Q^2)) e := by
  have hE : quarticFunctional p Q = SSZPaper.Plateau.energy (J4 p) (H4 p) (Q^2) :=
    funext (concrete_energy_identity p Q)
  rw [hE] at h
  exact h

/-- 1. Jede totale Zeugfunktion ist monoton wachsend in Q. -/
theorem zeugfunktion_monoton (p : Parameters) (e : ℝ → ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q)) :
    ∀ Q1 Q2, 0 < Q1 → Q1 ≤ Q2 → e Q1 ≤ e Q2 := by
  intro Q1 Q2 h1 h2
  have hQ2 : 0 < Q2 := lt_of_lt_of_le h1 h2
  exact infimum_monotone (J4 p) (H4 p) (Q1^2) (Q2^2) (e Q1) (e Q2)
    (concrete_J_positive p) (by nlinarith [h1])
    (zeug_energy p Q1 (e Q1) (hA Q1 h1))
    (zeug_energy p Q2 (e Q2) (hA Q2 hQ2))

/-- 2. Jede totale Zeugfunktion ist als Funktion von Q^2 konkav:
    fuer 0 < s, 0 < t und a ∈ [0,1] gilt
    a·e(√s) + (1-a)·e(√t) ≤ e(√(a·s+(1-a)·t)). -/
theorem zeugfunktion_konkav_in_Qquadrat (p : Parameters) (e : ℝ → ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q))
    (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (a : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    a * e (Real.sqrt s) + (1-a) * e (Real.sqrt t)
      ≤ e (Real.sqrt (a*s + (1-a)*t)) := by
  have hpos : 0 < a*s + (1-a)*t := by
    rcases lt_or_eq_of_le ha1 with hlt | hEq
    · have hp1 : 0 < (1-a)*t := mul_pos (by linarith) ht
      have hp2 : 0 ≤ a*s := mul_nonneg ha hs.le
      linarith
    · subst hEq
      simpa [one_mul, sub_self, zero_mul, add_zero] using hs
  have hsq : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hmix : 0 < Real.sqrt (a*s + (1-a)*t) := Real.sqrt_pos.mpr hpos
  have hsqeq : (Real.sqrt s)^2 = s := Real.sq_sqrt hs.le
  have hsqeq2 : (Real.sqrt t)^2 = t := Real.sq_sqrt ht.le
  have hsqeq3 : (Real.sqrt (a*s + (1-a)*t))^2 = a*s + (1-a)*t :=
    Real.sq_sqrt hpos.le
  have w1 := zeug_energy p (Real.sqrt s) (e (Real.sqrt s)) (hA _ hsq)
  have w2 := zeug_energy p (Real.sqrt t) (e (Real.sqrt t)) (hA _ hst)
  have w3 := zeug_energy p (Real.sqrt (a*s + (1-a)*t))
      (e (Real.sqrt (a*s + (1-a)*t))) (hA _ hmix)
  rw [hsqeq] at w1
  rw [hsqeq2] at w2
  rw [hsqeq3] at w3
  exact infimum_concave (J4 p) (H4 p) s t a (e (Real.sqrt s)) (e (Real.sqrt t))
    (e (Real.sqrt (a*s + (1-a)*t))) (concrete_J_positive p) ha ha1 w1 w2 w3

end T09V03

#print axioms T09V03.zeug_energy
#print axioms T09V03.zeugfunktion_monoton
#print axioms T09V03.zeugfunktion_konkav_in_Qquadrat
