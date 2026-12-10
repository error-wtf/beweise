import Mathlib

/-!
# E-067c-B2b: a3'-Ableitungsidentitaeten (Lean-Zertifikat)

Slot-Definitionen (Repo-Konvention): a1 = -r^2*q/2, a4 = F*q/2,
a3 = -p*a1/2 - r*a4, q = sqrt(f*h), F = 2 - phi (abstrakt: q, F, p frei).

Kernsaetze (fuer EINEN beliebigen Leibniz-Operator D = totale Ableitung):
  (1) a3 = q*(p*r^2/4 - r*F/2)            geschlossene Form
  (2) D(a3) = D(a3closed)                 Weg A ≡ Weg C (B2b-Kernbefund)
  (3) D(a3) = Produktregel-Expansion      Weg A
  (4) explizite geschlossene D-Form       Weg B
  (5) Konsistenz (3)=(4)

Extern, NICHT hier bewiesen: die numerische Abdeckung der konkreten
P5-Kette (B2b-Forensik: Stream-a3 ≡ Definition bit-genau; alle vier
analytischen Wege -0.250002 @r=44.34; jet9d8 -11.086 = 44x Fehler).
-/

/-- Abstrakter Ableitungsoperator: Additivitaet + Leibniz. -/
structure TotDeriv where
  D : ℝ → ℝ
  hadd : ∀ x y : ℝ, D (x + y) = D x + D y
  hmul : ∀ x y : ℝ, D (x * y) = D x * y + x * D y

namespace TotDeriv

theorem zero' (T : TotDeriv) : T.D 0 = 0 := by
  have h := T.hadd 0 0
  simp only [add_zero] at h
  linarith

theorem one (T : TotDeriv) : T.D 1 = 0 := by
  have h := T.hmul 1 1
  simp [one_mul, mul_one] at h
  linarith

theorem nat_const (T : TotDeriv) (n : ℕ) : T.D (n : ℝ) = 0 := by
  induction n with
  | zero => simpa using T.zero'
  | succ k ih =>
      have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have h := T.hadd (k : ℝ) 1
      rw [T.one, ih] at h
      rw [hcast]
      simpa using h

theorem neg_one (T : TotDeriv) : T.D (-1 : ℝ) = 0 := by
  have h : (-1 : ℝ) = -(1 : ℝ) := by ring
  rw [h]
  have h2 := T.hadd 1 (-1)
  rw [T.one] at h2
  simp only [add_neg_cancel] at h2
  linarith [T.zero']

theorem const_mul (T : TotDeriv) (c x : ℝ) (hc : T.D c = 0) :
    T.D (c * x) = c * T.D x := by
  have h := T.hmul c x
  rw [hc] at h
  linarith

theorem inv_const (T : TotDeriv) (c : ℝ) (hc : T.D c = 0) (hne : c ≠ 0) :
    T.D (c⁻¹) = 0 := by
  have h2 := T.hmul c (c⁻¹)
  rw [mul_inv_cancel₀ hne, T.one] at h2
  have h4 : T.D c * c⁻¹ = 0 := by rw [hc, zero_mul]
  rw [h4] at h2
  have h3 : c * T.D (c⁻¹) = 0 := by linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact absurd h hne
  · exact h

theorem div_two (T : TotDeriv) (x : ℝ) : T.D (x / 2) = T.D x / 2 := by
  have h2c : T.D ((2 : ℝ)) = 0 := by simpa using T.nat_const 2
  have hinv := T.inv_const 2 h2c (by norm_num)
  have h := T.hmul x (2⁻¹)
  have hh : x / 2 = x * (2⁻¹) := by field_simp
  rw [hh, h, hinv]
  field_simp
  ring

theorem div_four (T : TotDeriv) (x : ℝ) : T.D (x / 4) = T.D x / 4 := by
  have h4c : T.D ((4 : ℝ)) = 0 := by simpa using T.nat_const 4
  have hinv := T.inv_const 4 h4c (by norm_num)
  have h := T.hmul x (4⁻¹)
  have hh : x / 4 = x * (4⁻¹) := by field_simp
  rw [hh, h, hinv]
  field_simp
  ring

theorem sq (T : TotDeriv) (x : ℝ) : T.D (x ^ 2) = 2 * x * T.D x := by
  have hxx : x ^ 2 = x * x := pow_two x
  rw [hxx, T.hmul x x]
  ring

/-- Slot-Definitionen. -/
noncomputable def a1 (r q : ℝ) : ℝ := -r ^ 2 * q / 2
noncomputable def a4 (F q : ℝ) : ℝ := F * q / 2
noncomputable def a3 (r p F q : ℝ) : ℝ := -p * a1 r q / 2 - r * a4 F q
noncomputable def a3closed (r p F q : ℝ) : ℝ := q * (p * r ^ 2 / 4 - r * F / 2)

/-- (1) urspruengliche Definition = geschlossene Form. -/
theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q := by
  simp only [a3, a1, a4, a3closed]
  ring

/-- Hilfssatz: D(q * (p*r^2/4)) — der erste gemischte Term. -/
theorem deriv_scale_q1 (T : TotDeriv) (r p q : ℝ) :
    T.D (q * (p * r ^ 2 / 4))
      = T.D q * (p * r ^ 2 / 4) + q * (T.D p * r ^ 2 / 4 + p * r * T.D r / 2) := by
  rw [T.hmul q (p * r ^ 2 / 4)]
  have h2 : T.D (p * r ^ 2 / 4) = (T.D p * r ^ 2 + p * (2 * r * T.D r)) / 4 := by
    rw [T.div_four (p * r ^ 2), T.hmul p (r ^ 2), T.sq r]
  rw [h2]
  field_simp
  ring

/-- Hilfssatz: D(q * (r*F/2)) — der zweite gemischte Term. -/
theorem deriv_scale_q2 (T : TotDeriv) (r F q : ℝ) :
    T.D (q * (r * F / 2))
      = T.D q * (r * F / 2) + q * (T.D r * F / 2 + r * T.D F / 2) := by
  rw [T.hmul q (r * F / 2)]
  have h2 : T.D (r * F / 2) = (T.D r * F + r * T.D F) / 2 := by
    rw [T.div_two (r * F), T.hmul r F]
  rw [h2]
  field_simp

/-- (3) Totale Ableitung der a3-DEFINITION == Produktregel-Expansion
(Weg A = Weg C der B2b-Forensik). -/
theorem deriv_a3_prule (T : TotDeriv) (r p F q : ℝ) :
    T.D (a3 r p F q)
      = -(T.D p * a1 r q + p * T.D (a1 r q)) / 2
        - (T.D r * a4 F q + r * T.D (a4 F q)) := by
  have h1 : T.D (p * a1 r q) = T.D p * a1 r q + p * T.D (a1 r q) :=
    T.hmul p (a1 r q)
  have h2 : T.D (r * a4 F q) = T.D r * a4 F q + r * T.D (a4 F q) :=
    T.hmul r (a4 F q)
  have h3 : a3 r p F q = -(p * a1 r q) / 2 - r * a4 F q := by
    simp only [a3, a1, a4]
    ring
  have hs : T.D (-(p * a1 r q) / 2) = -(T.D (p * a1 r q)) / 2 := by
    have hn : -(p * a1 r q) / 2 = (-1 : ℝ) * ((p * a1 r q) / 2) := by ring
    have hcm := T.const_mul (-1) ((p * a1 r q) / 2) (T.neg_one)
    rw [hn, hcm, T.div_two]
    ring
  have hsplit : -(p * a1 r q) / 2 - r * a4 F q
      = -(p * a1 r q) / 2 + -(r * a4 F q) := by ring
  have hneg : T.D (-(r * a4 F q)) = -(T.D (r * a4 F q)) := by
    have hn2 : -(r * a4 F q) = (-1 : ℝ) * (r * a4 F q) := by ring
    have hcm2 := T.const_mul (-1) (r * a4 F q) T.neg_one
    rw [hn2, hcm2]
    ring
  rw [h3, hsplit, T.hadd, hs, hneg, h1, h2]
  ring

/-- (2) Kernsatz: D(a3-DEFINITION) = D(a3-GESCHLOSSEN)
(Weg A ≡ Weg C der B2b-Forensik). -/
theorem deriv_a3_eq_closed (T : TotDeriv) (r p F q : ℝ) :
    T.D (a3 r p F q) = T.D (a3closed r p F q) := by
  have h := a3_eq_closed r p F q
  rw [← h]

/-- (4) Explizite geschlossene Ableitungsform (Weg B). -/
theorem deriv_a3closed_explicit (T : TotDeriv) (r p F q : ℝ) :
    T.D (a3closed r p F q)
      = T.D q * (p * r ^ 2 / 4 - r * F / 2)
        + q * (T.D p * r ^ 2 / 4 + p * r * T.D r / 2 - T.D F * r / 2 - F * T.D r / 2) := by
  have e1 := deriv_scale_q1 T r p q
  have e2 := deriv_scale_q2 T r F q
  have hs2 : T.D (-(q * (r * F / 2))) = -(T.D (q * (r * F / 2))) := by
    have hn : -(q * (r * F / 2)) = (-1 : ℝ) * (q * (r * F / 2)) := by ring
    have hcm := T.const_mul (-1) (q * (r * F / 2)) T.neg_one
    rw [hn, hcm]
    ring
  have hs3 : q * (p * r ^ 2 / 4 - r * F / 2)
      = q * (p * r ^ 2 / 4) + -(q * (r * F / 2)) := by ring
  rw [a3closed]
  rw [hs3, T.hadd, hs2, e1, e2]
  ring

/-- (5) Konsistenz der Expansionen. -/
theorem deriv_forms_consistent (T : TotDeriv) (r p F q : ℝ) :
    (-(T.D p * a1 r q + p * T.D (a1 r q)) / 2
      - (T.D r * a4 F q + r * T.D (a4 F q)))
      = (T.D q * (p * r ^ 2 / 4 - r * F / 2)
        + q * (T.D p * r ^ 2 / 4 + p * r * T.D r / 2 - T.D F * r / 2 - F * T.D r / 2)) := by
  have h1 := deriv_a3_prule T r p F q
  have h2 := deriv_a3_eq_closed T r p F q
  have h3 := deriv_a3closed_explicit T r p F q
  rw [← h2] at h3
  rw [← h1]
  exact h3

end TotDeriv

#print axioms TotDeriv.a3_eq_closed
#print axioms TotDeriv.sq
#print axioms TotDeriv.deriv_a3_prule
#print axioms TotDeriv.deriv_a3_eq_closed
#print axioms TotDeriv.deriv_a3closed_explicit
#print axioms TotDeriv.deriv_forms_consistent
#print axioms TotDeriv.one
