import SSZPaperAll

set_option autoImplicit false

noncomputable section

/-! A04 – neuer Teilbeweis (Kategorie a). Algebraischer Kern der
    Morrey-Interpolation (Sammeldossier § 8.1): Wer eine Groesse v
    fuer *jede* Skala R > 0 simultan durch
        c * R^(1/4) + d * R^(-1/2)
    nach oben beschraenken kann, erhaelt die kubische Schranke mit der
    optimalen Balance-Konstanten (27/4) * c^2 * d. Das Minimum von
    g(R) = c R^(1/4) + d R^(-1/2) wird bei R = (2d/c)^4 angenommen
    (die beiden Summanden stehen dort im Verhaeltnis 2:1, nicht 1:1;
    die in § 8.1 gewaehlte Balance „setze die beiden Terme gleich“
    ergibt die groessere Konstante 8 statt 27/4 = 6.75).

    Vorarbeit eines frueheren Arbeiters (10.12.2026, Endecode 1); die
    gescheiterten Zwischenrechnungen in `morrey_balance_core` (hcs: Division
    statt Multiplikation, `eq_div_of_mul_eq'` existiert in dieser Form
    nicht; hzz: doppelte rw; hfin: `ring` ohne zusaetzliche Nenner-
    Voraussetzungen) wurden am 11.12.2026 repariert (`eq_div_iff`,
    einfache `rw`, `field_simp` mit Nenner-Voraussetzungen). -/

/-- rpow-Hilfslemmata (durchgehend in reellen Potenzen). -/
theorem rpow_quarter_of_fourth (t : ℝ) (ht : 0 ≤ t) :
    (t ^ ((4:ℝ))) ^ ((1:ℝ) / 4) = t := by
  have hq : ((1:ℝ) / 4) = ((4:ℝ)) ⁻¹ := by norm_num
  calc (t ^ ((4:ℝ))) ^ ((1:ℝ) / 4) = (t ^ ((4:ℝ))) ^ (((4:ℝ)) ⁻¹) := by rw [hq]
    _ = t := Real.rpow_rpow_inv ht (by norm_num)

theorem rpow_neg_half_of_fourth (t : ℝ) (ht : 0 ≤ t) :
    (t ^ ((4:ℝ))) ^ (-((1:ℝ) / 2)) = 1 / (t ^ ((2:ℝ))) := by
  have h1 : (t ^ ((4:ℝ))) ^ (-((1:ℝ) / 2)) = ((t ^ ((4:ℝ))) ^ ((1:ℝ) / 2)) ⁻¹ :=
    Real.rpow_neg (Real.rpow_nonneg ht (4:ℝ)) ((1:ℝ) / 2)
  have h2 : (t ^ ((4:ℝ))) ^ ((1:ℝ) / 2) = t ^ ((2:ℝ)) := by
    rw [← Real.rpow_mul ht, show (((4:ℝ)) * ((1:ℝ) / 2)) = ((2:ℝ)) by norm_num]
  rw [h1, h2, inv_eq_one_div]

theorem rpow_neg_half_of_square (t : ℝ) (ht : 0 ≤ t) :
    (t ^ ((2:ℝ))) ^ (-((1:ℝ) / 2)) = 1 / t := by
  have h1 : (t ^ ((2:ℝ))) ^ (-((1:ℝ) / 2)) = ((t ^ ((2:ℝ))) ^ ((1:ℝ) / 2)) ⁻¹ :=
    Real.rpow_neg (Real.rpow_nonneg ht (2:ℝ)) ((1:ℝ) / 2)
  have h2 : (t ^ ((2:ℝ))) ^ ((1:ℝ) / 2) = t := by
    rw [← Real.rpow_mul ht,
      show (((2:ℝ)) * ((1:ℝ) / 2)) = ((1:ℝ)) by norm_num, Real.rpow_one]
  rw [h1, h2, inv_eq_one_div]

/-- Hauptlemma: simultane Zweiskalen-Beschränkung ⇒ kubische Balance-Schranke. -/
theorem morrey_balance_core (c d v : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ R > 0, v ≤ c * R ^ ((1:ℝ) / 4) + d * R ^ (-((1:ℝ) / 2))) :
    v ^ 3 ≤ (27 / 4 : ℝ) * c ^ 2 * d := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos
  · -- Fall c = 0
    subst hc0
    rcases eq_or_lt_of_le hd with hd0 | hdpos
    · -- c = d = 0: v ≤ 0 (R = 1)
      subst hd0
      have hv : v ≤ 0 := by
        have hv1 := h 1 one_pos
        have hvz1 : (1:ℝ) ^ ((1:ℝ) / 4) = 1 := Real.one_rpow _
        have hvz2 : (1:ℝ) ^ (-((1:ℝ) / 2)) = 1 := Real.one_rpow _
        rw [hvz1, hvz2] at hv1
        simpa using hv1
      have hneg : v ^ 3 ≤ 0 := by
        calc v ^ 3 = v * v * v := by ring
        _ ≤ 0 := by nlinarith [hv, sq_nonneg v]
      simp
      exact hneg
    · -- c = 0, d > 0: grosses R zerstoert jedes v > 0
      by_cases hvpos : 0 < v
      · exfalso
        have hdp : 0 < 2 * d / v := div_pos (by linarith) hvpos
        have hR0pos : 0 < (2 * d / v) ^ ((2:ℝ)) := Real.rpow_pos_of_pos hdp (2:ℝ)
        have hhalf : ((2 * d / v) ^ ((2:ℝ))) ^ (-((1:ℝ) / 2)) = v / (2 * d) := by
          rw [rpow_neg_half_of_square _ hdp.le]
          field_simp
        have hv := h ((2 * d / v) ^ ((2:ℝ))) hR0pos
        rw [hhalf] at hv
        simp only [zero_mul] at hv
        have h1 : d * (v / (2 * d)) = v / 2 := by
          have hdne : d ≠ 0 := ne_of_gt hdpos
          field_simp
        rw [h1, zero_add] at hv
        linarith
      · -- v ≤ 0 ⇒ v^3 ≤ 0 = rechte Seite
        have hv : v ^ 3 ≤ 0 := by
          calc v ^ 3 = v * v * v := by ring
          _ ≤ 0 := by nlinarith [le_of_not_gt hvpos, sq_nonneg v]
        simp
        exact hv
  · -- Fall c > 0
    rcases eq_or_lt_of_le hd with hd0 | hdpos
    · -- d = 0: kleines R zerstoert jedes v > 0
      subst hd0
      by_cases hvpos : 0 < v
      · exfalso
        have hcp : 0 < v / (2 * c) := div_pos hvpos (by linarith)
        have hR0pos : 0 < (v / (2 * c)) ^ ((4:ℝ)) := Real.rpow_pos_of_pos hcp (4:ℝ)
        have hsmall : ((v / (2 * c)) ^ ((4:ℝ))) ^ ((1:ℝ) / 4) = v / (2 * c) :=
          rpow_quarter_of_fourth _ hcp.le
        have hv := h ((v / (2 * c)) ^ ((4:ℝ))) hR0pos
        rw [hsmall] at hv
        simp only [zero_mul, add_zero] at hv
        have hcv : c * (v / (2 * c)) = v / 2 := by
          have hcne : c ≠ 0 := ne_of_gt hcpos
          field_simp
        rw [hcv] at hv
        linarith
      · -- v ≤ 0
        have hv : v ^ 3 ≤ 0 := by
          calc v ^ 3 = v * v * v := by ring
          _ ≤ 0 := by nlinarith [le_of_not_gt hvpos, sq_nonneg v]
        simp
        exact hv
    · -- Hauptfall c > 0, d > 0
      have htc : 0 < 2 * d / c := div_pos (by linarith) hcpos
      set s : ℝ := (2 * d / c) ^ ((1:ℝ) / 3) with hsdef
      have hsp : 0 < s := Real.rpow_pos_of_pos htc _
      have hs3r : s ^ ((3:ℝ)) = 2 * d / c := by
        rw [hsdef, ← Real.rpow_mul htc.le,
          show (((1:ℝ) / 3) * ((3:ℝ))) = ((1:ℝ)) by norm_num, Real.rpow_one]
      have hsq2 : s ^ ((2:ℝ)) = s * s := by
        calc s ^ ((2:ℝ)) = s ^ ((1:ℝ)) * s ^ ((1:ℝ)) := by
              rw [show ((2:ℝ)) = ((1:ℝ)) + ((1:ℝ)) by norm_num]
              exact Real.rpow_add hsp 1 1
          _ = s * s := by rw [Real.rpow_one]
      have hs3atom : s * s * s = 2 * d / c := by
        have h3 : s * s * s = s ^ ((3:ℝ)) := by
          calc s * s * s = s ^ ((2:ℝ)) * s := by rw [hsq2]
            _ = s ^ ((2:ℝ)) * s ^ ((1:ℝ)) := by rw [Real.rpow_one]
            _ = s ^ (((2:ℝ)) + ((1:ℝ))) := (Real.rpow_add hsp 2 1).symm
            _ = s ^ ((3:ℝ)) := by rw [show (((2:ℝ)) + ((1:ℝ))) = ((3:ℝ)) by norm_num]
        rw [h3, hs3r]
      have hR0pos : 0 < s ^ ((4:ℝ)) := Real.rpow_pos_of_pos hsp (4:ℝ)
      have hq : ((s ^ ((4:ℝ)))) ^ ((1:ℝ) / 4) = s := rpow_quarter_of_fourth s hsp.le
      have hh : ((s ^ ((4:ℝ)))) ^ (-((1:ℝ) / 2)) = 1 / (s ^ ((2:ℝ))) :=
        rpow_neg_half_of_fourth s hsp.le
      have hv : v ≤ c * s + d / (s * s) := by
        have hv0 := h (s ^ ((4:ℝ))) hR0pos
        rw [hq, hh, hsq2] at hv0
        have hnorm : d * (1 / (s * s)) = d / (s * s) := by ring
        rw [hnorm] at hv0
        exact hv0
      have hsne : s ≠ 0 := ne_of_gt hsp
      have hkey : (c * s + d / (s * s)) ^ 3 = (27 / 4 : ℝ) * c ^ 2 * d := by
        have hcne : c ≠ 0 := ne_of_gt hcpos
        have hcs : c * s = 2 * d / (s * s) := by
          have hsne2 : s * s ≠ 0 := mul_ne_zero hsne hsne
          rw [eq_div_iff hsne2]
          have hrw : c * s * (s * s) = c * (s * s * s) := by ring
          rw [hrw, hs3atom]
          field_simp
        have hsum : (2:ℝ) * d / (s * s) + d / (s * s) = 3 * d / (s * s) := by ring
        have hzz : (s * s) ^ 3 = (2 * d / c) * (2 * d / c) := by
          calc (s * s) ^ 3 = (s * s * s) * (s * s * s) := by ring
            _ = (2 * d / c) * (2 * d / c) := by rw [hs3atom]
        have hfin : ((3:ℝ) * d / (s * s)) ^ 3 = (27 / 4 : ℝ) * c ^ 2 * d := by
          have hstep : ((3:ℝ) * d / (s * s)) ^ 3
              = ((3:ℝ) * d) ^ 3 / ((s * s) ^ 3) := div_pow ((3:ℝ) * d) (s * s) 3
          have hdne : d ≠ 0 := ne_of_gt hdpos
          rw [hstep, hzz]
          field_simp
          ring
        rw [hcs, hsum, hfin]
      have hwpos : 0 < c * s + d / (s * s) := by
        have h1 : 0 < c * s := mul_pos hcpos hsp
        have h2 : 0 ≤ d / (s * s) :=
          div_nonneg hd (mul_pos hsp hsp).le
        linarith
      have hvmono : v ^ 3 ≤ (c * s + d / (s * s)) ^ 3 := by
        have hprod : 0 ≤ (c * s + d / (s * s)) ^ 2 + (c * s + d / (s * s)) * v + v ^ 2 := by
          nlinarith [sq_nonneg (2 * (c * s + d / (s * s)) + v), sq_nonneg v]
        have hdiff : (c * s + d / (s * s)) ^ 3 - v ^ 3
            = ((c * s + d / (s * s)) - v)
              * ((c * s + d / (s * s)) ^ 2 + (c * s + d / (s * s)) * v + v ^ 2) := by ring
        have hfac : 0 ≤ ((c * s + d / (s * s)) - v)
            * ((c * s + d / (s * s)) ^ 2 + (c * s + d / (s * s)) * v + v ^ 2) :=
          mul_nonneg (sub_nonneg.mpr hv) hprod
        linarith
      rw [← hkey]
      exact hvmono

/-- Zusammengesetzte Form wie in Sammeldossier § 8.1 (Konstanten A0, B0,
    Gradientennormen a, b). -/
theorem morrey_balance (A B a b v : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (ha : 0 ≤ a)
    (hb : 0 ≤ b)
    (h : ∀ R > 0, v ≤ A * R ^ ((1:ℝ) / 4) * a + B * R ^ (-((1:ℝ) / 2)) * b) :
    v ^ 3 ≤ (27 / 4 : ℝ) * A ^ 2 * B * a ^ 2 * b := by
  have hcore := morrey_balance_core (A * a) (B * b) v
    (mul_nonneg hA ha) (mul_nonneg hB hb) (by
      intro R hR
      have hv := h R hR
      calc v ≤ A * R ^ ((1:ℝ) / 4) * a + B * R ^ (-((1:ℝ) / 2)) * b := hv
        _ = (A * a) * R ^ ((1:ℝ) / 4) + (B * b) * R ^ (-((1:ℝ) / 2)) := by ring)
  calc v ^ 3 ≤ (27 / 4) * (A * a) ^ 2 * (B * b) := hcore
    _ = (27 / 4) * A ^ 2 * B * a ^ 2 * b := by ring

#print axioms rpow_quarter_of_fourth
#print axioms rpow_neg_half_of_fourth
#print axioms rpow_neg_half_of_square
#print axioms morrey_balance_core
#print axioms morrey_balance
