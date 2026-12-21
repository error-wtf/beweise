import Mathlib

/-!
# Exakte Producer-Reduktion: Möbius-Zerlegung und bilineare Vaughan-Form

Ergänzung zum Vaughan–Fourier–Mellin-Anschluss (Auftrag „RH – Ergänzung", Abschnitt E, 18.12.2026). Für ein
Fenster `W : ℝ → ℂ` mit Träger in `[1, R]`, `X > R > 1` und `H = ⌊√(RX)⌋` gilt *ohne Restglied*

    T_W(X) = Σ_{n≥1} μ(n)/n · W(n/X) = − Σ_{a,b ≤ H} μ(a)μ(b)/(ab) · K_W(ab/X),   K_W(y) = Σ_{m≥1} W(my)/m.

Herleitung: Die Möbius-Funktion zerfällt für jedes `H` exakt in `μ = 2μ≤H − μ≤H ∗ μ≤H ∗ 1 + μ>H ∗ μ>H ∗ 1`
(Dirichlet-Faltung). Im Trägerbereich `X ≤ n ≤ RX` verschwinden der erste Term (weil `n > H`) und der letzte
(weil `ab ≥ (H+1)² > RX ≥ n`); übrig bleibt die bilineare Form.

**Dieses Modul ist kein Fortschritt im Beweis der Riemannschen Vermutung und keine Abschätzung.** Die offene
Verpflichtung — eine hinreichend starke Abschätzung der bilinearen Summe — bleibt offen; hier wird nur die
exakte Identität bewiesen, die sie isoliert. `K_W` ist die Definition des Repos (`vaughanK`). Die
Vorzeichenkonvention `−B = S = I` wird nicht berührt. HERMES / ZCode, 18.12.2026.
-/

set_option autoImplicit false

namespace RH.ProducerReduction

/-! ### Definitionen -/

/-- Möbius-Funktion, `ℂ`-wertig. -/
noncomputable def μ (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

/-- Nach oben gestutzte Möbius-Funktion (`n ≤ H`). -/
noncomputable def μLe (H : ℕ) (n : ℕ) : ℂ := if n ≤ H then μ n else 0

/-- Nur oberhalb von `H` getragene Möbius-Funktion (`n > H`). -/
noncomputable def μGt (H : ℕ) (n : ℕ) : ℂ := if H < n then μ n else 0

/-- Dirichlet-Faltung (`n = 0` wird auf `0` gesetzt). -/
noncomputable def dconv (f g : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else ∑ d ∈ n.divisors, f d * g (n / d)

/-- Die Eins der Dirichlet-Algebra. -/
def done : ℕ → ℂ := fun _ => 1

/-- Vaughan-Kern (Definition des Repos): `K_W(y) = Σ_{m ≥ 1} W(my)/m`. -/
noncomputable def vaughanK (W : ℝ → ℂ) (y : ℝ) : ℂ := ∑' m : ℕ, if m = 0 then 0 else W ((m : ℝ) * y) / (m : ℂ)

/-- Gewichtete Fenstersumme `T_W(X) = Σ_{n ≥ 1} μ(n)/n · W(n/X)`. -/
noncomputable def T_W (W : ℝ → ℂ) (X : ℝ) : ℂ := ∑' n : ℕ, if n = 0 then 0 else μ n / (n : ℂ) * W ((n : ℝ) / X)

/-- Schnitt `H = ⌊√(RX)⌋`. -/
noncomputable def Hcut (R X : ℝ) : ℕ := ⌊Real.sqrt (R * X)⌋₊

/-! ### Private Hilfssätze: Möbius-Grundfakten und Faltungs-Algebra -/

/-- `μ 0 = 0` (0 ist nicht quadratfrei). -/
private theorem mu_zero : μ 0 = 0 := by simp [μ, ArithmeticFunction.moebius]

/-- `μLe` und `μGt` haben disjunkte Stütze und addieren sich zu `μ`. -/
private theorem muLe_add_muGt (H n : ℕ) : μLe H n + μGt H n = μ n := by
  rcases Nat.lt_or_ge n (H + 1) with h | h
  · have h1 : n ≤ H := Nat.lt_succ_iff.mp h
    simp [μLe, μGt, h1, Nat.not_lt.mpr h1]
  · have h1 : H < n := h
    simp [μLe, μGt, Nat.not_le.mpr h1, h1]

/-- Eine Funktion `ℕ → ℂ` als arithmetische Funktion (an `0` auf `0` gesetzt). -/
private noncomputable def afOf (f : ℕ → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then (0 : ℂ) else f n, by simp⟩

private theorem afOf_apply_ne (f : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) : afOf f n = f n := ite_eq_right hn

private theorem afOf_apply_zero (f : ℕ → ℂ) : afOf f 0 = 0 := ArithmeticFunction.map_zero (f := afOf f)

/-- Subtraktion arithmetischer Funktionen, werteweise angewendet. -/
private theorem afSub_apply (u v : ArithmeticFunction ℂ) (m : ℕ) : (u - v) m = u m - v m := rfl

/-- `dconv` für `n ≠ 0` als Divisorsumme. -/
private theorem dconv_apply_ne (f g : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    dconv f g n = ∑ d ∈ n.divisors, f d * g (n / d) := by
  simp [dconv, hn]

private theorem dconv_apply_zero (f g : ℕ → ℂ) : dconv f g 0 = 0 := by
  simp [dconv]

/-- `dconv` ist die Dirichlet-Faltung der zugeordneten arithmetischen Funktionen. -/
private theorem dconv_eq_af_mul (f g : ℕ → ℂ) (n : ℕ) : dconv f g n = (afOf f * afOf g) n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    rw [dconv_apply_zero, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_zero]
    simp
  · rw [dconv_apply_ne f g (ne_of_gt hn), ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun x y => afOf f x * afOf g y)]
    refine Finset.sum_congr rfl fun d hd => by
      obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
      have hd0 : d ≠ 0 := by
        rcases Nat.eq_zero_or_pos d with h | h
        · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hdvd)) hn0
        · exact ne_of_gt h
      have hd1 : n / d ≠ 0 := by
        rcases Nat.eq_zero_or_pos (n / d) with h | h
        · refine absurd ?_ hn0
          have hx : n = d * (n / d) := (Nat.mul_div_cancel' hdvd).symm
          rw [h, mul_zero] at hx
          exact hx
        · exact ne_of_gt h
      rw [afOf_apply_ne f hd0, afOf_apply_ne g hd1]

private theorem afOf_dconv (f g : ℕ → ℂ) : afOf (dconv f g) = afOf f * afOf g := by
  ext n
  by_cases hn : n = 0
  · subst hn
    rw [afOf_apply_zero, ← dconv_eq_af_mul, dconv_apply_zero]
  · rw [afOf_apply_ne _ hn, dconv_eq_af_mul]

/-- Doppelte Faltung mit `done` als Divisordoppelsumme. -/
private theorem dconv_done_expand (f g : ℕ → ℂ) {n : ℕ} (hn : n ≠ 0) :
    dconv (dconv f g) done n = ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, f e * g (d / e) := by
  have inner : ∀ d ∈ n.divisors, dconv f g d * done (n / d)
      = ∑ e ∈ d.divisors, f e * g (d / e) := by
    intro d hd
    obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
    have hd0 : d ≠ 0 := by
      rcases Nat.eq_zero_or_pos d with h | h
      · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hdvd)) hn0
      · exact ne_of_gt h
    rw [dconv_apply_ne f g hd0]
    simp only [done, mul_one]
  have hd : dconv (dconv f g) done n = ∑ d ∈ n.divisors, dconv f g d * done (n / d) :=
    dconv_apply_ne (f := dconv f g) (g := done) hn
  rw [hd, Finset.sum_congr rfl inner]

/-! ### Die Identität `Σ_{d|n} μ(d) = [n = 1]` und die Zerlegung -/

theorem moebius_sum_divisors (n : ℕ) (hn : n ≠ 0) : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by
  have _ := hn
  have h := congrArg (fun F : ArithmeticFunction ℂ => F n)
    (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  rw [← h]
  exact Finset.sum_congr rfl fun d _ => by
    show ((ArithmeticFunction.moebius d : ℤ) : ℂ) = μ d
    rfl

/-- Exakte Möbius-Zerlegung für jedes `H`: `μ = 2μ≤H − μ≤H ∗ μ≤H ∗ 1 + μ>H ∗ μ>H ∗ 1`. -/
theorem moebius_decomposition (H n : ℕ) :
    μ n = 2 * μLe H n - dconv (dconv (μLe H) (μLe H)) done n + dconv (dconv (μGt H) (μGt H)) done n := by
  classical
  have hsplit : ∀ m, μLe H m + μGt H m = μ m := muLe_add_muGt H
  -- Schlüsselidentität auf Ebene der arithmetischen Funktionen:
  -- (M∗M − G∗G)∗done = (M−G)∗(M+G)∗done = (M−G)∗μ∗done = (M−G)∗1 = M−G.
  have hmuDone : afOf μ * afOf done = 1 := by
    ext m
    by_cases hm : m = 0
    · rw [hm, ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_zero]
      simp
    · rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (fun x y => afOf μ x * afOf done y)]
      have perd : ∀ d ∈ m.divisors, afOf μ d * afOf done (m / d) = μ d := by
        intro d hd
        obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
        have hd0 : d ≠ 0 := by
          rcases Nat.eq_zero_or_pos d with h | h
          · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hdvd)) hn0
          · exact ne_of_gt h
        have hd1 : m / d ≠ 0 := by
          rcases Nat.eq_zero_or_pos (m / d) with h | h
          · refine absurd ?_ hn0
            have hx : m = d * (m / d) := (Nat.mul_div_cancel' hdvd).symm
            rw [h, mul_zero] at hx
            exact hx
          · exact ne_of_gt h
        rw [afOf_apply_ne μ hd0, afOf_apply_ne done hd1]
        simp only [done, mul_one]
      rw [Finset.sum_congr rfl perd, moebius_sum_divisors m hm, ArithmeticFunction.one_apply]
  have hkeyval : ∀ m, dconv (dconv (μLe H) (μLe H)) done m - dconv (dconv (μGt H) (μGt H)) done m
      = μLe H m - μGt H m := by
    intro m
    have hsplitaf : afOf μ = afOf (μLe H) + afOf (μGt H) := by
      ext m
      by_cases hm : m = 0
      · rw [hm, afOf_apply_zero, ArithmeticFunction.add_apply, afOf_apply_zero, afOf_apply_zero,
          add_zero]
      · simp only [afOf_apply_ne _ hm, ArithmeticFunction.add_apply]
        exact (hsplit m).symm
    have hring : (afOf (μLe H) * afOf (μLe H) - afOf (μGt H) * afOf (μGt H))
        = (afOf (μLe H) - afOf (μGt H)) * (afOf (μLe H) + afOf (μGt H)) := by ring
    have hkey : ((afOf (μLe H) * afOf (μLe H) - afOf (μGt H) * afOf (μGt H)) * afOf done)
        = (afOf (μLe H) - afOf (μGt H)) := by
      rw [hring, ← hsplitaf, mul_assoc, hmuDone, mul_one]
    rw [dconv_eq_af_mul, afOf_dconv, dconv_eq_af_mul, afOf_dconv, ← afSub_apply, ← sub_mul, hkey,
      afSub_apply]
    by_cases hm : m = 0
    · have hL0 : μLe H 0 = 0 := by simp [μLe, mu_zero]
      have hG0 : μGt H 0 = 0 := by simp [μGt]
      subst hm
      rw [afOf_apply_zero, afOf_apply_zero, hL0, hG0]
    · rw [afOf_apply_ne _ hm, afOf_apply_ne _ hm]
  linear_combination (hkeyval n) - (hsplit n)

theorem μLe_vanishes (H n : ℕ) (hn : H < n) : μLe H n = 0 := by
  simp only [μLe, ite_eq_right (Nat.not_le.mpr hn)]

theorem μGt_vanishes (H n : ℕ) (hn : n ≤ H) : μGt H n = 0 := by
  simp only [μGt, ite_eq_right (Nat.not_lt.mpr hn)]

/-- Der letzte Term der Zerlegung verschwindet für `n < (H+1)²`: zwei Faktoren `> H` haben ein Produkt
`≥ (H+1)²`. -/
theorem tail_vanishes (H n : ℕ) (hn : n < (H + 1) ^ 2) : dconv (dconv (μGt H) (μGt H)) done n = 0 := by
  by_cases hn0 : n = 0
  · subst hn0
    rw [dconv_apply_zero]
  · have inner : ∀ d ∈ n.divisors, dconv (μGt H) (μGt H) d * done (n / d)
        = dconv (μGt H) (μGt H) d := fun d _ => by simp only [done, mul_one]
    rw [dconv_apply_ne _ _ hn0, Finset.sum_congr rfl inner]
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨hdvd, hn1⟩ := Nat.mem_divisors.mp hd
    have hd1 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hdvd)) hn1
      · exact h
    have hdn : d ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn1) hdvd
    rw [dconv_apply_ne _ _ (ne_of_gt hd1)]
    refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨hevd, hd0⟩ := Nat.mem_divisors.mp he
    have he1 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hevd)) hd0
      · exact h
    by_cases h1 : H < e
    · by_cases h2 : H < d / e
      · exfalso
        have hdd : e * (d / e) = d := Nat.mul_div_cancel' hevd
        have heH : H + 1 ≤ e := Nat.succ_le_of_lt h1
        have hdH : H + 1 ≤ d / e := Nat.succ_le_of_lt h2
        have hge : (H + 1) * (H + 1) ≤ d :=
          ((Nat.mul_le_mul heH hdH).trans (by rw [hdd])).trans (le_refl d)
        rw [← pow_two] at hge
        omega
      · simp [μGt, h1, h2]
    · simp [μGt, h1]

/-- Im Bereich `H < n < (H+1)²` ist `μ(n) = −(μ≤H ∗ μ≤H ∗ 1)(n)`. -/
theorem moebius_middle (H n : ℕ) (hn1 : H < n) (hn2 : n < (H + 1) ^ 2) :
    μ n = -dconv (dconv (μLe H) (μLe H)) done n := by
  have hd := moebius_decomposition H n
  rw [μLe_vanishes H n hn1, tail_vanishes H n hn2, mul_zero, zero_sub, add_zero] at hd
  rw [hd]

/-! ### Endliche Träger -/

/-- `T_W(X)` ist eine endliche Summe: Terme mit `n > RX` tragen nicht (Träger in `[1, R]`). -/
theorem T_W_eq_sum_Icc (W : ℝ → ℂ) {R X : ℝ} {N : ℕ} (hX : 0 < X) (hN : R * X < N)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc 1 R → W y = 0) :
    T_W W X = ∑ n ∈ Finset.Icc 1 N, μ n / (n : ℂ) * W ((n : ℝ) / X) := by
  rw [T_W, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by
      simp only [Finset.mem_Icc] at hn
      omega
    simp [hn0]
  · intro n hn
    by_cases h0 : n = 0
    · simp [h0]
    · rw [ite_eq_right h0]
      have h1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
      have hnN : N < n := by
        simp only [Finset.mem_Icc] at hn
        omega
      have hnN' : (N : ℝ) < (n : ℝ) := by exact_mod_cast hnN
      have hRXn : R * X < (n : ℝ) := lt_trans hN hnN'
      have hgt : R < (n : ℝ) / X := (lt_div_iff₀ hX).mpr hRXn
      rw [hsupp ((n : ℝ) / X) (by
        simp only [Set.mem_Icc, not_and_or]
        exact Or.inr (by linarith)), mul_zero]

/-- Korrekt geschnittene private Version: die Reihe `K_W(y)` ist endlich, sobald `R/y < N + 1`
(die Trägerbedingung allein genügt; keine Annahme an `X` nötig). -/
private theorem vaughanK_eq_sum_Icc' (W : ℝ → ℂ) {R y : ℝ} {N : ℕ} (hy : 0 < y)
    (hN : R / y < (N : ℝ) + 1) (hsupp : ∀ t : ℝ, t ∉ Set.Icc 1 R → W t = 0) :
    vaughanK W y = ∑ m ∈ Finset.Icc 1 N, W ((m : ℝ) * y) / (m : ℂ) := by
  simp only [vaughanK]
  rw [tsum_eq_sum]
  · refine Finset.sum_congr rfl fun m hm => ?_
    simp only [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    simp [hm0]
  · intro m hm
    by_cases h0 : m = 0
    · simp [h0]
    · rw [ite_eq_right h0]
      have hm1 : 1 ≤ m := Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)
      have hmn : N < m := by
        simp only [Finset.mem_Icc] at hm
        omega
      have hmy : R < (m : ℝ) * y := by
        have h1 : R = R / y * y := by field_simp
        calc R = R / y * y := h1
          _ < ((N : ℝ) + 1) * y := mul_lt_mul_of_pos_right hN hy
          _ ≤ (m : ℝ) * y := mul_le_mul_of_nonneg_right
              (by exact_mod_cast (show N + 1 ≤ m from by omega)) (le_of_lt hy)
      rw [hsupp ((m : ℝ) * y) (by
        simp only [Set.mem_Icc, not_and_or]
        exact Or.inr (by linarith)), zero_div]

-- Korrektur (AENDERUNGEN Nr. 19, 19.12.2026): Die eingefrorene Fassung dieser Aussage war FALSCH. Ohne eine
-- untere Schranke an `X` folgt aus `R·X/y < N` nicht, dass die Reihe bei `N` endet.
-- Gegenbeispiel (formal widerlegt in `MoebiusProducerReductionErratum`): W t = if t = 6/5 then 1 else 0,
-- R = 2, X = 1/2, y = 1/10, N = 11: alle Hypothesen gelten, links 1/12, rechts 0.
-- Korrigiert um genau eine Hypothese `1 ≤ X`; die Aussage ist damit bewiesen (unten).
/-- `K_W(y)` ist für `y > 0` eine endliche Summe, sobald `N·y > RX` und `X ≥ 1`.
(Korrektur vom 19.12.2026: die eingefrorene Fassung ohne `1 ≤ X` war falsch; Gegenbeispiel in
`MoebiusProducerReductionErratum`.) -/
theorem vaughanK_eq_sum_Icc (W : ℝ → ℂ) {R X y : ℝ} {N : ℕ} (hy : 0 < y) (hX : 1 ≤ X) (hN : R * X / y < N)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc 1 R → W y = 0) :
    vaughanK W y = ∑ m ∈ Finset.Icc 1 N, W ((m : ℝ) * y) / (m : ℂ) := by
  refine vaughanK_eq_sum_Icc' W hy ?_ hsupp
  by_cases hR : 0 ≤ R
  · have hle : R / y ≤ R * X / y := div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hy)
    linarith
  · have hlt : R / y < 0 := div_neg_of_neg_of_pos (lt_of_not_ge hR) hy
    have hN0 : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.zero_le N
    linarith

/-- Schnittgrenzen: `H ≤ √(RX) < H + 1`, also `H² ≤ RX < (H+1)²`. -/
theorem Hcut_bounds (R X : ℝ) (hR : 0 < R) (hX : 0 < X) :
    (Hcut R X : ℝ) ≤ Real.sqrt (R * X) ∧ Real.sqrt (R * X) < (Hcut R X : ℝ) + 1 := by
  have hpos : 0 < R * X := mul_pos hR hX
  have hsqrtpos : 0 ≤ Real.sqrt (R * X) := le_of_lt (Real.sqrt_pos.mpr hpos)
  simp only [Hcut]
  exact ⟨Nat.floor_le hsqrtpos, Nat.lt_floor_add_one _⟩

/-- Der Schnitt erfüllt die Bedingung des Producer-Targets: `H² ≤ RX`. -/
theorem Hcut_sq_le (R X : ℝ) (hR : 0 < R) (hX : 0 < X) : ((Hcut R X : ℝ)) ^ 2 ≤ R * X := by
  have hpos : 0 < R * X := mul_pos hR hX
  have hsqrtpos : 0 ≤ Real.sqrt (R * X) := le_of_lt (Real.sqrt_pos.mpr hpos)
  have hb := Nat.floor_le hsqrtpos
  simp only [Hcut]
  have hs := sq_le_sq' (a := (⌊Real.sqrt (R * X)⌋₊ : ℝ)) (b := Real.sqrt (R * X))
    (by linarith) hb
  rw [Real.sq_sqrt (le_of_lt hpos)] at hs
  exact hs

/-- Im Trägerbereich liegt `n` strikt über dem Schnitt: aus `X > R` und `X ≤ n ≤ RX` folgt `H < n`. -/
theorem n_above_cut (R X n : ℝ) (hR : 1 < R) (hX : R < X) (hn1 : X ≤ n) (hn2 : n ≤ R * X) :
    (Hcut R X : ℝ) < n := by
  have hnb : X ≤ n ∧ n ≤ R * X := ⟨hn1, hn2⟩
  have h0R : (0 : ℝ) < R := lt_trans (by norm_num) hR
  have h0X : (0 : ℝ) < X := lt_trans h0R hX
  have hXX : R * X < X * X := mul_lt_mul_of_pos_right hX h0X
  have hsqrt1 : Real.sqrt (R * X) < X := by
    have h : Real.sqrt (R * X) < Real.sqrt (X * X) :=
      Real.sqrt_lt_sqrt (le_of_lt (mul_pos h0R h0X)) hXX
    rwa [Real.sqrt_mul_self (le_of_lt h0X)] at h
  simp only [Hcut]
  calc (⌊Real.sqrt (R * X)⌋₊ : ℝ) ≤ Real.sqrt (R * X) := Nat.floor_le (Real.sqrt_nonneg (R * X))
    _ < X := hsqrt1
    _ ≤ n := hnb.1

/-! ### Die exakte Reduktion -/

/-- Tripel-Reindexierung: Divisornestierung `e ∣ d ∣ n, n ≤ K` entspricht Tripeln `(a, b, m)` mit
`a*b*m ≤ K` — beide Seiten sind dieselbe endliche Summe über `[1,K]³` mit Bedingung `a*b*m ≤ K`. -/
private theorem reindex_triple (K : ℕ) (G : ℕ → ℕ → ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 K, ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, G (d / e) e n)
      = ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K,
          ∑ m ∈ Finset.Icc 1 (K / (a * b)), G a b (a * b * m) := by
  classical
  set S : Finset (ℕ × ℕ × ℕ) :=
    Finset.Icc 1 K ×ˢ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K) with hSdef
  set A : Finset (ℕ × ℕ × ℕ) := S.filter (fun p => p.2.1 ∣ p.1 ∧ p.2.2 ∣ p.2.1) with hAdef
  set B : Finset (ℕ × ℕ × ℕ) := S.filter (fun p => p.1 * p.2.1 * p.2.2 ≤ K) with hBdef
  set F : ℕ × ℕ × ℕ → ℂ := fun p =>
    if p.2.1 ∣ p.1 then (if p.2.2 ∣ p.2.1 then G (p.2.1 / p.2.2) p.2.2 p.1 else 0) else 0 with hFdef
  set F' : ℕ × ℕ × ℕ → ℂ := fun p =>
    if p.1 * p.2.1 * p.2.2 ≤ K then G p.1 p.2.1 (p.1 * p.2.1 * p.2.2) else 0 with hF'def
  set G' : ℕ × ℕ × ℕ → ℂ := fun p => G (p.2.1 / p.2.2) p.2.2 p.1 with hG'def
  set H' : ℕ × ℕ × ℕ → ℂ := fun p => G p.1 p.2.1 (p.1 * p.2.1 * p.2.2) with hH'def
  have hAS : A ⊆ S := by rw [hAdef]; exact Finset.filter_subset _ S
  have hBS : B ⊆ S := by rw [hBdef]; exact Finset.filter_subset _ S
  have hSmem : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ K ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ K ∧ 1 ≤ p.2.2 ∧ p.2.2 ≤ K := by
    intro p hp
    simp only [hSdef, Finset.mem_product, Finset.mem_Icc] at hp
    tauto
  have hAmem : ∀ p ∈ A, p ∈ S ∧ p.2.1 ∣ p.1 ∧ p.2.2 ∣ p.2.1 := by
    intro p hp
    rw [hAdef, Finset.mem_filter] at hp
    exact hp
  have hBmem : ∀ p ∈ B, p ∈ S ∧ p.1 * p.2.1 * p.2.2 ≤ K := by
    intro p hp
    rw [hBdef, Finset.mem_filter] at hp
    exact hp
  have hdivsub : ∀ n ∈ Finset.Icc 1 K, n.divisors ⊆ Finset.Icc 1 K := by
    intro n hn d hd
    simp only [Finset.mem_Icc] at hn ⊢
    obtain ⟨hdvd, hn0⟩ := Nat.mem_divisors.mp hd
    have hd1 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · exact absurd (Nat.eq_zero_of_zero_dvd (h ▸ hdvd)) hn0
      · exact h
    exact ⟨hd1, Nat.le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hn.2⟩
  have liftInner : ∀ (n d : ℕ), d ∈ Finset.Icc 1 K →
      (∑ e ∈ d.divisors, G (d / e) e n)
        = ∑ e ∈ Finset.Icc 1 K, (if e ∈ d.divisors then G (d / e) e n else 0) := by
    intro n d hd
    rw [← Finset.sum_subset (hdivsub d hd) (fun e _ he' => ite_eq_right he')
      (f := fun e => if e ∈ d.divisors then G (d / e) e n else 0)]
    exact (Finset.sum_congr rfl fun e he => ite_eq_left he).symm
  have liftOuter : ∀ n ∈ Finset.Icc 1 K,
      (∑ d ∈ n.divisors, ∑ e ∈ d.divisors, G (d / e) e n)
        = ∑ d ∈ Finset.Icc 1 K, (if d ∈ n.divisors then (∑ e ∈ d.divisors, G (d / e) e n) else 0) := by
    intro n hn
    rw [← Finset.sum_subset (hdivsub n hn) (fun d _ hd' => ite_eq_right hd')
      (f := fun d => if d ∈ n.divisors then (∑ e ∈ d.divisors, G (d / e) e n) else 0)]
    exact (Finset.sum_congr rfl fun d hd => ite_eq_left hd).symm
  -- Schritt L: linke Seite = Summe über S von F.
  have stepL : (∑ n ∈ Finset.Icc 1 K, ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, G (d / e) e n)
      = ∑ p ∈ S, F p := by
    rw [hSdef]
    simp only [Finset.sum_product, hFdef]
    rw [Finset.sum_congr rfl fun n hn => liftOuter n hn]
    refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun d hd => ?_
    have hn0 : n ≠ 0 := by
      simp only [Finset.mem_Icc] at hn
      omega
    by_cases hdn : d ∈ n.divisors
    · obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hdn
      have hd2 : d ≠ 0 := fun hc => hn0 (Nat.eq_zero_of_zero_dvd (hc ▸ hdvd))
      rw [liftInner n d hd]
      simp [hdn, hdvd, hd2]
    · have hndn : ¬ (d ∣ n) := fun hdv => hdn (Nat.mem_divisors.mpr ⟨hdv, hn0⟩)
      simp [hdn, hndn]
  have step1 : (∑ p ∈ A, F p) = (∑ p ∈ S, F p) := by
    refine Finset.sum_subset hAS (fun p hpS hpA => ?_)
    simp only [hFdef]
    have hcond : ¬ (p.2.1 ∣ p.1 ∧ p.2.2 ∣ p.2.1) := by
      intro hc
      exact hpA (by rw [hAdef, Finset.mem_filter]; exact ⟨hpS, hc⟩)
    by_cases hc1 : p.2.1 ∣ p.1
    · by_cases hc2 : p.2.2 ∣ p.2.1
      · exact absurd ⟨hc1, hc2⟩ hcond
      · simp [hc2]
    · simp [hc1]
  have step2 : (∑ p ∈ A, F p) = (∑ p ∈ A, G' p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [hFdef]
    obtain ⟨_, ⟨c1, c2⟩⟩ := hAmem p hp
    rw [ite_eq_left c1, ite_eq_left c2]
  -- Bijektion zwischen A und B (ohne Dekonstruktion von `p`).
  have phiA : ∀ p ∈ A, (fun q => (q.2.1 / q.2.2, q.2.2, q.1 / q.2.1)) p ∈ B := by
    intro p hp
    obtain ⟨hpS, hdvd, hevd⟩ := hAmem p hp
    obtain ⟨h1, h2, h3, _, h5, h6⟩ := hSmem p hpS
    have hdd : p.2.2 * (p.2.1 / p.2.2) = p.2.1 := Nat.mul_div_cancel' hevd
    have hnd : p.2.1 * (p.1 / p.2.1) = p.1 := Nat.mul_div_cancel' hdvd
    have hde1 : 0 < p.2.1 / p.2.2 := by
      rcases Nat.eq_zero_or_pos (p.2.1 / p.2.2) with h | h
      · rw [h, mul_zero] at hdd
        omega
      · exact h
    have hnd1 : 0 < p.1 / p.2.1 := by
      rcases Nat.eq_zero_or_pos (p.1 / p.2.1) with h | h
      · rw [h, mul_zero] at hnd
        omega
      · exact h
    have hdd' : p.2.1 / p.2.2 * p.2.2 = p.2.1 := by rw [mul_comm]; exact hdd
    have hdele : p.2.1 / p.2.2 ≤ p.2.1 :=
      (Nat.le_mul_of_pos_right _ (show 0 < p.2.2 from by omega)).trans hdd'.le
    have hnd' : p.1 / p.2.1 * p.2.1 = p.1 := by rw [mul_comm]; exact hnd
    have hndle : p.1 / p.2.1 ≤ p.1 :=
      (Nat.le_mul_of_pos_right _ (show 0 < p.2.1 from by omega)).trans hnd'.le
    rw [hBdef, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [hSdef, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hde1, by omega⟩, ⟨h5, h6⟩, ⟨hnd1, by omega⟩⟩
    · calc p.2.1 / p.2.2 * p.2.2 * (p.1 / p.2.1)
          = p.2.1 * (p.1 / p.2.1) := by rw [mul_comm (p.2.1 / p.2.2) p.2.2, hdd]
        _ = p.1 := hnd
        _ ≤ K := h2
  have psiB : ∀ p ∈ B, (fun q => (q.1 * q.2.1 * q.2.2, q.1 * q.2.1, q.2.1)) p ∈ A := by
    intro p hp
    obtain ⟨hpS, hprod⟩ := hBmem p hp
    obtain ⟨h1, _, h3, h4, h5, _⟩ := hSmem p hpS
    have hmpos : 0 < p.2.2 := by omega
    have hab1 : 1 ≤ p.1 * p.2.1 := le_trans h1 (Nat.le_mul_of_pos_right p.1 (by omega))
    have habm1 : 1 ≤ p.1 * p.2.1 * p.2.2 := le_trans hab1 (Nat.le_mul_of_pos_right _ hmpos)
    have hable : p.1 * p.2.1 ≤ p.1 * p.2.1 * p.2.2 := Nat.le_mul_of_pos_right _ hmpos
    rw [hAdef, Finset.mem_filter]
    refine ⟨?_, ?_⟩
    · simp only [hSdef, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨habm1, by omega⟩, ⟨hab1, by omega⟩, ⟨h3, h4⟩⟩
    · simp only
      exact ⟨Nat.dvd_mul_right (p.1 * p.2.1) p.2.2, Nat.dvd_mul_left p.2.1 p.1⟩
  have hpsiPhi : ∀ p ∈ A, (fun q => (q.1 * q.2.1 * q.2.2, q.1 * q.2.1, q.2.1))
      ((fun q => (q.2.1 / q.2.2, q.2.2, q.1 / q.2.1)) p) = p := by
    intro p hp
    obtain ⟨_, hdvd, hevd⟩ := hAmem p hp
    simp only
    rw [mul_comm (p.2.1 / p.2.2) p.2.2, Nat.mul_div_cancel' hevd, Nat.mul_div_cancel' hdvd]
  have hphiPsi : ∀ p ∈ B, (fun q => (q.2.1 / q.2.2, q.2.2, q.1 / q.2.1))
      ((fun q => (q.1 * q.2.1 * q.2.2, q.1 * q.2.1, q.2.1)) p) = p := by
    intro p hp
    obtain ⟨hpS, _⟩ := hBmem p hp
    obtain ⟨h1, _, h3, _, _, _⟩ := hSmem p hpS
    have hb1 : 0 < p.2.1 := by omega
    have hab1 : 0 < p.1 * p.2.1 := Nat.mul_pos (show 0 < p.1 from by omega) hb1
    have h1' : p.1 * p.2.1 / p.2.1 = p.1 := by
      refine Nat.eq_of_mul_eq_mul_right hb1 ?_
      rw [mul_comm ((p.1 * p.2.1) / p.2.1) p.2.1,
        Nat.mul_div_cancel' (Nat.dvd_mul_left p.2.1 p.1)]
    have h2' : (p.1 * p.2.1 * p.2.2) / (p.1 * p.2.1) = p.2.2 := by
      refine Nat.eq_of_mul_eq_mul_right hab1 ?_
      rw [mul_comm ((p.1 * p.2.1 * p.2.2) / (p.1 * p.2.1)) (p.1 * p.2.1),
        Nat.mul_div_cancel' (Nat.dvd_mul_right (p.1 * p.2.1) p.2.2),
        mul_comm p.2.2 (p.1 * p.2.1)]
    simp only
    rw [h1', h2']
  have hmatch : ∀ p ∈ A, G' p = F' ((fun q => (q.2.1 / q.2.2, q.2.2, q.1 / q.2.1)) p) := by
    intro p hp
    obtain ⟨hpS, hdvd, hevd⟩ := hAmem p hp
    obtain ⟨_, h2, _, _, _, _⟩ := hSmem p hpS
    have hdd : p.2.2 * (p.2.1 / p.2.2) = p.2.1 := Nat.mul_div_cancel' hevd
    have hnd : p.2.1 * (p.1 / p.2.1) = p.1 := Nat.mul_div_cancel' hdvd
    have hle : p.2.1 / p.2.2 * p.2.2 * (p.1 / p.2.1) ≤ K := by
      rw [mul_comm (p.2.1 / p.2.2) p.2.2, hdd, hnd]
      exact h2
    simp only [hF'def, ite_eq_left hle]
    rw [mul_comm (p.2.1 / p.2.2) p.2.2, hdd, hnd]
  have step3 : (∑ p ∈ A, G' p) = (∑ p ∈ B, F' p) := by
    refine Finset.sum_nbij' (fun q => (q.2.1 / q.2.2, q.2.2, q.1 / q.2.1))
      (fun q => (q.1 * q.2.1 * q.2.2, q.1 * q.2.1, q.2.1)) phiA psiB hpsiPhi hphiPsi hmatch
  have step4 : (∑ p ∈ B, F' p) = (∑ p ∈ B, H' p) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    simp only [hF'def]
    obtain ⟨_, c⟩ := hBmem p hp
    rw [ite_eq_left c]
  have step5 : (∑ p ∈ B, H' p) = (∑ p ∈ S, F' p) := by
    refine (Finset.sum_congr rfl (fun p hp => by
      simp only [hH'def, hF'def, ite_eq_left (hBmem p hp).2])).trans
      (Finset.sum_subset hBS (fun p hpS hpB => ?_))
    simp only [hF'def]
    rw [hBdef, Finset.mem_filter] at hpB
    rw [ite_eq_right (fun hc => hpB ⟨hpS, hc⟩)]
  have step6 : (∑ p ∈ S, F' p)
      = ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 K, F' (a, b, m) := by
    rw [hSdef]
    simp only [Finset.sum_product]
  have step7 : ∀ a ∈ Finset.Icc 1 K, ∀ b ∈ Finset.Icc 1 K,
      (∑ m ∈ Finset.Icc 1 K, F' (a, b, m))
        = ∑ m ∈ Finset.Icc 1 (K / (a * b)), G a b (a * b * m) := by
    intro a ha b hb
    have hab : 0 < a * b := Nat.mul_pos (by simp only [Finset.mem_Icc] at ha; omega)
      (by simp only [Finset.mem_Icc] at hb; omega)
    simp only [hF'def]
    have key1 : (∑ m ∈ Finset.Icc 1 K, (if a * b * m ≤ K then G a b (a * b * m) else 0))
        = ∑ m ∈ Finset.Icc 1 (K / (a * b)), (if a * b * m ≤ K then G a b (a * b * m) else 0) := by
      refine (Finset.sum_subset (Finset.Icc_subset_Icc_right (Nat.div_le_self K (a * b)))
        (fun m hm hm' => ?_)).symm
      simp only [Finset.mem_Icc] at hm hm'
      have hgt : K / (a * b) < m := by
        by_contra hc
        exact hm' ⟨hm.1, Nat.not_lt.mp hc⟩
      have h2 : ¬ (m * (a * b) ≤ K) := by
        intro hc
        exact absurd ((Nat.le_div_iff_mul_le hab).mpr hc) (Nat.not_le.mpr hgt)
      have h3 : ¬ (a * b * m ≤ K) := by
        intro hc
        rw [mul_comm (a * b) m] at hc
        exact h2 hc
      exact ite_eq_right h3
    have key2 : (∑ m ∈ Finset.Icc 1 (K / (a * b)),
        (if a * b * m ≤ K then G a b (a * b * m) else 0))
        = ∑ m ∈ Finset.Icc 1 (K / (a * b)), G a b (a * b * m) := by
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [Finset.mem_Icc] at hm
      have h1 : m * (a * b) ≤ K := (Nat.le_div_iff_mul_le hab).mp hm.2
      refine ite_eq_left ?_
      calc a * b * m ≤ m * (a * b) := by rw [mul_comm]
        _ ≤ K := h1
    rw [key1, key2]
  calc (∑ n ∈ Finset.Icc 1 K, ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, G (d / e) e n)
      = ∑ p ∈ S, F p := stepL
    _ = ∑ p ∈ A, F p := step1.symm
    _ = ∑ p ∈ A, G' p := step2
    _ = ∑ p ∈ B, F' p := step3
    _ = ∑ p ∈ B, H' p := step4
    _ = ∑ p ∈ S, F' p := step5
    _ = ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 K, F' (a, b, m) := step6
    _ = ∑ a ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 K, ∑ m ∈ Finset.Icc 1 (K / (a * b)),
          G a b (a * b * m) :=
          Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => step7 a ha b hb

/-- **Exakte Producer-Reduktion.** Fenster mit Träger in `[1, R]`, `X > R > 1`, `H = ⌊√(RX)⌋`:
`T_W(X) = −Σ_{a,b ≤ H} μ(a)μ(b)/(ab) · K_W(ab/X)` — ohne asymptotisches Restglied. -/
theorem producer_reduction (W : ℝ → ℂ) {R X : ℝ} (hR : 1 < R) (hX : R < X)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc 1 R → W y = 0) :
    T_W W X = -∑ a ∈ Finset.Icc 1 (Hcut R X), ∑ b ∈ Finset.Icc 1 (Hcut R X),
      μ a * μ b / ((a : ℂ) * (b : ℂ)) * vaughanK W ((a : ℝ) * (b : ℝ) / X) := by
  classical
  set H : ℕ := Hcut R X with hHdef
  set K : ℕ := ⌈R * X⌉₊ with hKdef
  -- Grundungleichungen
  have h0R : (0 : ℝ) < R := lt_trans (by norm_num) hR
  have h0X : (0 : ℝ) < X := lt_trans h0R hX
  obtain ⟨Hb1, Hb2⟩ := Hcut_bounds R X h0R h0X
  rw [← hHdef] at Hb1 Hb2
  have hceil : R * X ≤ (K : ℝ) := by
    rw [hKdef]
    exact Nat.le_ceil (R * X)
  have hKle : ((K : ℕ) : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ K
  have hRXleK1 : R * X ≤ ((K + 1 : ℕ) : ℝ) := le_trans hceil hKle
  have hXX : R * X < X * X := mul_lt_mul_of_pos_right hX h0X
  have hsqrtltX : Real.sqrt (R * X) < X := by
    have h : Real.sqrt (R * X) < Real.sqrt (X * X) :=
      Real.sqrt_lt_sqrt (le_of_lt (mul_pos h0R h0X)) hXX
    rwa [Real.sqrt_mul_self (le_of_lt h0X)] at h
  have hRXlt : R * X < ((H : ℝ) + 1) ^ 2 := by
    have hs : 0 < Real.sqrt (R * X) := Real.sqrt_pos.mpr (mul_pos h0R h0X)
    have h := sq_lt_sq' (a := Real.sqrt (R * X)) (b := ((H : ℝ) + 1)) (by linarith) Hb2
    rw [Real.sq_sqrt (le_of_lt (mul_pos h0R h0X))] at h
    exact h
  have hXleRX : (X : ℝ) ≤ R * X := by
    calc X = 1 * X := (one_mul X).symm
      _ ≤ R * X := mul_le_mul_of_nonneg_right (le_of_lt hR) (le_of_lt h0X)
  have hHleK1 : H ≤ K + 1 := by
    have hHle : (H : ℝ) ≤ ((K + 1 : ℕ) : ℝ) := by
      linarith [Hb1, hsqrtltX, hXleRX, hceil, hKle]
    exact_mod_cast hHle
  have hnIcc : ∀ n ∈ Finset.Icc 1 (K + 1), n ≠ 0 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    omega
  -- Schritt A: `T_W` als endliche Summe über `[1, K+1]`, Zerlegung pro Summand.
  rw [T_W_eq_sum_Icc W (R := R) (X := X) (N := K + 1) h0X
    (lt_of_le_of_lt hceil (by exact_mod_cast (show K < K + 1 from by omega))) hsupp]
  have stepA : ∀ n ∈ Finset.Icc 1 (K + 1),
      μ n / (n : ℂ) * W ((n : ℝ) / X)
        = -(dconv (dconv (μLe H) (μLe H)) done n / (n : ℂ) * W ((n : ℝ) / X)) := by
    intro n hn
    have hn0 := hnIcc n hn
    rw [moebius_decomposition H n]
    have hcast0 : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hn0
    have hsplit' : ((2 * μLe H n - dconv (dconv (μLe H) (μLe H)) done n
          + dconv (dconv (μGt H) (μGt H)) done n) : ℂ) / (n : ℂ) * W ((n : ℝ) / X)
        = 2 * μLe H n / (n : ℂ) * W ((n : ℝ) / X)
          - dconv (dconv (μLe H) (μLe H)) done n / (n : ℂ) * W ((n : ℝ) / X)
          + dconv (dconv (μGt H) (μGt H)) done n / (n : ℂ) * W ((n : ℝ) / X) := by
      field_simp [hcast0]
    rw [hsplit']
    have hzero1 : 2 * μLe H n / (n : ℂ) * W ((n : ℝ) / X) = 0 := by
      by_cases hnH : n ≤ H
      · have hnx : (n : ℝ) / X < 1 := by
          have hncast : (n : ℝ) ≤ (H : ℝ) := by exact_mod_cast hnH
          rw [div_lt_iff₀ h0X]
          linarith
        rw [hsupp ((n : ℝ) / X) (by
          simp only [Set.mem_Icc, not_and_or]
          exact Or.inl (by linarith)), mul_zero]
      · simp only [μLe_vanishes H n (Nat.not_le.mp hnH), mul_zero, zero_div, zero_mul]
    have hzero3 : dconv (dconv (μGt H) (μGt H)) done n / (n : ℂ) * W ((n : ℝ) / X) = 0 := by
      by_cases hRXn : R * X < n
      · rw [hsupp ((n : ℝ) / X) (by
          simp only [Set.mem_Icc, not_and_or]
          have hgt : R < (n : ℝ) / X := (lt_div_iff₀ h0X).mpr hRXn
          exact Or.inr (by linarith)), mul_zero]
      · have hnl : (n : ℝ) ≤ R * X := le_of_not_gt hRXn
        have hnH2 : n < (H + 1) ^ 2 := by
          have h : (n : ℝ) < ((H : ℝ) + 1) ^ 2 := by linarith
          exact_mod_cast h
        simp only [tail_vanishes H n hnH2, zero_div, zero_mul]
    rw [hzero1, hzero3, zero_sub, add_zero]
  rw [Finset.sum_congr rfl (fun n hn => stepA n hn), Finset.sum_neg_distrib]
  -- Schritt B: Doppeldivisorensumme als Dreifachsumme.
  set Gfun : ℕ → ℕ → ℕ → ℂ :=
    fun a b m => μLe H b * μLe H a / (m : ℂ) * W ((m : ℝ) / X) with hGfundef
  have hMM : ∀ n ∈ Finset.Icc 1 (K + 1),
      dconv (dconv (μLe H) (μLe H)) done n / (n : ℂ) * W ((n : ℝ) / X)
        = ∑ d ∈ n.divisors, ∑ e ∈ d.divisors, Gfun (d / e) e n := by
    intro n hn
    have hn0 := hnIcc n hn
    rw [dconv_done_expand (μLe H) (μLe H) hn0]
    simp only [Finset.sum_div, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => rfl
  rw [Finset.sum_congr rfl (fun n hn => hMM n hn), reindex_triple (K + 1) Gfun]
  -- Schritt C: Einschränkung der äußeren Summen auf `a, b ≤ H`.
  have hab1 : (∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 (K + 1),
        ∑ m ∈ Finset.Icc 1 ((K + 1) / (a * b)), Gfun a b (a * b * m))
      = ∑ a ∈ Finset.Icc 1 (K + 1), ∑ b ∈ Finset.Icc 1 (K + 1),
        ∑ m ∈ Finset.Icc 1 ((K + 1) / (a * b)), Gfun a b (a * b * m) := by
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hHleK1) (fun a ha ha' => ?_)
    have hHa : H < a := by
      simp only [Finset.mem_Icc] at ha ha'
      omega
    simp only [hGfundef, μLe_vanishes H a hHa, mul_zero, zero_div, zero_mul,
      Finset.sum_const_zero]
  rw [← hab1]
  -- Schritt D: innere m-Summe = `vaughanK`.
  refine congrArg Neg.neg (Finset.sum_congr rfl fun a ha => ?_)
  have hab2a : (∑ b ∈ Finset.Icc 1 (K + 1), ∑ m ∈ Finset.Icc 1 ((K + 1) / (a * b)),
      Gfun a b (a * b * m))
    = ∑ b ∈ Finset.Icc 1 H, ∑ m ∈ Finset.Icc 1 ((K + 1) / (a * b)), Gfun a b (a * b * m) := by
    refine (Finset.sum_subset (Finset.Icc_subset_Icc_right hHleK1) (fun b hb hb' => ?_)).symm
    have hHb : H < b := by
      simp only [Finset.mem_Icc] at hb hb'
      omega
    simp only [hGfundef, μLe_vanishes H b hHb, zero_mul, zero_div, Finset.sum_const_zero]
  rw [hab2a]
  refine Finset.sum_congr rfl fun b hb => ?_
  simp only [Finset.mem_Icc] at ha hb
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha.1
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb.1
  have ha0 : (0 : ℝ) < a := lt_of_lt_of_le (by norm_num) ha1
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le (by norm_num) hb1
  have habr : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha0 hb0
  have haNat : (0 : ℕ) < a := by omega
  have hbNat : (0 : ℕ) < b := by omega
  have hy : (0 : ℝ) < (a : ℝ) * (b : ℝ) / X := div_pos habr h0X
  have hXne : (X : ℝ) ≠ 0 := ne_of_gt h0X
  have hN' : R / ((a : ℝ) * (b : ℝ) / X) < (((K + 1) / (a * b) : ℕ) : ℝ) + 1 := by
    have hquot : R / ((a : ℝ) * (b : ℝ) / X) = R * X / ((a : ℝ) * (b : ℝ)) := by field_simp
    have hlt1 : R * X / ((a : ℝ) * (b : ℝ)) < ((K + 1 : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ)) := by
      rw [div_lt_div_iff₀ habr habr]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt hceil
        (by exact_mod_cast (show K < K + 1 from by omega))) habr
    have hKab : (K + 1 : ℕ) < (((K + 1) / (a * b) : ℕ) + 1) * (a * b) := by
      have hd : (K + 1) / (a * b) * (a * b) + (K + 1) % (a * b) = K + 1 :=
        Nat.div_add_mod' _ _
      have hr : (K + 1) % (a * b) < a * b := Nat.mod_lt _ (Nat.mul_pos haNat hbNat)
      calc K + 1
          = (K + 1) / (a * b) * (a * b) + (K + 1) % (a * b) := hd.symm
        _ < (K + 1) / (a * b) * (a * b) + (a * b) :=
            Nat.add_lt_add_left hr ((K + 1) / (a * b) * (a * b))
        _ = ((K + 1) / (a * b) + 1) * (a * b) := by ring
    have hlt2 : ((K + 1 : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ))
        < (((K + 1) / (a * b) : ℕ) : ℝ) + 1 := by
      rw [div_lt_iff₀ habr]
      exact_mod_cast hKab
    calc R / ((a : ℝ) * (b : ℝ) / X) = R * X / ((a : ℝ) * (b : ℝ)) := hquot
      _ < ((K + 1 : ℕ) : ℝ) / ((a : ℝ) * (b : ℝ)) := hlt1
      _ < (((K + 1) / (a * b) : ℕ) : ℝ) + 1 := hlt2
  have key : ∀ m ∈ Finset.Icc 1 ((K + 1) / (a * b)),
      Gfun a b (a * b * m)
        = (μ a * μ b / ((a : ℂ) * (b : ℂ)))
            * (W ((m : ℝ) * ((a : ℝ) * (b : ℝ) / X)) / (m : ℂ)) := by
    intro m hm
    simp only [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    have hμa : μLe H a = μ a := by rw [μLe, ite_eq_left ha.2]
    have hμb : μLe H b = μ b := by rw [μLe, ite_eq_left hb.2]
    have hca : ((a : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show a ≠ 0 from by omega)
    have hcb : ((b : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show b ≠ 0 from by omega)
    have hcm : ((m : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hm0
    have harg : (((a * b * m : ℕ) : ℝ)) / X = (m : ℝ) * ((a : ℝ) * (b : ℝ) / X) := by
      push_cast
      field_simp [hXne]
    simp only [hGfundef, hμa, hμb, harg]
    push_cast
    field_simp [hca, hcb, hcm]
  rw [vaughanK_eq_sum_Icc' W (R := R) (y := (a : ℝ) * (b : ℝ) / X)
    (N := (K + 1) / (a * b)) hy hN' hsupp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m hm => key m hm

end RH.ProducerReduction
