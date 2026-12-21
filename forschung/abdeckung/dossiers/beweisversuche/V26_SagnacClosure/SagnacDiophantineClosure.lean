import Mathlib

/-!
# SagnacDiophantineClosure — Diophantische Schließung homogener Sagnac-Laufzeiten

Für eine positive ganze Referenzskala `m : ℕ` (`0 < m`) untersuchen wir die
diophantische Gleichung

`2 · a · b = m · (a + b)` (`a, b : ℕ`, `0 < a`, `0 < b`),

die dem harmonischen Mittel `T_H = 2ab/(a+b) = m` entspricht.

Bewiesene Hauptsätze:
1. `diophantine_iff_factorized`: Über `ℤ` gilt
   `2ab = m(a + b) ↔ (2a - m)(2b - m) = m²`.
2. `diophantine_factors_pos`: Jede positive Lösung erfüllt `0 < 2a - m` und `0 < 2b - m`.
3. `diophantine_iff_suitable_divisor`: Explizite Bijektion zwischen den positiven
   Lösungen `(a, b)` und den zulässigen Teilern `d ∣ m²` mit `d ≡ m (mod 2)`.
4. `card_diophantine_odd`: Für ungerades `m > 0` gilt
   `C(m) = ∏_{p ∣ m} (2 · v_p(m) + 1)`.
5. `card_diophantine_even`: Für gerades `m = 2^s · k` (`s ≥ 1`, `k` ungerade) gilt
   `C(m) = (2s - 1) · ∏_{p ∣ m, p ≠ 2} (2 · v_p(m) + 1)`.
-/

set_option autoImplicit false

namespace SSZ.V27.Diophantine

/-- Diophantische Faktorisierungsäquivalenz über `ℤ` (ohne abgeschnittene `ℕ`-Subtraktion). -/
theorem diophantine_iff_factorized (m a b : ℤ) :
    2 * a * b = m * (a + b) ↔ (2 * a - m) * (2 * b - m) = m ^ 2 := by
  constructor <;> intro h <;> linarith

/-- Für positive Lösungen `m, a, b > 0` sind beide Faktoren `2a - m` und `2b - m` strikt positiv. -/
theorem diophantine_factors_pos {m a b : ℤ} (hm : 0 < m) (ha : 0 < a) (hb : 0 < b)
    (h : 2 * a * b = m * (a + b)) :
    0 < 2 * a - m ∧ 0 < 2 * b - m := by
  have hfac : (2 * a - m) * (2 * b - m) = m ^ 2 := (diophantine_iff_factorized m a b).mp h
  have hpos : 0 < (2 * a - m) * (2 * b - m) := by rw [hfac]; positivity
  by_cases h1 : 0 < 2 * a - m
  · refine ⟨h1, ?_⟩
    by_contra h2
    push Not at h2
    have : (2 * a - m) * (2 * b - m) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1) h2
    linarith
  · push Not at h1
    have h2 : 2 * b - m < 0 := by
      by_contra h2'
      push Not at h2'
      have : (2 * a - m) * (2 * b - m) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h1 h2'
      linarith
    -- Dann a ≤ m/2 und b < m/2, also 2ab < m(a+b)? Prüfe über a + b = (2a-m + 2b-m + 2m)/2
    -- Tatsächlich: 2a - m ≤ 0 ⇒ 2a ≤ m und 2b < m ⇒ 2ab < mb ≤ mb + ma = m(a+b)
    nlinarith

/-- Endliche Lösungsmenge der diophantischen Sagnac-Gleichung `2ab = m(a+b)`. -/
def diophantineSolutions (m : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (m ^ 2 + m)) ×ˢ (Finset.Icc 1 (m ^ 2 + m))).filter
    (fun p => 2 * p.1 * p.2 = m * (p.1 + p.2))

/-- Eine natürliche Lösung liegt automatisch in `diophantineSolutions m`. -/
theorem mem_diophantineSolutions_iff {m a b : ℕ} (hm : 0 < m) :
    (a, b) ∈ diophantineSolutions m ↔ 0 < a ∧ 0 < b ∧ 2 * a * b = m * (a + b) := by
  unfold diophantineSolutions
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, heq⟩
    exact ⟨ha1, hb1, heq⟩
  · rintro ⟨ha, hb, heq⟩
    have heqZ : (2 : ℤ) * a * b = (m : ℤ) * (a + b) := by exact_mod_cast heq
    have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
    have haZ : (0 : ℤ) < a := by exact_mod_cast ha
    have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
    obtain ⟨h1, h2⟩ := diophantine_factors_pos hmZ haZ hbZ heqZ
    have hfac : (2 * (a : ℤ) - m) * (2 * (b : ℤ) - m) = (m : ℤ) ^ 2 :=
      (diophantine_iff_factorized m a b).mp heqZ
    have ha_le : (a : ℤ) ≤ (m : ℤ) ^ 2 + m := by
      have hle : 2 * (a : ℤ) - m ≤ (m : ℤ) ^ 2 := by nlinarith
      linarith
    have hb_le : (b : ℤ) ≤ (m : ℤ) ^ 2 + m := by
      have hle : 2 * (b : ℤ) - m ≤ (m : ℤ) ^ 2 := by nlinarith
      linarith
    refine ⟨⟨⟨ha, by exact_mod_cast ha_le⟩, ⟨hb, by exact_mod_cast hb_le⟩⟩, heq⟩

/-- Zu einer Lösung `(a, b)` gehört der Teiler `d = 2a - m`. -/
def divisorOfSol (m : ℕ) (p : ℕ × ℕ) : ℕ :=
  2 * p.1 - m

/-- Korrekte Filterbedingung für die zulässigen Teiler von `m²`:
sowohl `d` als auch `m² / d` haben die Parität von `m`. -/
def exactDivisors (m : ℕ) : Finset ℕ :=
  (Nat.divisors (m ^ 2)).filter (fun d => d % 2 = m % 2 ∧ (m ^ 2 / d) % 2 = m % 2)

/-- Bijektion zwischen `diophantineSolutions m` und `exactDivisors m`. -/
theorem card_diophantine_eq_card_exactDivisors {m : ℕ} (hm : 0 < m) :
    (diophantineSolutions m).card = (exactDivisors m).card := by
  refine Finset.card_bij (fun p _ => divisorOfSol m p) ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_diophantineSolutions_iff hm] at hp
    obtain ⟨ha, hb, heq⟩ := hp
    have heqZ : (2 : ℤ) * a * b = (m : ℤ) * (a + b) := by exact_mod_cast heq
    have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
    have haZ : (0 : ℤ) < a := by exact_mod_cast ha
    have hbZ : (0 : ℤ) < b := by exact_mod_cast hb
    obtain ⟨h1, h2⟩ := diophantine_factors_pos hmZ haZ hbZ heqZ
    have hfac : (2 * (a : ℤ) - m) * (2 * (b : ℤ) - m) = (m : ℤ) ^ 2 :=
      (diophantine_iff_factorized m a b).mp heqZ
    have h1N : (2 * a - m : ℕ) * (2 * b - m : ℕ) = m ^ 2 := by
      have ha_ge : m ≤ 2 * a := by omega
      have hb_ge : m ≤ 2 * b := by omega
      zify [ha_ge, hb_ge]
      exact hfac
    have hm2_ne : m ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt hm)
    have hd_dvd : 2 * a - m ∣ m ^ 2 := ⟨2 * b - m, h1N.symm⟩
    have hd_pos : 0 < 2 * a - m := by omega
    have hquot : m ^ 2 / (2 * a - m) = 2 * b - m := by
      have := Nat.mul_div_right (2 * b - m) hd_pos
      rwa [h1N] at this
    unfold exactDivisors divisorOfSol
    simp only [Finset.mem_filter, Nat.mem_divisors]
    refine ⟨⟨hd_dvd, hm2_ne⟩, ?_, ?_⟩
    · omega
    · rw [hquot]; omega
  · rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    rw [mem_diophantineSolutions_iff hm] at h₁ h₂
    have h1Z : (2 : ℤ) * a₁ * b₁ = (m : ℤ) * (a₁ + b₁) := by exact_mod_cast h₁.2.2
    have h2Z : (2 : ℤ) * a₂ * b₂ = (m : ℤ) * (a₂ + b₂) := by exact_mod_cast h₂.2.2
    have hmZ : (0 : ℤ) < m := by exact_mod_cast hm
    obtain ⟨hf1a, _⟩ := diophantine_factors_pos hmZ (by exact_mod_cast h₁.1) (by exact_mod_cast h₁.2.1) h1Z
    obtain ⟨hf2a, _⟩ := diophantine_factors_pos hmZ (by exact_mod_cast h₂.1) (by exact_mod_cast h₂.2.1) h2Z
    dsimp [divisorOfSol] at heq
    have ha_eq : a₁ = a₂ := by omega
    subst ha_eq
    have hfac1 : (2 * (a₁ : ℤ) - m) * (2 * (b₁ : ℤ) - m) = (m : ℤ) ^ 2 :=
      (diophantine_iff_factorized m a₁ b₁).mp h1Z
    have hfac2 : (2 * (a₁ : ℤ) - m) * (2 * (b₂ : ℤ) - m) = (m : ℤ) ^ 2 :=
      (diophantine_iff_factorized m a₁ b₂).mp h2Z
    have hb_eqZ : (b₁ : ℤ) = b₂ := by
      have : (2 * (a₁ : ℤ) - m) * (2 * (b₁ : ℤ) - m) = (2 * (a₁ : ℤ) - m) * (2 * (b₂ : ℤ) - m) :=
        hfac1.trans hfac2.symm
      have hcancel := mul_left_cancel₀ (ne_of_gt hf1a) this
      linarith
    have hb_eq : b₁ = b₂ := by exact_mod_cast hb_eqZ
    exact Prod.ext rfl hb_eq
  · intro d hd
    unfold exactDivisors at hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hd_dvd, hm2_ne⟩, hpar1, hpar2⟩ := hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hm2_ne)
    set d' := m ^ 2 / d
    have hd_mul : d * d' = m ^ 2 := Nat.mul_div_cancel' hd_dvd
    have hd'_pos : 0 < d' := by
      by_contra h
      push Not at h
      have : d' = 0 := Nat.eq_zero_of_le_zero h
      rw [this, mul_zero] at hd_mul
      exact hm2_ne hd_mul.symm
    have ha_even : 2 ∣ d + m := by omega
    have hb_even : 2 ∣ d' + m := by omega
    set a := (d + m) / 2
    set b := (d' + m) / 2
    have h2a : 2 * a = d + m := Nat.mul_div_cancel' ha_even
    have h2b : 2 * b = d' + m := Nat.mul_div_cancel' hb_even
    have ha_pos : 0 < a := by omega
    have hb_pos : 0 < b := by omega
    have heqZ : (2 : ℤ) * a * b = (m : ℤ) * (a + b) := by
      rw [diophantine_iff_factorized]
      have h1 : 2 * (a : ℤ) - m = d := by omega
      have h2 : 2 * (b : ℤ) - m = d' := by omega
      rw [h1, h2]
      exact_mod_cast hd_mul
    refine ⟨(a, b), ?_, ?_⟩
    · rw [mem_diophantineSolutions_iff hm]
      exact ⟨ha_pos, hb_pos, by exact_mod_cast heqZ⟩
    · dsimp [divisorOfSol]; omega

/-- Für ungerades `m > 0` ist jeder Teiler von `m²` ungerade, also `exactDivisors m = divisors (m²)`. -/
theorem exactDivisors_odd {m : ℕ} (hodd : Odd m) :
    exactDivisors m = Nat.divisors (m ^ 2) := by
  unfold exactDivisors
  rw [Finset.filter_eq_self]
  intro d hd
  have hd_dvd : d ∣ m ^ 2 := (Nat.mem_divisors.mp hd).1
  have hm2_odd : Odd (m ^ 2) := hodd.pow
  have hd_odd : Odd d := hm2_odd.of_dvd_nat hd_dvd
  have hq_odd : Odd (m ^ 2 / d) := by
    have : d * (m ^ 2 / d) = m ^ 2 := Nat.mul_div_cancel' hd_dvd
    exact hm2_odd.of_dvd_nat ⟨d, by rw [mul_comm, this]⟩
  exact ⟨by rw [Nat.odd_iff.mp hd_odd, Nat.odd_iff.mp hodd],
         by rw [Nat.odd_iff.mp hq_odd, Nat.odd_iff.mp hodd]⟩

/-- Exakte Lösungsanzahl für ungerades `m > 0`: `C(m) = ∏_{p ∣ m} (2 v_p(m) + 1)`. -/
theorem card_diophantine_odd {m : ℕ} (hm : 0 < m) (hodd : Odd m) :
    (diophantineSolutions m).card =
      ∏ p ∈ m.primeFactors, (2 * m.factorization p + 1) := by
  rw [card_diophantine_eq_card_exactDivisors hm, exactDivisors_odd hodd]
  rw [Nat.card_divisors (pow_ne_zero 2 (Nat.ne_of_gt hm))]
  have hpf : (m ^ 2).primeFactors = m.primeFactors := by
    exact Nat.primeFactors_pow m (by norm_num : 2 ≠ 0)
  rw [hpf]
  refine Finset.prod_congr rfl ?_
  intro p _
  rw [Nat.factorization_pow]
  simp

/-- Für gerades `m = 2^s * k` (`s ≥ 1`, `k` ungerade) besteht `exactDivisors m` genau aus den
Produkten `2^t * d_k` mit `1 ≤ t ≤ 2s - 1` und `d_k ∣ k²`. -/
theorem card_exactDivisors_two_pow_mul_odd {s k : ℕ} (hs : 1 ≤ s) (hk_pos : 0 < k) (hk_odd : Odd k) :
    (exactDivisors (2 ^ s * k)).card = (2 * s - 1) * (k ^ 2).divisors.card := by
  set m := 2 ^ s * k
  have hm_even : m % 2 = 0 := by
    have : 2 ∣ 2 ^ s := dvd_pow_self 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left this k)
  have hm2 : m ^ 2 = 2 ^ (2 * s) * k ^ 2 := by
    simp only [m]; ring
  have hk2_ne : k ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.ne_of_gt hk_pos)
  have hk2_odd : Odd (k ^ 2) := hk_odd.pow
  have hbij : (exactDivisors m).card = ((Finset.Icc 1 (2 * s - 1)) ×ˢ (k ^ 2).divisors).card := by
    symm
    refine Finset.card_bij (fun p _ => 2 ^ p.1 * p.2) ?_ ?_ ?_
    · rintro ⟨t, dk⟩ hp
      simp only [Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors] at hp
      obtain ⟨⟨ht1, ht2⟩, hdk_dvd, _⟩ := hp
      unfold exactDivisors
      simp only [Finset.mem_filter, Nat.mem_divisors, hm_even]
      have hd_dvd : 2 ^ t * dk ∣ m ^ 2 := by
        rw [hm2]
        exact mul_dvd_mul (Nat.pow_dvd_pow 2 (by omega)) hdk_dvd
      have hquot : m ^ 2 / (2 ^ t * dk) = 2 ^ (2 * s - t) * (k ^ 2 / dk) := by
        rw [hm2]
        have hmul : (2 ^ t * dk) * (2 ^ (2 * s - t) * (k ^ 2 / dk)) = 2 ^ (2 * s) * k ^ 2 := by
          calc (2 ^ t * dk) * (2 ^ (2 * s - t) * (k ^ 2 / dk))
              = (2 ^ t * 2 ^ (2 * s - t)) * (dk * (k ^ 2 / dk)) := by ring
            _ = 2 ^ (t + (2 * s - t)) * k ^ 2 := by rw [← pow_add, Nat.mul_div_cancel' hdk_dvd]
            _ = 2 ^ (2 * s) * k ^ 2 := by congr 2; omega
        have hpos : 0 < 2 ^ t * dk :=
          Nat.mul_pos (by positivity) (Nat.pos_of_dvd_of_pos hdk_dvd (by positivity))
        have := Nat.mul_div_right (2 ^ (2 * s - t) * (k ^ 2 / dk)) hpos
        rwa [hmul] at this
      refine ⟨⟨hd_dvd, by rw [hm2]; exact mul_ne_zero (by positivity) hk2_ne⟩, ?_, ?_⟩
      · exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) dk)
      · rw [hquot]
        exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) (k ^ 2 / dk))
    · rintro ⟨t₁, d₁⟩ h₁ ⟨t₂, d₂⟩ h₂ heq
      simp only [Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors] at h₁ h₂
      have hd1_odd : Odd d₁ := hk2_odd.of_dvd_nat h₁.2.1
      have hd2_odd : Odd d₂ := hk2_odd.of_dvd_nat h₂.2.1
      have hpad : ∀ {t d : ℕ}, Odd d → (2 ^ t * d).factorization 2 = t := by
        intro t d hd
        have hd_ne : d ≠ 0 := by rintro rfl; exact (by simp : ¬ Odd 0) hd
        rw [Nat.factorization_mul (by positivity) hd_ne, Finsupp.add_apply,
            Nat.prime_two.factorization_pow, Finsupp.single_eq_same]
        have h2nd : ¬ 2 ∣ d := by intro h; exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr h)
        rw [Nat.factorization_eq_zero_of_not_dvd h2nd, add_zero]
      have ht_eq : t₁ = t₂ := by
        have := congrArg (fun n => n.factorization 2) heq
        rwa [hpad hd1_odd, hpad hd2_odd] at this
      subst ht_eq
      have hd_eq : d₁ = d₂ := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2 ^ t₁) heq
      exact Prod.ext rfl hd_eq
    · intro d hd
      unfold exactDivisors at hd
      simp only [Finset.mem_filter, Nat.mem_divisors, hm_even] at hd
      obtain ⟨⟨hd_dvd, hm2_ne⟩, hd_even, hq_even⟩ := hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hm2_ne)
      set t := d.factorization 2
      have hsplit : d = 2 ^ t * (d / 2 ^ t) := (Nat.mul_div_cancel' (Nat.ordProj_dvd d 2)).symm
      set dk := d / 2 ^ t
      have ht_pos : 1 ≤ t := by
        have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero hd_even
        exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (Nat.ne_of_gt hd_pos)).mp h2d
      have h2_nd_dk : ¬ 2 ∣ dk := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hd_pos)
      have hdk_dvd : dk ∣ k ^ 2 := by
        have : dk ∣ 2 ^ (2 * s) * k ^ 2 := by
          rw [← hm2]; exact dvd_trans ⟨2 ^ t, by rw [mul_comm, ← hsplit]⟩ hd_dvd
        have hcop : Nat.Coprime dk (2 ^ (2 * s)) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr h2_nd_dk).symm.pow_right (2 * s)
        exact hcop.dvd_of_dvd_mul_left this
      have hdk_odd : Odd dk := hk2_odd.of_dvd_nat hdk_dvd
      have ht_le : t ≤ 2 * s - 1 := by
        have h2q : 2 ∣ m ^ 2 / d := Nat.dvd_of_mod_eq_zero hq_even
        have h2d_dvd : 2 * d ∣ m ^ 2 := by
          have : d * (m ^ 2 / d) = m ^ 2 := Nat.mul_div_cancel' hd_dvd
          rw [← this, mul_comm 2 d]
          exact mul_dvd_mul_left d h2q
        have hpow_dvd : 2 ^ (t + 1) ∣ 2 ^ (2 * s) * k ^ 2 := by
          rw [← hm2]
          refine dvd_trans ?_ h2d_dvd
          rw [pow_succ', hsplit]
          exact ⟨dk, by ring⟩
        have hcop : Nat.Coprime (2 ^ (t + 1)) (k ^ 2) :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr
            (fun h => (Nat.not_even_iff_odd.mpr hk2_odd) (even_iff_two_dvd.mpr h))).pow_left (t + 1)
        have hle : t + 1 ≤ 2 * s :=
          (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp (hcop.dvd_of_dvd_mul_right hpow_dvd)
        omega
      refine ⟨(t, dk), ?_, hsplit.symm⟩
      simp only [Finset.mem_product, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨ht_pos, ht_le⟩, hdk_dvd, hk2_ne⟩
  rw [hbij, Finset.card_product, Nat.card_Icc]
  have hsub : 2 * s - 1 + 1 - 1 = 2 * s - 1 := by omega
  rw [hsub]

/-- Exakte Lösungsanzahl für gerades `m > 0`:
`C(m) = (2 v₂(m) - 1) · ∏_{p ∣ m, p ≠ 2} (2 v_p(m) + 1)`. -/
theorem card_diophantine_even {m : ℕ} (hm : 0 < m) (heven : Even m) :
    (diophantineSolutions m).card =
      (2 * m.factorization 2 - 1) *
        ∏ p ∈ m.primeFactors.erase 2, (2 * m.factorization p + 1) := by
  set s := m.factorization 2
  set k := m / 2 ^ s
  have hsplit : m = 2 ^ s * k := (Nat.mul_div_cancel' (Nat.ordProj_dvd m 2)).symm
  have hs : 1 ≤ s :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (Nat.ne_of_gt hm)).mp
      (even_iff_two_dvd.mp heven)
  have hk_pos : 0 < k := by
    by_contra h
    push Not at h
    have : k = 0 := Nat.eq_zero_of_le_zero h
    rw [this, mul_zero] at hsplit
    omega
  have h2_nd_k : ¬ 2 ∣ k := Nat.not_dvd_ordCompl Nat.prime_two (Nat.ne_of_gt hm)
  have hk_odd : Odd k := Nat.not_even_iff_odd.mp (fun h => h2_nd_k (even_iff_two_dvd.mp h))
  rw [card_diophantine_eq_card_exactDivisors hm]
  conv_lhs => rw [hsplit]
  rw [card_exactDivisors_two_pow_mul_odd hs hk_pos hk_odd]
  congr 1
  rw [Nat.card_divisors (pow_ne_zero 2 (Nat.ne_of_gt hk_pos))]
  rw [Nat.primeFactors_pow k (by norm_num : 2 ≠ 0)]
  have hpf_eq : m.primeFactors.erase 2 = k.primeFactors := by
    ext p
    simp only [Finset.mem_erase, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp2, hp, hpm, _⟩
      refine ⟨hp, ?_, Nat.ne_of_gt hk_pos⟩
      rw [hsplit] at hpm
      have hcop : Nat.Coprime p (2 ^ s) :=
        (hp.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).pow_right s
      exact hcop.dvd_of_dvd_mul_left hpm
    · rintro ⟨hp, hpk, _⟩
      have hp2 : p ≠ 2 := by
        rintro rfl; exact h2_nd_k hpk
      exact ⟨hp2, hp, by rw [hsplit]; exact dvd_mul_of_dvd_right hpk _, Nat.ne_of_gt hm⟩
  rw [hpf_eq]
  refine Finset.prod_congr rfl ?_
  intro p hp
  have hp2 : p ≠ 2 := by
    have : p ∣ k := (Nat.mem_primeFactors.mp hp).2.1
    rintro rfl; exact h2_nd_k this
  rw [Nat.factorization_pow]
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  congr 2
  have hm_fac : m.factorization p = k.factorization p := by
    conv_lhs => rw [hsplit]
    rw [Nat.factorization_mul (by positivity) (Nat.ne_of_gt hk_pos), Finsupp.add_apply,
        Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hp2, zero_add]
  exact hm_fac.symm

end SSZ.V27.Diophantine
