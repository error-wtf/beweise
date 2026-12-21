import GoldenPhaseCatMap

/-!
# Exakte Segmentierungsperioden (Teil 2 des Auftrags GOLDEN PHASE DYNAMICS & ARNOLD CAT MAP CLOSURE)

Für ein Raster mit `N = F_{2m}` Segmenten pro Richtung (`m ≥ 2`) gilt für die Arnold-Cat-Map `M`
auf dem diskreten Gitter `(ℤ/N)²`:

* `M^m ≡ F_{2m−1}·I (mod N)` und `F_{2m−1}² ≡ 1 (mod N)`, also `M^{2m} ≡ I (mod N)`;
* die globale Matrixperiode ist **exakt** `2m` (kein `1 ≤ k < 2m` mit `M^k ≡ I`);
* der Fibonacci-Operator `Q` hat modulo `F_{2m}` die Periode `4m`;
* der Punkt `(1,0)` kehrt erst nach `2m` Schritten zurück, der Ursprung sofort: globale Matrixperioden
  und individuelle Punktperioden sind zu unterscheiden (Beispiel auf dem 144er-Raster).

Alle Aussagen sind ganzzahlige Kongruenzen, ausgedrückt in `ZMod N`.
-/

open Matrix Real

namespace CarmenCore.V25

/-- Cat-Map modulo `N`. -/
def catMZ (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) := catM.map (fun x : ℤ => (x : ZMod N))

/-- Fibonacci-Operator modulo `N`. -/
def fibQZ (N : ℕ) : Matrix (Fin 2) (Fin 2) (ZMod N) := fibQ.map (fun x : ℤ => (x : ZMod N))

/-- In einem beliebigen Ring gilt `Q^{n+1} = F_{n+1}·Q + F_n·I`, sobald `Q² = Q + I`. -/
theorem fibQ_pow_fib_gen {R : Type*} [Ring R] (Q : Matrix (Fin 2) (Fin 2) R)
    (hQ : Q * Q = Q + 1) (n : ℕ) :
    Q ^ (n + 1) = (Nat.fib (n + 1) : R) • Q + (Nat.fib n : R) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  induction n with
  | zero => simp [Nat.fib]
  | succ n ih =>
    rw [show ((n : ℕ) + 2) = n + 1 + 1 from rfl, pow_succ, ih]
    simp only [Matrix.add_mul, smul_mul_assoc, hQ, Matrix.one_mul, smul_add,
      add_smul, Nat.fib_add_two (n := n), Nat.add_comm (Nat.fib n) (Nat.fib (n + 1)),
      Nat.cast_add]
    abel

/-- `Q^{k} = F_{k}·Q + F_{k−1}·I` (`k ≥ 1`). -/
theorem fibQ_pow_fib (k : ℕ) (hk : 1 ≤ k) :
    fibQ ^ k = (Nat.fib k : ℤ) • fibQ + (Nat.fib (k - 1) : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact fibQ_pow_fib_gen fibQ fibQ_sq n

/-- `M^{k+1}` in Fibonacci-Zahlen, modulo `N`. -/
theorem catMZ_pow (N : ℕ) (k : ℕ) :
    catMZ N ^ (k + 1) =
      !![(Nat.fib (2 * k + 3) : ZMod N), (Nat.fib (2 * k + 2) : ZMod N); (Nat.fib (2 * k + 2) : ZMod N), (Nat.fib (2 * k + 1) : ZMod N)] := by
  rw [show catMZ N = RingHom.mapMatrix (Int.castRingHom (ZMod N)) catM from rfl, ← map_pow, catM_pow]
  ext i j
  all_goals fin_cases i
  all_goals fin_cases j
  all_goals simp [RingHom.mapMatrix_apply, Matrix.map_apply, Int.cast_natCast]

/-- Eintrag `(0,1)` von `M^t` modulo `N` für `t ≥ 1`. -/
theorem catMZ_pow_offdiag (N t : ℕ) (ht : 1 ≤ t) :
    (catMZ N ^ t) 0 1 = ((Nat.fib (2 * t) : ℕ) : ZMod N) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [show ((2 : ℕ) * (n + 1)) = 2 * n + 2 from by omega, catMZ_pow N n]
  simp

/-- Eintrag `(1,0)` von `M^t` modulo `N` für `t ≥ 1`. -/
theorem catMZ_pow_col10 (N t : ℕ) (ht : 1 ≤ t) :
    (catMZ N ^ t) 1 0 = ((Nat.fib (2 * t) : ℕ) : ZMod N) := by
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 1 := ⟨t - 1, by omega⟩
  rw [show ((2 : ℕ) * (n + 1)) = 2 * n + 2 from by omega, catMZ_pow N n]
  simp

/-- `F_{2m−1}` ist nicht `1` modulo `F_{2m}` für `m ≥ 2`. -/
theorem fibZ_ne_one (m : ℕ) (hm : 2 ≤ m) :
    ((Nat.fib (2 * m - 1) : ℕ) : ZMod (Nat.fib (2 * m))) ≠ 1 := by
  intro h
  have hconv : ((Nat.fib (2 * m - 1) : ℕ) : ZMod (Nat.fib (2 * m))) =
      ((1 : ℕ) : ZMod (Nat.fib (2 * m))) := by
    rw [h, Nat.cast_one]
  have hlt1 : 1 < Nat.fib (2 * m - 1) := by
    have h2 := (Nat.fib_lt_fib (by norm_num : (2 : ℕ) ≤ 2)).mpr (show (2 : ℕ) < 2 * m - 1 by omega)
    have h21 : Nat.fib 2 = 1 := rfl
    omega
  have hlt2 : Nat.fib (2 * m - 1) < Nat.fib (2 * m) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
  have hdvd : Nat.fib (2 * m) ∣ Nat.fib (2 * m - 1) - 1 :=
    (Nat.modEq_iff_dvd' (by omega)).mp
      (((ZMod.natCast_eq_natCast_iff (Nat.fib (2 * m - 1)) 1 (Nat.fib (2 * m))).mp hconv).symm)
  exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)

/-- In `ZMod N` ist genau die durch `N` teilbare Zahl null. -/
theorem natCast_zmod_eq_zero {N x : ℕ} : (x : ZMod N) = 0 ↔ N ∣ x := by
  rw [← Nat.cast_zero, ZMod.natCast_eq_natCast_iff, Nat.modEq_zero_iff_dvd]

/-- Eine `Nat.ModEq` wird beim Cast nach `ZMod N` zur Gleichheit. -/
theorem natCast_zmod_eq_of_modEq {N a b : ℕ} (h : a ≡ b [MOD N]) :
    (a : ZMod N) = (b : ZMod N) :=
  (ZMod.natCast_eq_natCast_iff a b N).mpr h

/-- Halbe Periode: `M^m ≡ F_{2m−1}·I (mod F_{2m})`. -/
theorem catMZ_half (m : ℕ) (hm : 1 ≤ m) :
    catMZ (Nat.fib (2 * m)) ^ m = (Nat.fib (2 * m - 1) : ZMod (Nat.fib (2 * m))) • 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [show ((2 : ℕ) * (n + 1)) = 2 * n + 2 from by omega,
      show ((2 : ℕ) * n + 2 - 1) = 2 * n + 1 from by omega, catMZ_pow _ n]
  have h0 : ((Nat.fib (2 * n + 2) : ℕ) : ZMod (Nat.fib (2 * n + 2))) = 0 := by
    rw [← ZMod.natCast_mod]; simp
  have h3 : ((Nat.fib (2 * n + 3) : ℕ) : ZMod (Nat.fib (2 * n + 2))) = (Nat.fib (2 * n + 1) : ℕ) := by
    rw [show ((2 : ℕ) * n + 3) = 2 * n + 1 + 2 from rfl, Nat.fib_add_two (n := 2 * n + 1),
      Nat.cast_add, show ((2 : ℕ) * n + 1 + 1) = 2 * n + 2 from rfl, h0, add_zero]
  have z00 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * n + 2)))) 0 0 = 1 :=
    Matrix.one_apply_eq 0
  have z01 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * n + 2)))) 0 1 = 0 :=
    Matrix.one_apply_ne (by decide)
  have z10 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * n + 2)))) 1 0 = 0 :=
    Matrix.one_apply_ne (by decide)
  have z11 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * n + 2)))) 1 1 = 1 :=
    Matrix.one_apply_eq 1
  ext i j
  all_goals fin_cases i
  all_goals fin_cases j
  all_goals simp [h3, z00, z01, z10, z11, Matrix.smul_apply, smul_eq_mul]

/-- Cassini über `ℕ` (für ungerade Indizes): `F_{2n+1}·F_{2n+3} = F_{2n+2}² + 1`. -/
theorem fib_cassini_odd_nat (m : ℕ) :
    Nat.fib (2 * m + 1) * Nat.fib (2 * m + 3) = Nat.fib (2 * m + 2) ^ 2 + 1 := by
  have hz := fib_cassini (2 * m + 1)
  rw [show ((2 : ℕ) * m + 1 + 1) = 2 * m + 2 from rfl,
      show ((-1 : ℤ)) ^ (2 * m + 2) = 1 by
        rw [show ((2 : ℕ) * m + 2) = 2 * (m + 1) from by omega, pow_mul, pow_two]; norm_num,
      show ((2 : ℕ) * m + 3) = 2 * m + 1 + 2 from rfl] at hz
  have hn : ((Nat.fib (2 * m + 1) * Nat.fib (2 * m + 3) : ℕ) : ℤ) =
      ((Nat.fib (2 * m + 2) ^ 2 + 1 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact Nat.cast_injective hn

/-- Cassini: `F_{2m+1}² ≡ 1 (mod F_{2m+2})`. -/
theorem fib_odd_sq (m : ℕ) : (Nat.fib (2 * m + 1) ^ 2) ≡ 1 [MOD Nat.fib (2 * m + 2)] := by
  have h3 : Nat.fib (2 * m + 3) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
    rw [show ((2 : ℕ) * m + 3) = 2 * m + 1 + 2 from rfl, Nat.fib_add_two (n := 2 * m + 1),
      show ((2 : ℕ) * m + 1 + 1) = 2 * m + 2 from rfl]
  have h0 : Nat.fib (2 * m + 2) ≡ 0 [MOD Nat.fib (2 * m + 2)] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_refl _)
  have hstep : Nat.fib (2 * m + 3) ≡ Nat.fib (2 * m + 1) [MOD Nat.fib (2 * m + 2)] := by
    rw [h3]
    exact Nat.ModEq.add_left (Nat.fib (2 * m + 1)) h0
  have hmul : Nat.fib (2 * m + 1) * Nat.fib (2 * m + 3) ≡
      Nat.fib (2 * m + 1) * Nat.fib (2 * m + 1) [MOD Nat.fib (2 * m + 2)] :=
    Nat.ModEq.mul_left _ hstep
  rw [fib_cassini_odd_nat m] at hmul
  have hq : Nat.fib (2 * m + 2) ^ 2 ≡ 0 [MOD Nat.fib (2 * m + 2)] :=
    Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_mul_left _ _)
  have hfin : Nat.fib (2 * m + 2) ^ 2 + 1 ≡ 1 [MOD Nat.fib (2 * m + 2)] := hq.add_right 1
  rw [pow_two]
  exact hmul.symm.trans hfin

/-- `M^{2m} ≡ I (mod F_{2m})`: die Cat-Map kehrt auf dem Raster `F_{2m}` nach `2m` Schritten zurück. -/
theorem catMZ_period (m : ℕ) : catMZ (Nat.fib (2 * m)) ^ (2 * m) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact pow_zero _
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have hp : catMZ (Nat.fib (2 * (n + 1))) ^ (2 * (n + 1)) =
        catMZ (Nat.fib (2 * (n + 1))) ^ (n + 1) * catMZ (Nat.fib (2 * (n + 1))) ^ (n + 1) := by
      rw [show ((2 : ℕ) * (n + 1)) = (n + 1) + (n + 1) from by omega, pow_add]
    rw [hp, catMZ_half (n + 1) (by omega),
      show ((2 : ℕ) * (n + 1) - 1) = 2 * n + 1 from by omega]
    have hc : ((Nat.fib (2 * n + 1) ^ 2 : ℕ) : ZMod (Nat.fib (2 * n + 2))) =
        ((1 : ℕ) : ZMod (Nat.fib (2 * n + 2))) := natCast_zmod_eq_of_modEq (fib_odd_sq n)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
      show Nat.fib (2 * n + 1) * Nat.fib (2 * n + 1) = Nat.fib (2 * n + 1) ^ 2 from
        (pow_two (Nat.fib (2 * n + 1))).symm, hc, Nat.cast_one, one_smul, one_mul]

/-- Minimalität der globalen Matrixperiode: kein `1 ≤ k < 2m` liefert die Identität. -/
theorem catMZ_minimal (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 2 * m) :
    catMZ (Nat.fib (2 * m)) ^ k ≠ 1 := by
  have hcop : Nat.Coprime (Nat.fib (2 * m - 1)) (Nat.fib (2 * m)) := by
    have h := Nat.fib_coprime_fib_succ (2 * m - 1)
    rwa [show (2 * m - 1 + 1 : ℕ) = 2 * m from by omega] at h
  have z01 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * m)))) 0 1 = 0 :=
    Matrix.one_apply_ne (by decide)
  have z00 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * m)))) 0 0 = 1 :=
    Matrix.one_apply_eq 0
  intro h
  have h01 : ((Nat.fib (2 * k) : ℕ) : ZMod (Nat.fib (2 * m))) = 0 := by
    have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * m))) => M 0 1) h
    simp only [z01] at hent
    rw [catMZ_pow_offdiag _ k hk1] at hent
    exact hent
  have hdvd : Nat.fib (2 * m) ∣ Nat.fib (2 * k) := natCast_zmod_eq_zero.mp h01
  rcases Nat.lt_or_ge k m with hkm | hkm
  · -- Fall `k < m`: `0 < F_{2k} < F_{2m}` verhindert Teilbarkeit
    have hlt : Nat.fib (2 * k) < Nat.fib (2 * m) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
    have hpos : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  · rcases eq_or_lt_of_le hkm with rfl | hkm2
    · -- Fall `k = m`: `M^m = F_{2m−1}·I ≠ I`
      rw [catMZ_half m (by omega)] at h
      have h00 : ((Nat.fib (2 * m - 1) : ℕ) : ZMod (Nat.fib (2 * m))) = 1 := by
        have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * m))) => M 0 0) h
        simp only [Matrix.smul_apply, z00, smul_eq_mul, mul_one] at hent
        exact hent
      exact fibZ_ne_one m hm h00
    · -- Fall `m < k < 2m`: `F_{2m−1}` teilerfremd zu `F_{2m}` zwingt `F_{2m} ∣ F_{2(k−m)}`
      obtain ⟨t, rfl⟩ : ∃ t, k = m + t := ⟨k - m, by omega⟩
      rw [pow_add, catMZ_half m (by omega), smul_mul_assoc] at h
      have hprod : ((Nat.fib (2 * m - 1) * Nat.fib (2 * t) : ℕ) : ZMod (Nat.fib (2 * m))) = 0 := by
        have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * m))) => M 0 1) h
        rw [z01, Matrix.smul_apply, Matrix.one_mul, catMZ_pow_offdiag _ t (by omega), smul_eq_mul,
          ← Nat.cast_mul (Nat.fib (2 * m - 1)) (Nat.fib (2 * t))] at hent
        exact hent
      have hd2 : Nat.fib (2 * m) ∣ Nat.fib (2 * t) * Nat.fib (2 * m - 1) := by
        rw [Nat.mul_comm (Nat.fib (2 * t)) (Nat.fib (2 * m - 1))]
        exact natCast_zmod_eq_zero.mp hprod
      have hd3 : Nat.fib (2 * m) ∣ Nat.fib (2 * t) := hcop.symm.dvd_of_dvd_mul_right hd2
      have hlt : Nat.fib (2 * t) < Nat.fib (2 * m) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
      have hpos : 0 < Nat.fib (2 * t) := Nat.fib_pos.mpr (by omega)
      exact absurd (Nat.le_of_dvd hpos hd3) (by omega)

/-- Die Ordnung von `M` im Matrizenring modulo `F_{2m}` ist genau `2m`. -/
theorem catMZ_order (m : ℕ) (hm : 2 ≤ m) : orderOf (catMZ (Nat.fib (2 * m))) = 2 * m := by
  refine (orderOf_eq_iff (by omega : 0 < 2 * m)).mpr ⟨catMZ_period m, ?_⟩
  intro j hj hj0
  exact catMZ_minimal m hm j hj0 hj

/-- `Q·Q = M` modulo `N`. -/
theorem fibQZ_sq (N : ℕ) : fibQZ N * fibQZ N = catMZ N := by
  rw [show fibQZ N = RingHom.mapMatrix (Int.castRingHom (ZMod N)) fibQ from rfl,
      show catMZ N = RingHom.mapMatrix (Int.castRingHom (ZMod N)) catM from rfl,
      ← map_mul, ← catM_eq_fibQ_sq]

/-- `Q·Q = Q + I` modulo `N`. -/
theorem fibQZ_sq_one (N : ℕ) : fibQZ N * fibQZ N = fibQZ N + 1 := by
  rw [show fibQZ N = RingHom.mapMatrix (Int.castRingHom (ZMod N)) fibQ from rfl, ← map_mul,
    fibQ_sq, map_add, map_one]

/-- `Q^{k} = F_{k}·Q + F_{k−1}·I` modulo `N` (`k ≥ 1`). -/
theorem fibQZ_pow_fib (N k : ℕ) (hk : 1 ≤ k) :
    fibQZ N ^ k = (Nat.fib k : ZMod N) • fibQZ N + (Nat.fib (k - 1) : ZMod N) •
      (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact fibQ_pow_fib_gen (fibQZ N) (fibQZ_sq_one N) n

/-- `Q^{4m} ≡ I (mod F_{2m})`. -/
theorem fibQZ_period (m : ℕ) : fibQZ (Nat.fib (2 * m)) ^ (4 * m) = 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact pow_zero _
  · obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    have h2m : fibQZ (Nat.fib (2 * (n + 1))) ^ (2 * (n + 1)) =
        catMZ (Nat.fib (2 * (n + 1))) ^ (n + 1) := by
      rw [pow_mul, pow_two, fibQZ_sq]
    have hp : fibQZ (Nat.fib (2 * (n + 1))) ^ (4 * (n + 1)) =
        fibQZ (Nat.fib (2 * (n + 1))) ^ (2 * (n + 1)) * fibQZ (Nat.fib (2 * (n + 1))) ^ (2 * (n + 1)) := by
      rw [show ((4 : ℕ) * (n + 1)) = 2 * (n + 1) + 2 * (n + 1) from by omega, pow_add]
    rw [hp, h2m, catMZ_half (n + 1) (by omega),
      show ((2 : ℕ) * (n + 1) - 1) = 2 * n + 1 from by omega]
    have hc : ((Nat.fib (2 * n + 1) ^ 2 : ℕ) : ZMod (Nat.fib (2 * n + 2))) =
        ((1 : ℕ) : ZMod (Nat.fib (2 * n + 2))) := natCast_zmod_eq_of_modEq (fib_odd_sq n)
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Nat.cast_mul,
      show Nat.fib (2 * n + 1) * Nat.fib (2 * n + 1) = Nat.fib (2 * n + 1) ^ 2 from
        (pow_two (Nat.fib (2 * n + 1))).symm, hc, Nat.cast_one, one_smul, one_mul]

/-- Die Periode von `Q` modulo `F_{2m}` ist exakt `4m`. -/
theorem fibQZ_minimal (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 4 * m) :
    fibQZ (Nat.fib (2 * m)) ^ k ≠ 1 := by
  have hcop : Nat.Coprime (Nat.fib (2 * m - 1)) (Nat.fib (2 * m)) := by
    have h := Nat.fib_coprime_fib_succ (2 * m - 1)
    rwa [show (2 * m - 1 + 1 : ℕ) = 2 * m from by omega] at h
  have hge : 2 ≤ Nat.fib (2 * m) := by
    have h4 := (Nat.fib_lt_fib (by norm_num : (2 : ℕ) ≤ 3)).mpr (show (3 : ℕ) < 2 * m by omega)
    have h42 : Nat.fib 3 = 2 := rfl
    omega
  intro h
  have h01 : ((Nat.fib k : ℕ) : ZMod (Nat.fib (2 * m))) = 0 := by
    have hE := fibQZ_pow_fib (Nat.fib (2 * m)) k hk1
    rw [h] at hE
    have z01 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * m)))) 0 1 = 0 :=
      Matrix.one_apply_ne (by decide)
    have e01 : fibQZ (Nat.fib (2 * m)) 0 1 = 1 := by simp [fibQZ, fibQ, Matrix.map_apply]
    have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * m))) => M 0 1) hE
    simp only [Matrix.add_apply, Matrix.smul_apply, z01, smul_eq_mul, e01, mul_one, mul_zero,
      add_zero] at hent
    exact hent.symm
  have hdvd : Nat.fib (2 * m) ∣ Nat.fib k := natCast_zmod_eq_zero.mp h01
  have hgcd : Nat.fib (Nat.gcd (2 * m) k) = Nat.fib (2 * m) := by
    rw [Nat.fib_gcd]
    exact Nat.dvd_antisymm (Nat.gcd_dvd_left (Nat.fib (2 * m)) (Nat.fib k))
      (Nat.dvd_gcd dvd_rfl hdvd)
  have hgcd2 : Nat.gcd (2 * m) k = 2 * m := by
    have hdv := Nat.gcd_dvd_left (2 * m) k
    rcases Nat.lt_or_ge (Nat.gcd (2 * m) k) (2 * m) with hlt | hge2
    · have h1 : Nat.fib (Nat.gcd (2 * m) k) < Nat.fib (2 * m) := by
        rcases Nat.lt_or_ge (Nat.gcd (2 * m) k) 2 with hg0 | hg2
        · have hg1 : Nat.gcd (2 * m) k ≤ 1 := by omega
          rcases Nat.eq_zero_or_pos (Nat.gcd (2 * m) k) with h0 | h0
          · rw [h0]
            have f0 : Nat.fib 0 = 0 := rfl
            have f1 : Nat.fib 1 = 1 := rfl
            omega
          · have heq : Nat.gcd (2 * m) k = 1 := by omega
            rw [heq]
            have f1 : Nat.fib 1 = 1 := rfl
            omega
        · exact (Nat.fib_lt_fib hg2).mpr hlt
      omega
    · exact Nat.le_antisymm (Nat.le_of_dvd (by omega) hdv) hge2
  have hk2m : k = 2 * m := by
    have h2mdvd : 2 * m ∣ k := by rw [← hgcd2]; exact Nat.gcd_dvd_right (2 * m) k
    obtain ⟨q, rfl⟩ : ∃ q, k = q * (2 * m) :=
      dvd_iff_exists_eq_mul_left.mp h2mdvd
    have hq1 : q = 1 := by
      have hqpos : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0] at hk1
          rw [Nat.zero_mul] at hk1
          omega
        · exact h0
      have hk2 : q * 2 * m < 4 * m := by
        rw [Nat.mul_assoc]
        exact hk
      have hlt := lt_of_mul_lt_mul_right (α := ℕ) hk2 (Nat.zero_le m)
      omega
    rw [hq1, one_mul]
  rw [hk2m] at h
  rw [pow_mul, pow_two, fibQZ_sq, catMZ_half m (by omega)] at h
  have h00 : ((Nat.fib (2 * m - 1) : ℕ) : ZMod (Nat.fib (2 * m))) = 1 := by
    have hent := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * m))) => M 0 0) h
    simpa using hent
  exact fibZ_ne_one m hm h00

theorem fibQZ_order (m : ℕ) (hm : 2 ≤ m) : orderOf (fibQZ (Nat.fib (2 * m))) = 4 * m := by
  refine (orderOf_eq_iff (by omega : 0 < 4 * m)).mpr ⟨fibQZ_period m, ?_⟩
  intro j hj hj0
  exact fibQZ_minimal m hm j hj0 hj

/-- Punktperioden teilen die Matrixperiode: ist `M^k ≡ I`, so kehrt jeder Gitterpunkt nach `k` Schritten zurück. -/
theorem point_period_le_matrix_period (N k : ℕ) (hk : catMZ N ^ k = 1) (x : Fin 2 → ZMod N) :
    catMZ N ^ k *ᵥ x = x := by
  rw [hk, Matrix.one_mulVec]

/-- Der Ursprung ist Fixpunkt: Punktperiode 1 auf jedem Raster. -/
theorem origin_fixed (N : ℕ) : catMZ N *ᵥ (0 : Fin 2 → ZMod N) = 0 := by
  exact Matrix.mulVec_zero _

/-- Der Gitterpunkt `(1,0)` kehrt auf dem Raster `F_{2m}` nach `2m` Schritten zurück. -/
theorem point_e1_returns (m : ℕ) :
    catMZ (Nat.fib (2 * m)) ^ (2 * m) *ᵥ (![1, 0] : Fin 2 → ZMod (Nat.fib (2 * m))) = ![1, 0] := by
  rw [catMZ_period m, Matrix.one_mulVec]

/-- … und früher nicht: `(1,0)` hat die volle Periode `2m`. -/
theorem point_e1_minimal (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < 2 * m) :
    catMZ (Nat.fib (2 * m)) ^ k *ᵥ (![1, 0] : Fin 2 → ZMod (Nat.fib (2 * m))) ≠ ![1, 0] := by
  have hcop : Nat.Coprime (Nat.fib (2 * m - 1)) (Nat.fib (2 * m)) := by
    have h := Nat.fib_coprime_fib_succ (2 * m - 1)
    rwa [show (2 * m - 1 + 1 : ℕ) = 2 * m from by omega] at h
  have z00 : (1 : Matrix (Fin 2) (Fin 2) (ZMod (Nat.fib (2 * m)))) 0 0 = 1 :=
    Matrix.one_apply_eq 0
  intro h
  have h10 : (catMZ (Nat.fib (2 * m)) ^ k) 1 0 = 0 := by
    have hent := congrArg (fun v : Fin 2 → ZMod (Nat.fib (2 * m)) => v 1) h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero] at hent
    exact hent
  have h00 : (catMZ (Nat.fib (2 * m)) ^ k) 0 0 = 1 := by
    have hent := congrArg (fun v : Fin 2 → ZMod (Nat.fib (2 * m)) => v 0) h
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, mul_zero, add_zero] at hent
    exact hent
  rcases Nat.lt_or_ge k m with hkm | hkm
  · -- Fall `k < m`: der Eintrag `(1,0)` ist `F_{2k} ≠ 0`
    rw [catMZ_pow_col10 _ k hk1] at h10
    have hdvd : Nat.fib (2 * m) ∣ Nat.fib (2 * k) := natCast_zmod_eq_zero.mp h10
    have hlt : Nat.fib (2 * k) < Nat.fib (2 * m) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
    have hpos : 0 < Nat.fib (2 * k) := Nat.fib_pos.mpr (by omega)
    exact absurd (Nat.le_of_dvd hpos hdvd) (by omega)
  · rcases eq_or_lt_of_le hkm with rfl | hkm2
    · -- Fall `k = m`: der Eintrag `(0,0)` ist `F_{2m−1} ≠ 1`
      rw [catMZ_half m (by omega)] at h00
      simp only [Matrix.smul_apply, z00, smul_eq_mul, mul_one] at h00
      exact fibZ_ne_one m hm h00
    · -- Fall `m < k < 2m`: Coprime-Argument wie bei der Matrixperiode
      obtain ⟨t, rfl⟩ : ∃ t, k = m + t := ⟨k - m, by omega⟩
      rw [pow_add, catMZ_half m (by omega), smul_mul_assoc] at h10
      have hprod : ((Nat.fib (2 * m - 1) * Nat.fib (2 * t) : ℕ) : ZMod (Nat.fib (2 * m))) = 0 := by
        rw [Matrix.smul_apply, Matrix.one_mul, catMZ_pow_col10 _ t (by omega), smul_eq_mul,
          ← Nat.cast_mul (Nat.fib (2 * m - 1)) (Nat.fib (2 * t))] at h10
        exact h10
      have hd2 : Nat.fib (2 * m) ∣ Nat.fib (2 * t) * Nat.fib (2 * m - 1) := by
        rw [Nat.mul_comm (Nat.fib (2 * t)) (Nat.fib (2 * m - 1))]
        exact natCast_zmod_eq_zero.mp hprod
      have hd3 : Nat.fib (2 * m) ∣ Nat.fib (2 * t) := hcop.symm.dvd_of_dvd_mul_right hd2
      have hlt : Nat.fib (2 * t) < Nat.fib (2 * m) := (Nat.fib_lt_fib (by omega)).mpr (by omega)
      have hpos : 0 < Nat.fib (2 * t) := Nat.fib_pos.mpr (by omega)
      exact absurd (Nat.le_of_dvd hpos hd3) (by omega)

/-- Individuelle Punkte können kürzer periodisch sein: auf dem 144er-Raster (`F₁₂`) hat `(36,0)` die
Periode 3, nicht 12. -/
theorem grid144_shorter_point_period :
    catMZ 144 ^ 3 *ᵥ (![36, 0] : Fin 2 → ZMod 144) = ![36, 0] ∧
      catMZ 144 *ᵥ (![36, 0] : Fin 2 → ZMod 144) ≠ ![36, 0] := by
  refine ⟨?_, ?_⟩
  · rw [catMZ_pow 144 2]
    decide
  · intro h
    have h0 : (catMZ 144 *ᵥ (![36, 0] : Fin 2 → ZMod 144)) 0 = ((72 : ℕ) : ZMod 144) := by
      decide
    have h1 : (![36, 0] : Fin 2 → ZMod 144) 0 = ((36 : ℕ) : ZMod 144) := by decide
    have hent := congrArg (fun v : Fin 2 → ZMod 144 => v 0) h
    rw [h0, h1] at hent
    exact absurd ((ZMod.natCast_eq_natCast_iff' 72 36 144).mp hent) (by norm_num)

/-- Das Video-Raster: `N = F₁₂ = 144`, globale Matrixperiode exakt 12. -/
theorem grid144_period :
    catMZ 144 ^ 12 = 1 ∧ ∀ k : ℕ, 1 ≤ k → k < 12 → catMZ 144 ^ k ≠ 1 :=
  ⟨catMZ_period 6, fun k hk1 hk => catMZ_minimal 6 (by norm_num) k hk1 hk⟩

end CarmenCore.V25
