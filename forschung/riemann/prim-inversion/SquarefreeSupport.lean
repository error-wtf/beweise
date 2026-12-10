import Mathlib
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace SquarefreeSupport

/-! ### Quadratfreie Stütze: exakte Identität auf endlichen Summen.
Papierbeweis des analytischen Teils (Poisson-Glattheit, Mertens-Schranke) im README, Abschnitt "Stütze".
Kein RH-Beweis. -/

/-- μ² ist die Quadratteilersumme: μ n ^ 2 = ∑ d ∣ n, d * d ∣ n → μ d. -/
theorem moebiusSq_sum {n : ℕ} : μ n ^ 2 = ∑ d ∈ n.divisors, if d * d ∣ n then μ d else 0 := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simp
  by_cases hns : Squarefree n
  · have hn : n ≠ 0 := Nat.ne_of_gt hpos
    have key : ∀ d ∈ n.divisors, (if d * d ∣ n then μ d else 0) = if d = 1 then μ 1 else 0 := by
      intro d hd
      by_cases hdvd : d * d ∣ n
      · have h1 : d = 1 := Nat.isUnit_iff.mp (hns d hdvd)
        simp [h1]
      · have h1 : d ≠ 1 := fun h => hdvd (by simp [h])
        simp [hdvd, h1]
    rw [Finset.sum_congr rfl key,
      Finset.sum_eq_single 1 (fun d _ hd => ite_eq_right hd) (fun h => absurd (Nat.one_mem_divisors.mpr hn) h),
      ite_eq_left rfl, moebius_sq_eq_one_of_squarefree hns, moebius_apply_one]
  · have hns' : ¬ ∀ x : ℕ, x * x ∣ n → IsUnit x := hns
    push Not at hns'
    obtain ⟨x, hx, hxu⟩ := hns'
    have hx1 : x ≠ 1 := fun h => hxu (by simp [h])
    obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
    have hpp : p * p ∣ n := (mul_dvd_mul hpx hpx).trans hx
    have hnn : n ≠ 0 := Nat.ne_of_gt hpos
    rw [← Finset.sum_filter,
      ← Finset.sum_subset (s₁ := Finset.filter Squarefree (n.divisors.filter (fun d => d * d ∣ n)))
        (s₂ := n.divisors.filter (fun d => d * d ∣ n)) (f := fun d => μ d) (Finset.filter_subset Squarefree _)
        (fun d hdS hd => moebius_eq_zero_of_not_squarefree (fun h => hd (Finset.mem_filter.mpr ⟨hdS, h⟩)))]
    set T := (n.divisors.filter (fun d => d * d ∣ n)).filter Squarefree with hT
    have split := Finset.sum_filter_add_sum_filter_not T (fun d => p ∣ d) (fun d => μ d)
    have mem : ∀ d ∈ T, d ∣ n ∧ d * d ∣ n ∧ Squarefree d := by
      intro d hd
      simpa [hT, Nat.mem_divisors, hnn, and_assoc] using hd
    have cop : ∀ d ∈ T.filter (fun d => ¬ p ∣ d), p.Coprime d := by
      intro d hd
      have hnp := (Finset.mem_filter.mp hd).2
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hnp
    -- d ∈ T mit p ∣ d: d / p ∈ T ohne p, und p * (d / p) = d
    have down : ∀ d ∈ T.filter (fun d => p ∣ d), d / p ∈ T.filter (fun d => ¬ p ∣ d) ∧ p * (d / p) = d := by
      intro d hd
      obtain ⟨hdvd, hdsq, hsf⟩ := mem d (Finset.mem_filter.mp hd).1
      have hpd := (Finset.mem_filter.mp hd).2
      have hdp : d / p * p = d := Nat.div_mul_cancel hpd
      have hdp' : p * (d / p) = d := by rw [mul_comm]; exact hdp
      have hdvr : d / p ∣ p * (d / p) := by rw [mul_comm]; exact dvd_mul_right (d / p) p
      have hdd : d / p ∣ d := by rw [hdp'] at hdvr; exact hdvr
      have hsq : d / p * (d / p) ∣ n := by
        have h : d / p * (d / p) ∣ p * (d / p) * (p * (d / p)) := mul_dvd_mul hdvr hdvr
        rw [hdp'] at h
        exact h.trans hdsq
      have hsf' : Squarefree (d / p) := ((Nat.squarefree_mul_iff).mp (by rw [hdp']; exact hsf)).2.2
      have hnp : ¬ p ∣ d / p := by
        intro hc
        have hpq : p * p ∣ p * (d / p) := mul_dvd_mul (dvd_refl p) hc
        rw [hdp'] at hpq
        exact hp.ne_one (Nat.isUnit_iff.mp (hsf p hpq))
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨hdd.trans hdvd, hnn⟩, hsq⟩, hsf'⟩, hnp⟩, hdp'⟩
    -- d ∈ T ohne p: p * d ∈ T mit p, und p * d / p = d
    have up : ∀ d ∈ T.filter (fun d => ¬ p ∣ d), p * d ∈ T.filter (fun d => p ∣ d) ∧ p * d / p = d := by
      intro d hd
      obtain ⟨hdvd, hdsq, hsf⟩ := mem d (Finset.mem_filter.mp hd).1
      have hnp := (Finset.mem_filter.mp hd).2
      have hcd : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd hp).mpr hnp
      obtain ⟨s, hs⟩ := hdsq
      have hps : p * p ∣ s := by
        have h : p * p ∣ d * d * s := by rw [← hs]; exact hpp
        have cop2 : Nat.Coprime (p * p) (d * d) :=
          Nat.Coprime.mul_right (Nat.Coprime.mul_left hcd hcd) (Nat.Coprime.mul_left hcd hcd)
        have h' : p * p ∣ s * (d * d) := by rw [mul_comm s (d * d)]; exact h
        exact (Nat.Coprime.dvd_mul_right cop2).mp h'
      obtain ⟨t, ht⟩ := hps
      have hsq : p * d * (p * d) ∣ n := by
        rw [hs, ht]; ring_nf; exact dvd_mul_right _ _
      have hsf' : Squarefree (p * d) := (Nat.squarefree_mul_iff).mpr ⟨hcd, hp.squarefree, hsf⟩
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right (p * d) (p * d)).trans hsq, hnn⟩, hsq⟩, hsf'⟩,
        dvd_mul_right p d⟩, Nat.mul_div_cancel_left d hp.pos⟩
    have pairing : ∑ d ∈ T.filter (fun d => p ∣ d), μ d = ∑ d ∈ T.filter (fun d => ¬ p ∣ d), μ (p * d) := by
      apply Finset.sum_nbij' (fun d => d / p) (fun d => p * d)
      · intro d hd; exact (down d hd).1
      · intro d hd; exact (up d hd).1
      · intro d hd; exact (down d hd).2
      · intro d hd; exact (up d hd).2
      · intro d hd; rw [(down d hd).2]
    rw [← split, pairing]
    have flip : ∀ d ∈ T.filter (fun d => ¬ p ∣ d), μ (p * d) = -μ d := by
      intro d hd
      rw [isMultiplicative_moebius.2 (cop d hd), moebius_apply_prime hp]; ring
    rw [Finset.sum_congr rfl flip, Finset.sum_neg_distrib]
    have h0 : μ n = 0 := moebius_eq_zero_of_not_squarefree hns
    rw [h0]
    ring
end SquarefreeSupport
#print axioms SquarefreeSupport.moebiusSq_sum
namespace SquarefreeSupport

/-- Exakte Umordnung der quadratfreien gewichteten Summe über Quadratteiler mit Cutoff N.
Enthält alle Rundungsgrenzen; keine Konvergenz- oder analytische Aussage. -/
theorem reindex (g : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ico 1 (N+1), ((μ n)^2 : ℝ) * g n
      = ∑ d ∈ Ico 1 (N+1), (μ d : ℝ) * ∑ m ∈ Ico 1 (N+1), if d * d * m ≤ N then g (d * d * m) else 0 := by
  classical
  have key : ∀ n ∈ Ico 1 (N+1), ((μ n)^2 : ℝ) * g n
      = ∑ d ∈ n.divisors, (if d * d ∣ n then (μ d : ℝ) * g n else 0) := by
    intro n _
    have h : ((μ n)^2 : ℝ) = ∑ d ∈ n.divisors, (if d * d ∣ n then (μ d : ℝ) else 0) := by
      rw [← Int.cast_pow, moebiusSq_sum (n := n), Int.cast_sum]
      exact Finset.sum_congr rfl fun d _ => by by_cases h : d * d ∣ n <;> simp [h]
    rw [h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ => by by_cases h : d * d ∣ n <;> simp [h]
  rw [show (∑ n ∈ Ico 1 (N+1), ((μ n)^2 : ℝ) * g n)
      = ∑ n ∈ Ico 1 (N+1), ∑ d ∈ n.divisors, (if d * d ∣ n then (μ d : ℝ) * g n else 0) from
    Finset.sum_congr rfl key]
  have step2 : ∀ n ∈ Ico 1 (N+1), ∑ d ∈ n.divisors, (if d * d ∣ n then (μ d : ℝ) * g n else 0)
      = ∑ d ∈ Ico 1 (N+1), (if d * d ∣ n then (μ d : ℝ) * g n else 0) := by
    intro n hn
    have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_Ico.mp hn).2
    have hn0 : 0 < n := Nat.pos_of_ne_zero (by have := (Finset.mem_Ico.mp hn).1; omega)
    have hnn : n ≠ 0 := Nat.ne_of_gt hn0
    have hdpos : ∀ d ∈ n.divisors, 0 < d := fun d hd => Nat.pos_of_ne_zero (fun h0 => by
      have hv := (Nat.mem_divisors.mp hd).1
      rw [h0] at hv
      exact hnn (Nat.zero_dvd.mp hv))
    refine Finset.sum_subset (fun d hd => Finset.mem_Ico.mpr
      ⟨hdpos d hd, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_dvd hn0 (Nat.mem_divisors.mp hd).1) hnN)⟩)
      (fun d _ hne => ite_eq_right (fun h => hne (Nat.mem_divisors.mpr ⟨(dvd_mul_right d d).trans h, hnn⟩)))
  rw [show (∑ n ∈ Ico 1 (N+1), ∑ d ∈ n.divisors, (if d * d ∣ n then (μ d : ℝ) * g n else 0))
      = ∑ n ∈ Ico 1 (N+1), ∑ d ∈ Ico 1 (N+1), (if d * d ∣ n then (μ d : ℝ) * g n else 0) from
    Finset.sum_congr rfl step2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  have hd2 : d * d ≠ 0 := by have := (Finset.mem_Ico.mp hd).1; positivity
  have hd2p : 0 < d * d := Nat.pos_of_ne_zero (fun h0 => hd2 h0)
  have conv : (∑ x ∈ Ico 1 (N+1), if d * d ∣ x then (μ d : ℝ) * g x else 0)
      = (μ d : ℝ) * ∑ x ∈ Ico 1 (N+1), (if d * d ∣ x then g x else 0) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by by_cases h : d * d ∣ x <;> simp [h]
  rw [conv, ← Finset.sum_filter (s := Ico 1 (N+1)) (p := fun n => d * d ∣ n) (f := g),
    ← Finset.sum_filter (s := Ico 1 (N+1)) (p := fun m => d * d * m ≤ N) (f := fun m => g (d * d * m))]
  congr 1
  apply Finset.sum_nbij' (fun n => n / (d * d)) (fun m => d * d * m) _ _ _ _ _
  · intro n hn
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
    have h2 := (Finset.mem_filter.mp hn).2
    have hn' : d * d * (n / (d * d)) = n := by rw [mul_comm]; exact Nat.div_mul_cancel h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
      ⟨Nat.div_pos (Nat.le_of_dvd h1.1 h2) hd2p, Nat.lt_succ_of_le (Nat.le_trans (Nat.div_le_self n (d * d)) (Nat.le_of_lt_succ h1.2))⟩, ?_⟩
    · rw [hn']; exact Nat.le_of_lt_succ h1.2
  · intro m hm
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
    have h2 := (Finset.mem_filter.mp hm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.mul_pos hd2p h1.1, Nat.lt_succ_of_le h2⟩,
      dvd_mul_right (d * d) m⟩
  · intro n hn; rw [mul_comm]; exact Nat.div_mul_cancel (Finset.mem_filter.mp hn).2
  · intro m hm; exact Nat.mul_div_cancel_left m hd2p
  · intro n hn
    have hdvd := (Finset.mem_filter.mp hn).2
    have hle := (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).2
    rw [mul_comm, Nat.div_mul_cancel hdvd]

/-- Spezialisation auf Gewichte w n / n: der Faktor 1 / d² tritt aus. -/
theorem weightFactor {w : ℕ → ℝ} {N d m : ℕ} (hd : 1 ≤ d) :
    (if d * d * m ≤ N then w (d * d * m) / (d * d * m) else 0)
      = (1 / ((d * d : ℕ) : ℝ)) * (if d * d * m ≤ N then w (d * d * m) / m else 0) := by
  by_cases h : d * d * m ≤ N
  · rw [ite_eq_left h, ite_eq_left h]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hz : ((d * d : ℕ) : ℝ) ≠ 0 := by have := hd; positivity
      have hmz : (m : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul]
      field_simp
  · rw [ite_eq_right h, ite_eq_right h, mul_zero]

/-- Diskrete partielle Summation (Abel) mit Mertens-Funktional M k = ∑_{i < k} a i. -/
theorem abel {α : Type*} [CommRing α] (a f : ℕ → α) (D : ℕ) :
    ∑ k ∈ range (D+1), a k * f k
      = (∑ i ∈ range (D+1), a i) * f D
        - ∑ k ∈ range D, (∑ i ∈ range (k+1), a i) * (f (k+1) - f k) := by
  induction D with
  | zero => simp
  | succ D ih =>
    have e1 : (∑ k ∈ range (D + 1 + 1), a k * f k)
        = (∑ k ∈ range (D + 1), a k * f k) + a (D + 1) * f (D + 1) := Finset.sum_range_succ _ _
    have e2 : (∑ i ∈ range (D + 1 + 1), a i) = (∑ i ∈ range (D + 1), a i) + a (D + 1) := Finset.sum_range_succ _ _
    have e3 : (∑ k ∈ range (D + 1), (∑ i ∈ range (k + 1), a i) * (f (k + 1) - f k))
        = (∑ k ∈ range D, (∑ i ∈ range (k + 1), a i) * (f (k + 1) - f k))
          + (∑ i ∈ range (D + 1), a i) * (f (D + 1) - f D) := Finset.sum_range_succ _ _
    rw [e1, e2, e3, ih]
    set A := (∑ i ∈ range (D + 1), a i) with hA
    set S := (∑ k ∈ range D, (∑ i ∈ range (k + 1), a i) * (f (k + 1) - f k)) with hS
    show (A * f D - S + a (D + 1) * f (D + 1)) = ((A + a (D + 1)) * f (D + 1) - (S + A * (f (D + 1) - f D)))
    ring

/-- Bedingter Transfer (nur triviale Mertens-Schranke |M| ≤ k): Schranke F, Gitter-Lipschitz-
Konstante L / Y, Cutoff D. Papier: der starke Mertens-Teil liefert den Logarithmusgewinn. -/
theorem transferTrivial {f : ℕ → ℝ} {Y L F : ℝ} (hL : 0 ≤ L) (hF : 0 ≤ F) (hY : 0 < Y)
    (hf : ∀ k, |f k| ≤ F) (hlip : ∀ k, |f (k+1) - f k| ≤ L / Y) (D : ℕ) :
    |∑ k ∈ range (D+1), (μ k : ℝ) * f k| ≤ F * (D + 1) + L * D * (D + 1) / (2 * Y) := by
  have _hL := hL
  have _hF := hF
  have _hY := hY
  have hM : ∀ k : ℕ, |∑ i ∈ range k, (μ i : ℝ)| ≤ (k : ℝ) := by
    intro k
    calc |∑ i ∈ range k, (μ i : ℝ)| ≤ ∑ i ∈ range k, |(μ i : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ range k, (1 : ℝ) := Finset.sum_le_sum fun i _ => by exact_mod_cast abs_moebius_le_one (n := i)
      _ = (k : ℝ) := by simp
  have hid : ∀ d : ℕ, (∑ k ∈ range d, (((k:ℕ) : ℝ) + 1)) = ((d:ℕ) : ℝ) * (((d:ℕ) : ℝ) + 1) / 2 := by
    intro d
    induction d with
    | zero => simp only [Finset.sum_range_zero, Nat.cast_zero, zero_mul, zero_div]
    | succ d ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      push_cast
      ring
  rw [abel (a := fun k => (μ k : ℝ)) (f := f) (D := D)]
  have h1 : |∑ i ∈ range (D+1), (μ i : ℝ)| * |f D| ≤ ((D+1:ℕ) : ℝ) * F :=
    mul_le_mul (hM (D+1)) (hf D) (abs_nonneg _) (mod_cast Nat.zero_le (D+1))
  have h2 : |∑ k ∈ range D, (∑ i ∈ range (k+1), (μ i : ℝ)) * (f (k+1) - f k)|
      ≤ ∑ k ∈ range D, (((k:ℕ) : ℝ) + 1) * (L / Y) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
    calc |(∑ i ∈ range (k+1), (μ i : ℝ)) * (f (k+1) - f k)|
        = |∑ i ∈ range (k+1), (μ i : ℝ)| * |f (k+1) - f k| := abs_mul _ _
      _ ≤ ((k+1:ℕ) : ℝ) * (L / Y) :=
          mul_le_mul (hM (k+1)) (hlip k) (abs_nonneg _) (mod_cast Nat.zero_le (k+1))
      _ = (((k:ℕ) : ℝ) + 1) * (L / Y) := by push_cast; ring
  calc |(∑ i ∈ range (D+1), (μ i : ℝ)) * f D - ∑ k ∈ range D, (∑ i ∈ range (k+1), (μ i : ℝ)) * (f (k+1) - f k)|
      ≤ |∑ i ∈ range (D+1), (μ i : ℝ)| * |f D|
          + |∑ k ∈ range D, (∑ i ∈ range (k+1), (μ i : ℝ)) * (f (k+1) - f k)| := by
        have h := abs_sub ((∑ i ∈ range (D+1), (μ i : ℝ)) * f D)
          (∑ k ∈ range D, (∑ i ∈ range (k+1), (μ i : ℝ)) * (f (k+1) - f k))
        rw [abs_mul] at h
        exact h
    _ ≤ ((D+1:ℕ) : ℝ) * F + ∑ k ∈ range D, (((k:ℕ) : ℝ) + 1) * (L / Y) := add_le_add h1 h2
    _ = ((D+1:ℕ) : ℝ) * F + (∑ k ∈ range D, (((k:ℕ) : ℝ) + 1)) * (L / Y) := by rw [Finset.sum_mul]
    _ = F * (D + 1) + L * D * (D + 1) / (2 * Y) := by rw [hid D]; push_cast; ring

end SquarefreeSupport
#print axioms SquarefreeSupport.reindex
#print axioms SquarefreeSupport.weightFactor
#print axioms SquarefreeSupport.abel
#print axioms SquarefreeSupport.transferTrivial
