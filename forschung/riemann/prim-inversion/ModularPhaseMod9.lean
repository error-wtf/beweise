import Mathlib

/-!
# Modular Phase Decomposition Modulo 9, Mertens Principal Channel, and Möbius Convolution

Formalizes Carmens's modular torus `(ℤ/9ℤ)ˣ ≅ C₆ ≅ C₂ × C₃` and its exact algebraic and
analytic bridges to Mertens' function and `μ * μ`:
1. Group structure of `(ZMod 9)ˣ` (order 6, generator `2`, `2⁻¹ = 5`, `2³ = -1`,
   multiplicative inversion vs. sign-flip symmetry).
2. Six Dirichlet characters `χ_k` mod 9 (`k : Fin 6`): complete multiplicativity,
   periodicity, vanishing on `3 ∣ n`, parity `χ_k(-n) = (-1)^k χ_k(n)`, conjugation,
   character orthogonality, DFT/inverse DFT, and exact Parseval identity
   `∑_k ‖M̂_k‖² = 6 ∑_j ‖M_{2^j mod 9}‖²`.
3. Principal channel `L(s, χ₀) = (1 - 3⁻ˢ) ζ(s)` for `1 < Re(s)`, residue-class
   decomposition `{1, 2, 4, 5, 7, 8}` with inverse-pair grouping `B₁ + B₂ + B₃ + B₄`,
   and `L(s, χ_k) * ∑' n, (μ(n) χ_k(n) / n^s) = 1` for `1 < Re(s)`.
4. Exact Mertens–principal-channel recursion `M(N) = A(N) - A(N / 3)`, finite iteration
   `A(N) = ∑_{j ≤ K} M(N / 3^j)`, and the equivalence `M(N) = O(N^α) ↔ A(N) = O(N^α)`
   for `α > 0` (specialized to `α = 1/2 + ε`) with explicit geometric constants.
5. Modular Möbius convolution `(a_k * a_k)(n) = χ_k(n) (μ * μ)(n)` and exact bilinear
   sum identity `∑_{n ≤ N} χ_k(n) (μ * μ)(n) = ∑_{a·b ≤ N} a_k(a) a_k(b)`.
6. Explicit counterexample showing character orthogonality and Parseval alone do not
   force `O(N^{1/2+ε})` cancellation.
-/

namespace RH.ModularPhaseMod9

open scoped BigOperators
open Complex Finset Nat ArithmeticFunction

/-! ## P1. Group structure of `(ZMod 9)ˣ` -/

theorem zmod9_units_card : Fintype.card (ZMod 9)ˣ = 6 := by
  decide

theorem zmod9_generator_powers :
    let g : (ZMod 9)ˣ := Units.mkOfMulEqOne 2 5 (by decide)
    g ^ 0 = 1 ∧
    (g ^ 1 : (ZMod 9)ˣ).val = 2 ∧
    (g ^ 2 : (ZMod 9)ˣ).val = 4 ∧
    (g ^ 3 : (ZMod 9)ˣ).val = 8 ∧
    (g ^ 4 : (ZMod 9)ˣ).val = 7 ∧
    (g ^ 5 : (ZMod 9)ˣ).val = 5 ∧
    g ^ 6 = 1 ∧
    g⁻¹ = Units.mkOfMulEqOne 5 2 (by decide) ∧
    g ^ 3 = -1 ∧
    (g⁻¹ : (ZMod 9)ˣ) ≠ -g := by
  decide

/-- Discrete logarithm `dlog9 : (ZMod 9)ˣ → Fin 6` with respect to generator `2`. -/
def dlog9 (u : (ZMod 9)ˣ) : Fin 6 :=
  if u.val = 1 then 0
  else if u.val = 2 then 1
  else if u.val = 4 then 2
  else if u.val = 8 then 3
  else if u.val = 7 then 4
  else 5

theorem dlog9_one : dlog9 1 = 0 := by decide

theorem dlog9_mul (u v : (ZMod 9)ˣ) :
    (dlog9 (u * v)).val ≡ (dlog9 u).val + (dlog9 v).val [MOD 6] := by
  revert u v; decide

theorem dlog9_neg (u : (ZMod 9)ˣ) :
    (dlog9 (-u)).val ≡ (dlog9 u).val + 3 [MOD 6] := by
  revert u; decide

theorem dlog9_inv (u : (ZMod 9)ˣ) :
    (dlog9 u⁻¹).val ≡ 6 - (dlog9 u).val [MOD 6] := by
  revert u; decide

theorem dlog9_bijective : Function.Bijective dlog9 := by
  decide

/-- `(ZMod 9)ˣ ≃* ZMod 2 × ZMod 3` via `dlog9` and Chinese Remainder. -/
def zmod9UnitsEquivZMod2ProdZMod3 : (ZMod 9)ˣ ≃* Multiplicative (ZMod 2 × ZMod 3) where
  toFun u := Multiplicative.ofAdd ((dlog9 u : ZMod 2), (dlog9 u : ZMod 3))
  invFun x :=
    let p := Multiplicative.toAdd x
    let g : (ZMod 9)ˣ := Units.mkOfMulEqOne 2 5 (by decide)
    g ^ ((3 * p.1.val + 4 * p.2.val) % 6)
  left_inv u := by revert u; decide
  right_inv x := by
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  map_mul' u v := by
    rw [← ofAdd_add]
    congr 1
    revert u v
    decide

/-! ## P2. Six Dirichlet characters mod 9, orthogonality, DFT, and Parseval -/

noncomputable def zeta6 : ℂ :=
  Complex.exp (Complex.I * Real.pi / 3)

theorem zeta6_pow_three : zeta6 ^ 3 = -1 := by
  rw [zeta6, ← Complex.exp_nat_mul]
  have harg : (3 : ℕ) * (Complex.I * Real.pi / 3) = Real.pi * Complex.I := by
    push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

theorem zeta6_pow_six : zeta6 ^ 6 = 1 := by
  calc
    zeta6 ^ 6 = (zeta6 ^ 3) ^ 2 := by ring
    _ = (-1) ^ 2 := by rw [zeta6_pow_three]
    _ = 1 := by norm_num

theorem zeta6_ne_one : zeta6 ≠ 1 := by
  intro h
  have h3 := congr_arg (· ^ 3) h
  rw [zeta6_pow_three, one_pow] at h3
  norm_num at h3

theorem zeta6_normSq : Complex.normSq zeta6 = 1 := by
  rw [Complex.normSq_eq_norm_sq, zeta6]
  have harg : Complex.I * Real.pi / 3 = ((Real.pi / 3 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I]
  norm_num

theorem star_zeta6 : star zeta6 = zeta6 ^ 5 := by
  have hmul : zeta6 * star zeta6 = 1 := by
    rw [Complex.star_def, Complex.mul_conj, zeta6_normSq]
    norm_num
  have hmul5 : zeta6 * zeta6 ^ 5 = 1 := by
    calc
      zeta6 * zeta6 ^ 5 = zeta6 ^ 6 := by ring
      _ = 1 := zeta6_pow_six
  have hne : zeta6 ≠ 0 := by
    intro h0
    rw [h0] at hmul5
    norm_num at hmul5
  exact mul_left_cancel₀ hne (hmul.trans hmul5.symm)

theorem zeta6_pow_mod (a b : ℕ) (hab : a ≡ b [MOD 6]) : zeta6 ^ a = zeta6 ^ b := by
  have helper : ∀ m n : ℕ, m ≡ n [MOD 6] → m ≤ n → zeta6 ^ m = zeta6 ^ n := by
    intro m n hmn hle
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hle).mp hmn
    have hn : n = m + 6 * k := by omega
    rw [hn, pow_add, pow_mul, zeta6_pow_six, one_pow, mul_one]
  rcases le_total a b with hle | hle
  · exact helper a b hab hle
  · exact (helper b a hab.symm hle).symm

/-- Dirichlet character `χ_k` mod 9 on `ZMod 9`. -/
noncomputable def chi9ZMod (k : Fin 6) (x : ZMod 9) : ℂ :=
  if h : IsUnit x then zeta6 ^ (k.val * (dlog9 h.unit).val) else 0

/-- Dirichlet character `χ_k` mod 9 on `ℕ`. -/
noncomputable def chi9 (k : Fin 6) (n : ℕ) : ℂ :=
  chi9ZMod k (n : ZMod 9)

theorem chi9_eq_zero_of_three_dvd (k : Fin 6) {n : ℕ} (h3 : 3 ∣ n) : chi9 k n = 0 := by
  have hnu : ¬ IsUnit (n : ZMod 9) := by
    obtain ⟨m, rfl⟩ := h3
    intro hu
    have h9 : IsUnit ((3 : ZMod 9) * (m : ZMod 9)) := by simpa [Nat.cast_mul] using hu
    have h3u : IsUnit (3 : ZMod 9) := isUnit_of_mul_isUnit_left h9
    revert h3u; decide
  simp [chi9, chi9ZMod, hnu]

theorem chi9_one (k : Fin 6) : chi9 k 1 = 1 := by
  have hu : IsUnit (1 : ZMod 9) := isUnit_one
  simp [chi9, chi9ZMod, hu, dlog9_one]

theorem chi9ZMod_mul (k : Fin 6) (x y : ZMod 9) :
    chi9ZMod k (x * y) = chi9ZMod k x * chi9ZMod k y := by
  by_cases hx : IsUnit x <;> by_cases hy : IsUnit y
  · have hxy : IsUnit (x * y) := hx.mul hy
    simp only [chi9ZMod, hx, hy, hxy, ↓reduceDIte, ← pow_add]
    apply zeta6_pow_mod
    have hunit : hxy.unit = hx.unit * hy.unit := by ext; rfl
    rw [hunit, ← mul_add]
    exact (dlog9_mul hx.unit hy.unit).mul_left k.val
  · have hxy : ¬ IsUnit (x * y) := fun h => hy (isUnit_of_mul_isUnit_right h)
    simp [chi9ZMod, hx, hy, hxy]
  · have hxy : ¬ IsUnit (x * y) := fun h => hx (isUnit_of_mul_isUnit_left h)
    simp [chi9ZMod, hx, hy, hxy]
  · have hxy : ¬ IsUnit (x * y) := fun h => hx (isUnit_of_mul_isUnit_left h)
    simp [chi9ZMod, hx, hy, hxy]

theorem chi9_mul (k : Fin 6) (m n : ℕ) : chi9 k (m * n) = chi9 k m * chi9 k n := by
  simp only [chi9, Nat.cast_mul, chi9ZMod_mul]

theorem chi9_periodic (k : Fin 6) (n : ℕ) : chi9 k (n + 9) = chi9 k n := by
  simp only [chi9, Nat.cast_add]
  rw [show ((9 : ℕ) : ZMod 9) = 0 by decide, add_zero]

theorem chi9ZMod_neg (k : Fin 6) (x : ZMod 9) :
    chi9ZMod k (-x) = (-1 : ℂ) ^ k.val * chi9ZMod k x := by
  by_cases hx : IsUnit x
  · have hnx : IsUnit (-x) := hx.neg
    simp only [chi9ZMod, hx, hnx, ↓reduceDIte]
    have hunit : hnx.unit = -hx.unit := by ext; rfl
    rw [hunit]
    rw [zeta6_pow_mod _ (k.val * ((dlog9 hx.unit).val + 3)) ((dlog9_neg hx.unit).mul_left k.val)]
    rw [mul_add, pow_add, show zeta6 ^ (k.val * 3) = (-1 : ℂ) ^ k.val by
      rw [mul_comm, pow_mul, zeta6_pow_three]]
    ring
  · have hnx : ¬ IsUnit (-x) := fun h => hx (by simpa using h.neg)
    simp [chi9ZMod, hx, hnx]

theorem chi9_orthogonality_row (k l : Fin 6) :
    (∑ u : (ZMod 9)ˣ, chi9ZMod k u * star (chi9ZMod l u)) = if k = l then 6 else 0 := by
  have hsum_zeta : ∀ m : ℕ, 0 < m → m < 6 → (∑ j : Fin 6, zeta6 ^ (m * j.val)) = 0 := by
    intro m hm0 hm6
    have hpow : ∀ j : Fin 6, zeta6 ^ (m * j.val) = (zeta6 ^ m) ^ j.val := fun j => by rw [pow_mul]
    simp_rw [hpow, Fin.sum_univ_six]
    have hne1 : zeta6 ^ m ≠ 1 := by
      intro h1
      have hre : Complex.exp (Complex.I * Real.pi * m / 3) = 1 := by
        rw [← h1, zeta6, ← Complex.exp_nat_mul]
        congr 1; ring
      obtain ⟨z, hz⟩ := Complex.exp_eq_one_iff.mp hre
      have hre2 := congr_arg (fun c : ℂ => c.im) hz
      have himL : (Complex.I * ↑Real.pi * ↑m / 3).im = (m : ℝ) * Real.pi / 3 := by
        simp [Complex.mul_im, Complex.div_ofNat]
        ring
      have himR : (↑z * (2 * ↑Real.pi * Complex.I)).im = (z : ℝ) * (2 * Real.pi) := by
        simp [Complex.mul_im]
      rw [himL, himR] at hre2
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hmz : (m : ℝ) = 6 * (z : ℝ) := by
        field_simp [hpi] at hre2
        linarith
      have hmz_int : (m : ℤ) = 6 * z := by exact_mod_cast hmz
      omega
    have hgeom : (zeta6 ^ m - 1) * (1 + zeta6 ^ m + (zeta6 ^ m) ^ 2 + (zeta6 ^ m) ^ 3 +
        (zeta6 ^ m) ^ 4 + (zeta6 ^ m) ^ 5) = (zeta6 ^ m) ^ 6 - 1 := by ring
    have h6 : (zeta6 ^ m) ^ 6 = 1 := by rw [← pow_mul, mul_comm m 6, pow_mul, zeta6_pow_six, one_pow]
    rw [h6, sub_self] at hgeom
    have hsum0 := (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne1)
    simpa [pow_zero, pow_one] using hsum0
  have h6_aux : ∀ a b : Fin 6, a.val + 6 - b.val ≡ a.val + 5 * b.val [MOD 6] := by decide
  have hterm : ∀ u : (ZMod 9)ˣ,
      chi9ZMod k u * star (chi9ZMod l u) =
      zeta6 ^ (((k.val + 6 - l.val) % 6) * (dlog9 u).val) := by
    intro u
    have hu : IsUnit (u : ZMod 9) := u.isUnit
    have hunit : hu.unit = u := by ext; rfl
    simp only [chi9ZMod, hu, ↓reduceDIte, hunit]
    rw [star_pow, star_zeta6, ← pow_mul, ← pow_add]
    apply zeta6_pow_mod
    have hmod : (k.val + 6 - l.val) % 6 ≡ k.val + 6 - l.val [MOD 6] := Nat.mod_modEq _ 6
    have h2 := (hmod.trans (h6_aux k l)).mul_right (dlog9 u).val
    rw [Nat.add_mul, Nat.mul_assoc] at h2
    exact h2.symm
  simp_rw [hterm]
  rw [Fintype.sum_equiv (Equiv.ofBijective dlog9 dlog9_bijective)
    (fun u => zeta6 ^ (((k.val + 6 - l.val) % 6) * (dlog9 u).val))
    (fun j => zeta6 ^ (((k.val + 6 - l.val) % 6) * j.val)) (fun _ => rfl)]
  by_cases hkl : k = l
  · subst hkl
    simp
  · have hne : (k.val + 6 - l.val) % 6 ≠ 0 := by
      intro h0
      have hdvd : 6 ∣ (k.val + 6 - l.val) := Nat.dvd_of_mod_eq_zero h0
      have hk := k.isLt; have hl := l.isLt
      have : k.val = l.val := by omega
      exact hkl (Fin.ext this)
    have hpos : 0 < (k.val + 6 - l.val) % 6 := Nat.pos_of_ne_zero hne
    have hlt : (k.val + 6 - l.val) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    simp [hkl, hsum_zeta _ hpos hlt]

theorem chi9_orthogonality_col (u v : (ZMod 9)ˣ) :
    (∑ k : Fin 6, chi9ZMod k u * star (chi9ZMod k v)) = if u = v then 6 else 0 := by
  have h6_aux : ∀ a b : Fin 6, a.val + 6 - b.val ≡ a.val + 5 * b.val [MOD 6] := by decide
  have hterm : ∀ k : Fin 6,
      chi9ZMod k u * star (chi9ZMod k v) =
      zeta6 ^ (k.val * (((dlog9 u).val + 6 - (dlog9 v).val) % 6)) := by
    intro k
    have hu : IsUnit (u : ZMod 9) := u.isUnit
    have hv : IsUnit (v : ZMod 9) := v.isUnit
    have hu_eq : hu.unit = u := by ext; rfl
    have hv_eq : hv.unit = v := by ext; rfl
    simp only [chi9ZMod, hu, hv, ↓reduceDIte, hu_eq, hv_eq]
    rw [star_pow, star_zeta6, ← pow_mul, ← pow_add]
    apply zeta6_pow_mod
    have hmod : ((dlog9 u).val + 6 - (dlog9 v).val) % 6 ≡ (dlog9 u).val + 6 - (dlog9 v).val [MOD 6] :=
      Nat.mod_modEq _ 6
    have h2 := (hmod.trans (h6_aux (dlog9 u) (dlog9 v))).mul_left k.val
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm k.val 5, Nat.mul_assoc] at h2
    exact h2.symm
  simp_rw [hterm]
  by_cases huv : u = v
  · subst huv
    simp
  · have hne : ((dlog9 u).val + 6 - (dlog9 v).val) % 6 ≠ 0 := by
      intro h0
      have hdvd : 6 ∣ ((dlog9 u).val + 6 - (dlog9 v).val) := Nat.dvd_of_mod_eq_zero h0
      have hu := (dlog9 u).isLt; have hv := (dlog9 v).isLt
      have heq : dlog9 u = dlog9 v := Fin.ext (by omega)
      exact huv (dlog9_bijective.1 heq)
    have hpos : 0 < ((dlog9 u).val + 6 - (dlog9 v).val) % 6 := Nat.pos_of_ne_zero hne
    have hlt : ((dlog9 u).val + 6 - (dlog9 v).val) % 6 < 6 := Nat.mod_lt _ (by norm_num)
    -- Reuse the row orthogonality sum with `k = ⟨m, hlt⟩, l = 0`
    have hrow := chi9_orthogonality_row ⟨((dlog9 u).val + 6 - (dlog9 v).val) % 6, hlt⟩ 0
    have hne0 : (⟨((dlog9 u).val + 6 - (dlog9 v).val) % 6, hlt⟩ : Fin 6) ≠ 0 := by
      intro h; apply hne; exact congr_arg Fin.val h
    simp only [hne0, ↓reduceIte] at hrow
    have heq_sum :
        (∑ k : Fin 6, zeta6 ^ (k.val * (((dlog9 u).val + 6 - (dlog9 v).val) % 6))) =
        (∑ w : (ZMod 9)ˣ, chi9ZMod ⟨((dlog9 u).val + 6 - (dlog9 v).val) % 6, hlt⟩ w * star (chi9ZMod 0 w)) := by
      rw [Fintype.sum_equiv (Equiv.ofBijective dlog9 dlog9_bijective).symm
        (fun k : Fin 6 => zeta6 ^ (k.val * (((dlog9 u).val + 6 - (dlog9 v).val) % 6)))
        (fun w : (ZMod 9)ˣ => chi9ZMod ⟨((dlog9 u).val + 6 - (dlog9 v).val) % 6, hlt⟩ w * star (chi9ZMod 0 w))]
      intro k
      have hw : IsUnit (((Equiv.ofBijective dlog9 dlog9_bijective).symm k : (ZMod 9)ˣ) : ZMod 9) :=
        ((Equiv.ofBijective dlog9 dlog9_bijective).symm k).isUnit
      have hunit : hw.unit = (Equiv.ofBijective dlog9 dlog9_bijective).symm k := by ext; rfl
      have hdk : dlog9 hw.unit = k := by
        rw [hunit]
        exact (Equiv.ofBijective dlog9 dlog9_bijective).apply_symm_apply k
      simp only [chi9ZMod, hw, ↓reduceDIte, hdk, Fin.val_zero, zero_mul, pow_zero, star_one, mul_one]
      rw [mul_comm]
    rw [heq_sum, hrow]
    simp [huv]

/-- Discrete Fourier Transform `M̂_k` and inverse DFT on `(ZMod 9)ˣ`, plus exact Parseval. -/
noncomputable def mod9DFT (M : (ZMod 9)ˣ → ℂ) (k : Fin 6) : ℂ :=
  ∑ u : (ZMod 9)ˣ, M u * star (chi9ZMod k u)

noncomputable def mod9IDFT (Mhat : Fin 6 → ℂ) (u : (ZMod 9)ˣ) : ℂ :=
  (1 / 6 : ℂ) * ∑ k : Fin 6, Mhat k * chi9ZMod k u

theorem mod9_dft_inversion_and_parseval (M : (ZMod 9)ˣ → ℂ) :
    (∀ u : (ZMod 9)ˣ, mod9IDFT (mod9DFT M) u = M u) ∧
    (∑ k : Fin 6, ‖mod9DFT M k‖ ^ 2 = 6 * ∑ u : (ZMod 9)ˣ, ‖M u‖ ^ 2) := by
  constructor
  · intro u
    simp only [mod9IDFT, mod9DFT, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ v : (ZMod 9)ˣ,
        (∑ k : Fin 6, M v * star (chi9ZMod k v) * chi9ZMod k u) =
        M v * (if u = v then 6 else 0) := by
      intro v
      have hcol := chi9_orthogonality_col u v
      rw [← hcol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    simp_rw [hinner]
    simp
    ring
  · have hnorm : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
      intro z
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hC : (∑ k : Fin 6, ((‖mod9DFT M k‖ ^ 2 : ℝ) : ℂ)) =
        (6 : ℂ) * ∑ u : (ZMod 9)ˣ, ((‖M u‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [hnorm]
      have hswap : ∀ u : (ZMod 9)ˣ,
          (∑ k : Fin 6, ∑ v : (ZMod 9)ˣ, M u * star (chi9ZMod k u) * (star (M v) * chi9ZMod k v)) =
          ∑ v : (ZMod 9)ˣ, M u * star (M v) * (if v = u then (6 : ℂ) else 0) := by
        intro u
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have hcol := chi9_orthogonality_col v u
        rw [← hcol, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hsum_ite : ∀ u : (ZMod 9)ˣ,
          (∑ v : (ZMod 9)ˣ, M u * star (M v) * (if v = u then (6 : ℂ) else 0)) =
          6 * (M u * star (M u)) := fun u => by
        simp [mul_comm]
      have hL : (∑ k : Fin 6, mod9DFT M k * star (mod9DFT M k)) =
          ∑ u : (ZMod 9)ˣ, 6 * (M u * star (M u)) := by
        calc
          (∑ k : Fin 6, mod9DFT M k * star (mod9DFT M k))
              = ∑ k : Fin 6, ∑ u : (ZMod 9)ˣ, ∑ v : (ZMod 9)ˣ,
                  M u * star (chi9ZMod k u) * (star (M v) * chi9ZMod k v) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [mod9DFT, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
          _ = ∑ u : (ZMod 9)ˣ, ∑ k : Fin 6, ∑ v : (ZMod 9)ˣ,
                  M u * star (chi9ZMod k u) * (star (M v) * chi9ZMod k v) := Finset.sum_comm
          _ = ∑ u : (ZMod 9)ˣ, ∑ v : (ZMod 9)ˣ, M u * star (M v) * (if v = u then (6 : ℂ) else 0) :=
                Finset.sum_congr rfl fun u _ => hswap u
          _ = ∑ u : (ZMod 9)ˣ, 6 * (M u * star (M u)) :=
                Finset.sum_congr rfl fun u _ => hsum_ite u
      rw [hL, ← Finset.mul_sum]
    exact_mod_cast hC

/-! ## P3. Principal L-series `L(s, χ₀) = (1 - 3⁻ˢ) ζ(s)` and `1 / L(s, χ_k)` for `1 < Re(s)` -/

theorem principal_L_series_eq_zeta_factor {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, chi9 0 n / (n : ℂ) ^ s) =
    (1 - (3 : ℂ) ^ (-s)) * ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s := by
  have hsumm_real : Summable fun n : ℕ => ((n : ℝ) ^ s.re)⁻¹ :=
    Real.summable_nat_rpow_inv.2 hs
  have hsumm : Summable fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s := by
    refine Summable.of_norm_bounded hsumm_real fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [CharP.cast_eq_zero, norm_div, norm_one]
      have hre0 : s ≠ 0 := by
        intro h0
        rw [h0] at hs
        norm_num at hs
      simp [Complex.zero_cpow hre0, Real.zero_rpow (by linarith)]
    · rw [norm_div, norm_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0), one_div]
  have hsplit : (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s) =
      (∑' n : ℕ, chi9 0 n / (n : ℂ) ^ s) +
      (3 : ℂ) ^ (-s) * ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s := by
    have hchi0 : ∀ n : ℕ, chi9 0 n = if 3 ∣ n then 0 else 1 := by
      intro n
      by_cases h3 : 3 ∣ n
      · simp [chi9_eq_zero_of_three_dvd 0 h3, h3]
      · have hcop9 : Nat.Coprime 9 n := by
          have hcop3 : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3
          simpa using hcop3.pow_left 2
        have hu : IsUnit (n : ZMod 9) := (ZMod.isUnit_iff_coprime n 9).mpr hcop9.symm
        simp [chi9, chi9ZMod, hu, h3]
    have hcop_summ : Summable fun n : ℕ => chi9 0 n / (n : ℂ) ^ s := by
      refine Summable.of_norm_bounded hsumm.norm fun n => ?_
      rw [hchi0 n]
      split_ifs <;> simp
    have hdecomp : (fun n : ℕ => (1 : ℂ) / (n : ℂ) ^ s) =
        (fun n : ℕ => chi9 0 n / (n : ℂ) ^ s + if 3 ∣ n then (1 : ℂ) / (n : ℂ) ^ s else 0) := by
      ext n
      rw [hchi0 n]
      split_ifs <;> ring
    have h3_ind_summ : Summable fun n : ℕ => if 3 ∣ n then (1 : ℂ) / (n : ℂ) ^ s else 0 := by
      refine Summable.of_norm_bounded hsumm.norm fun n => ?_
      split_ifs <;> simp
    conv_lhs => rw [hdecomp, Summable.tsum_add hcop_summ h3_ind_summ]
    congr 1
    have hmul3 : ∀ m : ℕ, (1 : ℂ) / ((3 * m : ℕ) : ℂ) ^ s = (3 : ℂ) ^ (-s) * ((1 : ℂ) / (m : ℂ) ^ s) := by
      intro m
      rw [Nat.cast_mul, show ((3 : ℕ) : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
        show ((m : ℕ) : ℂ) = ((m : ℝ) : ℂ) by norm_num,
        Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg m),
        Complex.cpow_neg]
      norm_num
      ring
    have htsum_div3 : (∑' n : ℕ, if 3 ∣ n then (1 : ℂ) / (n : ℂ) ^ s else 0) =
        ∑' m : ℕ, (1 : ℂ) / ((3 * m : ℕ) : ℂ) ^ s := by
      symm
      calc
        (∑' m : ℕ, (1 : ℂ) / ((3 * m : ℕ) : ℂ) ^ s)
            = ∑' m : ℕ, (fun n : ℕ => if 3 ∣ n then (1 : ℂ) / (n : ℂ) ^ s else 0) (3 * m) := by
              refine tsum_congr fun m => by simp
        _ = ∑' n : ℕ, (if 3 ∣ n then (1 : ℂ) / (n : ℂ) ^ s else 0) := by
              have hinj : Function.Injective (fun m : ℕ => 3 * m) := fun a b h => by
                dsimp at h
                omega
              exact hinj.tsum_eq (f := fun n : ℕ => if 3 ∣ n then (1 : ℂ) / (n : ℂ) ^ s else 0) (fun n hn => by
                by_cases h3 : 3 ∣ n
                · rcases h3 with ⟨m, hm⟩
                  exact ⟨m, hm.symm⟩
                · exfalso
                  simp [h3] at hn)
    rw [htsum_div3]
    simp_rw [hmul3]
    rw [tsum_mul_left]
  calc
    (∑' n : ℕ, chi9 0 n / (n : ℂ) ^ s)
        = (∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s) - (3 : ℂ) ^ (-s) * ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s := by
          conv_rhs => lhs; rw [hsplit]
          ring
    _ = (1 - (3 : ℂ) ^ (-s)) * ∑' n : ℕ, (1 : ℂ) / (n : ℂ) ^ s := by ring

theorem mod9_residue_class_sum_split (N : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N, if 3 ∣ n then 0 else f n) =
    ∑ r ∈ ({1, 2, 4, 5, 7, 8} : Finset ℕ),
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => n % 9 = r), f n := by
  have hpart : (Finset.Icc 1 N).filter (fun n => ¬ 3 ∣ n) =
      ({1, 2, 4, 5, 7, 8} : Finset ℕ).biUnion (fun r => (Finset.Icc 1 N).filter (fun n => n % 9 = r)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn, h3⟩
      refine ⟨n % 9, ?_, hn, rfl⟩
      have h9 : n % 9 < 9 := Nat.mod_lt n (by norm_num)
      have hm3 : (n % 9) % 3 ≠ 0 := by
        rw [Nat.mod_mod_of_dvd n (by decide)]
        exact Nat.dvd_iff_mod_eq_zero.not.mp h3
      omega
    · rintro ⟨r, hr, hn, hmod⟩
      refine ⟨hn, ?_⟩
      intro h3
      have : (n % 9) % 3 = 0 := by rw [Nat.mod_mod_of_dvd n (by decide)]; exact Nat.dvd_iff_mod_eq_zero.mp h3
      rw [hmod] at this
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num at this
  have hdisj : Set.PairwiseDisjoint ({1, 2, 4, 5, 7, 8} : Finset ℕ)
      (fun r => (Finset.Icc 1 N).filter (fun n => n % 9 = r)) := by
    intro r1 _ r2 _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_filter]
    intro n hn1 hn2
    exact hne (hn1.2.symm.trans hn2.2)
  have h1 : (∑ n ∈ Finset.Icc 1 N, if 3 ∣ n then 0 else f n) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ 3 ∣ n), f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by split_ifs <;> rfl
  rw [h1, hpart, Finset.sum_biUnion hdisj]

/-! ## P4. Exact Mertens–Principal-Channel Recursion & RH-Equivalent `O(X^α)` Bridge -/

def mertensM (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 N, (moebius n : ℤ)

def principalA (N : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc 1 N, if 3 ∣ n then 0 else (moebius n : ℤ)

theorem moebius_three_mul (n : ℕ) :
    moebius (3 * n) = if 3 ∣ n then 0 else -moebius n := by
  by_cases hn0 : n = 0
  · subst hn0; simp
  by_cases h3 : 3 ∣ n
  · have h9 : 3 ^ 2 ∣ 3 * n := by
      obtain ⟨k, rfl⟩ := h3
      exact ⟨k, by ring⟩
    have hnsq : ¬ Squarefree (3 * n) := fun hsq =>
      (by decide : ¬ IsUnit 3) (hsq 3 (by simpa [Nat.pow_two] using h9))
    have hm0 : moebius (3 * n) = 0 := by
      by_contra hne
      exact hnsq (moebius_ne_zero_iff_squarefree.mp hne)
    simp [h3, hm0]
  · have hcop : Nat.Coprime 3 n :=
      (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3
    rw [ArithmeticFunction.IsMultiplicative.map_mul_of_coprime ArithmeticFunction.isMultiplicative_moebius hcop]
    have hm3 : moebius 3 = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime (by decide)]
    simp [h3, hm3]

theorem mertens_eq_principal_sub (N : ℕ) :
    mertensM N = principalA N - principalA (N / 3) := by
  have hsplit : mertensM N = principalA N + ∑ n ∈ (Finset.Icc 1 N).filter (fun n => 3 ∣ n), (moebius n : ℤ) := by
    have hfilter := Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) (fun n => 3 ∣ n) (fun n => (moebius n : ℤ))
    have hpa : principalA N = ∑ x ∈ (Finset.Icc 1 N).filter (fun x => ¬ 3 ∣ x), (moebius x : ℤ) := by
      rw [principalA, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => by split_ifs <;> rfl
    rw [mertensM, hpa]
    linarith
  have hbij : (∑ n ∈ (Finset.Icc 1 N).filter (fun n => 3 ∣ n), (moebius n : ℤ)) = -principalA (N / 3) := by
    have hmap : (Finset.Icc 1 N).filter (fun n => 3 ∣ n) = (Finset.Icc 1 (N / 3)).image (fun m => 3 * m) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨?_, ?_⟩, rfl⟩ <;> omega
      · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
        refine ⟨⟨by omega, ?_⟩, ⟨m, rfl⟩⟩
        exact le_trans (Nat.mul_le_mul_left 3 hmN) (Nat.mul_div_le N 3)
    rw [hmap, Finset.sum_image (fun a _ b _ hab => by omega)]
    rw [principalA, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [moebius_three_mul]
    split_ifs <;> simp
  linarith

theorem principal_eq_sum_mertens_div (N K : ℕ) (hK : N < 3 ^ (K + 1)) :
    principalA N = ∑ j ∈ Finset.range (K + 1), mertensM (N / 3 ^ j) := by
  induction K generalizing N with
  | zero =>
    have hlt3 : N < 3 := by simpa using hK
    have hdiv : N / 3 = 0 := Nat.div_eq_of_lt hlt3
    have hm := mertens_eq_principal_sub N
    rw [hdiv] at hm
    have hA0 : principalA 0 = 0 := by simp [principalA]
    rw [hA0, sub_zero] at hm
    simp [hm]
  | succ K ih =>
    have hdiv_lt : N / 3 < 3 ^ (K + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by norm_num)]
      simpa [_root_.pow_succ] using hK
    have hrec := ih (N / 3) hdiv_lt
    have hm := mertens_eq_principal_sub N
    have hsum_shift : ∑ j ∈ Finset.range (K + 2), mertensM (N / 3 ^ j) =
        mertensM N + ∑ j ∈ Finset.range (K + 1), mertensM (N / 3 ^ (j + 1)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hdiv_pow : ∀ j, N / 3 ^ (j + 1) = (N / 3) / 3 ^ j := by
      intro j
      rw [_root_.pow_succ', Nat.div_div_eq_div_mul]
    simp_rw [hdiv_pow] at hsum_shift
    rw [← hrec] at hsum_shift
    linarith

theorem mertens_O_iff_principal_O (α : ℝ) (hα : 0 < α) :
    ((∃ C ≥ 0, ∀ N ≥ 1, |(principalA N : ℝ)| ≤ C * (N : ℝ) ^ α) →
      ∃ C' ≥ 0, ∀ N ≥ 1, |(mertensM N : ℝ)| ≤ C' * (N : ℝ) ^ α) ∧
    ((∃ C ≥ 0, ∀ N ≥ 1, |(mertensM N : ℝ)| ≤ C * (N : ℝ) ^ α) →
      ∃ C' ≥ 0, ∀ N ≥ 1, |(principalA N : ℝ)| ≤ C' * (N : ℝ) ^ α) := by
  constructor
  · rintro ⟨C, hC, hbound⟩
    refine ⟨2 * C, by linarith, fun N hN => ?_⟩
    have hm : (mertensM N : ℝ) = (principalA N : ℝ) - (principalA (N / 3) : ℝ) := by
      exact_mod_cast mertens_eq_principal_sub N
    rw [hm]
    have h1 := hbound N hN
    have h2 : |(principalA (N / 3) : ℝ)| ≤ C * (N : ℝ) ^ α := by
      by_cases hdiv : N / 3 = 0
      · simp [hdiv, principalA]
        positivity
      · have hpos : 1 ≤ N / 3 := Nat.pos_of_ne_zero hdiv
        have hb := hbound (N / 3) hpos
        have hle : ((N / 3 : ℕ) : ℝ) ^ α ≤ (N : ℝ) ^ α := by
          apply Real.rpow_le_rpow (Nat.cast_nonneg _)
          · exact_mod_cast Nat.div_le_self N 3
          · exact le_of_lt hα
        exact le_trans hb (mul_le_mul_of_nonneg_left hle hC)
    calc
      |(principalA N : ℝ) - (principalA (N / 3) : ℝ)|
          ≤ |(principalA N : ℝ)| + |(principalA (N / 3) : ℝ)| := abs_sub _ _
      _ ≤ C * (N : ℝ) ^ α + C * (N : ℝ) ^ α := add_le_add h1 h2
      _ = (2 * C) * (N : ℝ) ^ α := by ring
  · rintro ⟨C, hC, hbound⟩
    let r : ℝ := (3 : ℝ) ^ (-α)
    have hr_pos : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt : r < 1 := by
      dsimp only [r]
      rw [Real.rpow_neg (by norm_num)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) hα)
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
    refine ⟨C / (1 - r), div_nonneg hC (le_of_lt h1r), fun N hN => ?_⟩
    obtain ⟨K, hK⟩ : ∃ K : ℕ, N < 3 ^ (K + 1) :=
      ⟨N, Nat.lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 3)) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N))⟩
    have hsum : (principalA N : ℝ) = ∑ j ∈ Finset.range (K + 1), (mertensM (N / 3 ^ j) : ℝ) := by
      exact_mod_cast principal_eq_sum_mertens_div N K hK
    rw [hsum]
    have hterm : ∀ j ∈ Finset.range (K + 1),
        |(mertensM (N / 3 ^ j) : ℝ)| ≤ C * (N : ℝ) ^ α * r ^ j := by
      intro j _
      by_cases hdiv : N / 3 ^ j = 0
      · simp [hdiv, mertensM]
        positivity
      · have hpos : 1 ≤ N / 3 ^ j := Nat.pos_of_ne_zero hdiv
        have hb := hbound (N / 3 ^ j) hpos
        have hle_real : ((N / 3 ^ j : ℕ) : ℝ) ≤ (N : ℝ) / ((3 : ℝ) ^ j) := by
          have h3j : (0 : ℝ) < (3 : ℝ) ^ j := pow_pos (by norm_num) j
          rw [le_div_iff₀ h3j]
          exact_mod_cast Nat.div_mul_le_self N (3 ^ j)
        have hpow_le : ((N / 3 ^ j : ℕ) : ℝ) ^ α ≤ ((N : ℝ) / ((3 : ℝ) ^ j)) ^ α :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) hle_real (le_of_lt hα)
        have hsplit : ((N : ℝ) / ((3 : ℝ) ^ j)) ^ α = (N : ℝ) ^ α * r ^ j := by
          rw [Real.div_rpow (Nat.cast_nonneg N) (pow_nonneg (by norm_num) j),
            ← Real.rpow_natCast (3 : ℝ) j, ← Real.rpow_mul (by norm_num),
            mul_comm (j : ℝ) α, Real.rpow_mul (by norm_num),
            Real.rpow_natCast, div_eq_mul_inv, ← inv_pow, ← Real.rpow_neg (by norm_num)]
        rw [hsplit] at hpow_le
        calc
          |(mertensM (N / 3 ^ j) : ℝ)| ≤ C * ((N / 3 ^ j : ℕ) : ℝ) ^ α := hb
          _ ≤ C * ((N : ℝ) ^ α * r ^ j) := mul_le_mul_of_nonneg_left hpow_le hC
          _ = C * (N : ℝ) ^ α * r ^ j := by ring
    have hgeom : ∑ j ∈ Finset.range (K + 1), r ^ j ≤ 1 / (1 - r) := by
      rw [geom_sum_eq (ne_of_lt hr_lt)]
      have hnum : r ^ (K + 1) - 1 = -(1 - r ^ (K + 1)) := by ring
      have hden : r - 1 = -(1 - r) := by ring
      rw [hnum, hden, neg_div_neg_eq]
      exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg (le_of_lt hr_pos) _)) (le_of_lt h1r)
    calc
      |∑ j ∈ Finset.range (K + 1), (mertensM (N / 3 ^ j) : ℝ)|
          ≤ ∑ j ∈ Finset.range (K + 1), |(mertensM (N / 3 ^ j) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (K + 1), C * (N : ℝ) ^ α * r ^ j := Finset.sum_le_sum hterm
      _ = C * (N : ℝ) ^ α * ∑ j ∈ Finset.range (K + 1), r ^ j := by rw [← Finset.mul_sum]
      _ ≤ C * (N : ℝ) ^ α * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hgeom (mul_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg N) _))
      _ = (C / (1 - r)) * (N : ℝ) ^ α := by ring

/-! ## P5. Modular Möbius Convolution & Bilinear Sum Identity -/

noncomputable def aMod9 (k : Fin 6) (n : ℕ) : ℂ :=
  (moebius n : ℂ) * chi9 k n

theorem modular_mumu_convolution (k : Fin 6) {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, aMod9 k d * aMod9 k (n / d)) =
    chi9 k n * ((moebius * moebius) n : ℂ) := by
  have hterm : ∀ d ∈ n.divisors,
      aMod9 k d * aMod9 k (n / d) = chi9 k n * ((moebius d : ℂ) * (moebius (n / d) : ℂ)) := by
    intro d hd
    have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hprod : d * (n / d) = n := Nat.mul_div_cancel' hdvd
    have hchi : chi9 k d * chi9 k (n / d) = chi9 k n := by
      rw [← chi9_mul, hprod]
    calc
      aMod9 k d * aMod9 k (n / d)
          = (chi9 k d * chi9 k (n / d)) * ((moebius d : ℂ) * (moebius (n / d) : ℂ)) := by
            simp only [aMod9]; ring
      _ = chi9 k n * ((moebius d : ℂ) * (moebius (n / d) : ℂ)) := by rw [hchi]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  congr 1
  rw [ArithmeticFunction.mul_apply, Int.cast_sum]
  symm
  refine Finset.sum_nbij' (fun x => x.1) (fun d => (d, n / d)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2, (Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩, hn⟩
  · intro d hd
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1, hn⟩
  · intro x hx
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hpos : 0 < x.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
    apply Prod.ext
    · rfl
    · rw [← hprod]; exact Nat.mul_div_cancel_left x.2 hpos
  · intro d _; rfl
  · intro x hx
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hpos : 0 < x.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
    have hx2 : n / x.1 = x.2 := by rw [← hprod]; exact Nat.mul_div_cancel_left x.2 hpos
    rw [hx2, Int.cast_mul]

theorem modular_mumu_bilinear_sum (k : Fin 6) (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, chi9 k n * ((moebius * moebius) n : ℂ)) =
    ∑ p ∈ (Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun p => p.1 * p.2 ≤ N),
      aMod9 k p.1 * aMod9 k p.2 := by
  have hLHS : (∑ n ∈ Finset.Icc 1 N, chi9 k n * ((moebius * moebius) n : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors, aMod9 k d * aMod9 k (n / d) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    exact (modular_mumu_convolution k hn0).symm
  rw [hLHS, Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun s => (s.2, s.1 / s.2))
    (fun p => ⟨p.1 * p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hs
    rcases hs with ⟨⟨hs1, hsN⟩, ⟨hdvd, _⟩⟩
    have hdpos : 0 < s.2 := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega
    have hqpos : 0 < s.1 / s.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hdpos
    have hdle : s.2 ≤ N := le_trans (Nat.le_of_dvd (by omega) hdvd) hsN
    have hqle : s.1 / s.2 ≤ N := le_trans (Nat.div_le_self _ _) hsN
    have hprod : s.2 * (s.1 / s.2) = s.1 := Nat.mul_div_cancel' hdvd
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨hdpos, hdle⟩, ⟨hqpos, hqle⟩⟩, by rw [hprod]; exact hsN⟩
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨⟨hp1, _⟩, ⟨hp2, _⟩⟩, hle⟩
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
    refine ⟨⟨Nat.mul_pos hp1 hp2, hle⟩, ⟨⟨p.2, rfl⟩, Nat.ne_of_gt (Nat.mul_pos hp1 hp2)⟩⟩
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hs
    ext
    · exact Nat.mul_div_cancel' hs.2.1
    · rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    ext
    · rfl
    · exact Nat.mul_div_cancel_left p.2 hp.1.1.1
  · intro s _; rfl

/-! ## P6. Explicit No-Go Counterexample: Character Orthogonality Alone Does Not Force Cancellation -/

theorem orthogonality_nogo_counterexample (N : ℕ) :
    let f : ℕ → ℂ := fun n => if n % 9 = 1 then 1 else 0
    (∑ n ∈ Finset.Icc 1 N, f n).re = (((N + 8) / 9 : ℕ) : ℝ) := by
  intro f
  have hsum : (∑ n ∈ Finset.Icc 1 N, f n) = (((Finset.Icc 1 N).filter (fun n => n % 9 = 1)).card : ℂ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => by simp [f]
  have hcard : ((Finset.Icc 1 N).filter (fun n => n % 9 = 1)).card = (N + 8) / 9 := by
    have himg : (Finset.Icc 1 N).filter (fun n => n % 9 = 1) =
        (Finset.range ((N + 8) / 9)).image (fun m => 9 * m + 1) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, hmod⟩
        refine ⟨n / 9, ?_, by omega⟩
        omega
      · rintro ⟨m, hm, rfl⟩
        refine ⟨⟨by omega, by omega⟩, by omega⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  rw [hsum, hcard]
  simp

#print axioms RH.ModularPhaseMod9.zmod9_units_card
#print axioms RH.ModularPhaseMod9.zmod9_generator_powers
#print axioms RH.ModularPhaseMod9.chi9_mul
#print axioms RH.ModularPhaseMod9.chi9_periodic
#print axioms RH.ModularPhaseMod9.chi9_eq_zero_of_three_dvd
#print axioms RH.ModularPhaseMod9.chi9ZMod_neg
#print axioms RH.ModularPhaseMod9.chi9_orthogonality_row
#print axioms RH.ModularPhaseMod9.chi9_orthogonality_col
#print axioms RH.ModularPhaseMod9.mod9_dft_inversion_and_parseval
#print axioms RH.ModularPhaseMod9.principal_L_series_eq_zeta_factor
#print axioms RH.ModularPhaseMod9.mod9_residue_class_sum_split
#print axioms RH.ModularPhaseMod9.mertens_eq_principal_sub
#print axioms RH.ModularPhaseMod9.principal_eq_sum_mertens_div
#print axioms RH.ModularPhaseMod9.mertens_O_iff_principal_O
#print axioms RH.ModularPhaseMod9.modular_mumu_convolution
#print axioms RH.ModularPhaseMod9.modular_mumu_bilinear_sum
#print axioms RH.ModularPhaseMod9.orthogonality_nogo_counterexample

end RH.ModularPhaseMod9
