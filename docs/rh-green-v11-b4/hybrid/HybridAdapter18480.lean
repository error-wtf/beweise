import New.Main

/-!
# HybridAdapter18480 — Formal Hybrid Bridge (`grh-compact@72fead1`, Lean `v4.35.0`)

**PROVENANCE WARNING:** This file is the **HYBRID** adapter — it imports `New.Main` from the
external reference `lsernau/grh-lean@72fead1` (`grh-compact/`, Lean `v4.35.0`, Mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`) and is compiled **strictly** inside the `v4.35.0`
reference build environment (NO mixing with local `v4.35.0-rc4` `.olean`s).

It does **NOT** constitute an independent proof of the Riemann Hypothesis, and it does **NOT**
call `New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis`, or `Challenge`.
Instead, it connects:
1. the concrete modulus specialization `Q = 18480`, `d ≡ 9239 [MOD 18480]`,
2. the exact propositional equality between `primeError d 18480 x` and our centered remainder
   `R_dQ d 18480 x = ∑_{n ≤ x, n ≡ 1 mod 18480} Λ(n)(1 - (n/d))(1/n - 1/x) - log x / φ(18480) - c_d`,
3. the arithmetic producer `eventually_primeError_le_rpow` (yielding `R_dQ ≤ x^{-1/2 + ε}` for all
   `ε > 0` via `η = min (ε/16) (1/200)`), and
4. `entireL_ne_zero_of_primeError_le` + the functional equation of `ζ`, producing
   `hybrid_riemannHypothesis : RiemannHypothesis`.
-/

set_option autoImplicit false
open scoped BigOperators
open Filter Finset Real Complex ArithmeticFunction DirichletCharacter

namespace HybridB4

/-- Concrete `Parameters` instance for `Q = 18480` and prime `d ≡ 9239 [MOD 18480]`. -/
def parameters18480 (d : ℕ) (hd_prime : d.Prime) (hd_mod : d ≡ 9239 [MOD 18480]) : Parameters where
  N₀ := 18480
  d := d
  dvd_N₀ := dvd_rfl
  d_prime := hd_prime
  d_congr := by
    have hmod : d % 18480 = 9239 := by simpa [Nat.ModEq] using hd_mod
    have hdiv_add : d = 18480 * (d / 18480) + 9239 := by
      have := Nat.div_add_mod d 18480
      omega
    constructor
    · refine ⟨2 * (d / 18480) + 1, ?_⟩
      omega
    · intro hdvd
      have : (d + 1) % 18480 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      omega

/-- Our explicit centered weighted prime remainder `R_{d,Q}(x)`. -/
noncomputable def R_dQ (d Q : ℕ) [Fact d.Prime] [NeZero Q] (x : ℝ) : ℝ :=
  (∑ n ∈ Icc 1 ⌊x⌋₊,
    if n % Q = 1 then vonMangoldt n * (1 - (legendreSym d (n : ℤ) : ℝ)) *
      ((1 : ℝ) / (n : ℝ) - 1 / x) else 0) -
  Real.log x / (Nat.totient Q : ℝ) -
  (logDerivMean d Q 1).re

/-- Exact propositional equality between `primeError d 18480 x` and `R_dQ d 18480 x` for `x > 0`. -/
theorem primeError_eq_R_dQ {d : ℕ} [Fact d.Prime] {x : ℝ} (hx : 0 < x) :
    primeError d 18480 x = R_dQ d 18480 x := by
  unfold primeError R_dQ lambdaSum
  have hsum : (∑ k ∈ Icc 1 ⌊x⌋₊, lambdaClass d 18480 k / (k : ℝ) * (k : ℝ) ^ 0) / x ^ 0 -
      (∑ k ∈ Icc 1 ⌊x⌋₊, lambdaClass d 18480 k / (k : ℝ) * (k : ℝ) ^ 1) / x ^ 1 =
      ∑ n ∈ Icc 1 ⌊x⌋₊,
        if n % 18480 = 1 then vonMangoldt n * (1 - (legendreSym d (n : ℤ) : ℝ)) *
          ((1 : ℝ) / (n : ℝ) - 1 / x) else 0 := by
    rw [pow_zero, div_one, pow_one, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      exact_mod_cast (by omega : 0 < n)
    have hlam : lambdaClass d 18480 n =
        if n % 18480 = 1 then vonMangoldt n * (1 - (legendreSym d (n : ℤ) : ℝ)) else 0 := by
      have hiff : ((n : ZMod 18480) = 1) ↔ n % 18480 = 1 := by
        rw [show (1 : ZMod 18480) = ((1 : ℕ) : ZMod 18480) by norm_num,
            ZMod.natCast_eq_natCast_iff, Nat.ModEq]
      unfold lambdaClass ArithmeticFunction.vonMangoldt.residueClass
      rw [chiK_eq_legendreSym]
      by_cases hm : n % 18480 = 1
      · simp [Set.indicator, hiff.mpr hm, hm]
      · simp [Set.indicator, mt hiff.mp hm, hm]
    rw [hlam]
    split_ifs
    · simp only [pow_zero, mul_one, pow_one]
      field_simp [hn_pos.ne', hx.ne']
    · simp
  linarith [hsum]

/-- Arithmetic producer specialization: for any `ε > 0`, `R_dQ d 18480 x ≤ x ^ (-1/2 + ε)`
eventually as `x → ∞`, using ONLY `eventually_primeError_le_rpow` with `η = min (ε/16) (1/200)`. -/
theorem eventually_R_dQ_le_rpow {d : ℕ} [Fact d.Prime] (hd_mod : d ≡ 9239 [MOD 18480])
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, R_dQ d 18480 x ≤ x ^ (-1 / 2 + ε) := by
  let P := parameters18480 d Fact.out hd_mod
  let η : ℝ := min (ε / 16) (1 / 200)
  have hη : 0 < η / 6 ∧ η < 1 / 100 := by
    constructor
    · have : 0 < η := lt_min (by linarith) (by norm_num)
      linarith
    · have : η ≤ 1 / 200 := min_le_right _ _
      linarith
  have h8η : 8 * η ≤ ε := by
    have : η ≤ ε / 16 := min_le_left _ _
    linarith
  filter_upwards [eventually_primeError_le_rpow P hη, Filter.eventually_ge_atTop (1 : ℝ)]
    with x hx hx1
  have hx_pos : 0 < x := by linarith
  have heq : R_dQ d 18480 x = primeError d 18480 x := (primeError_eq_R_dQ hx_pos).symm
  rw [heq]
  have hx' : primeError d 18480 x ≤ x ^ (8 * η + 2⁻¹ - 1) := hx
  exact hx'.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith))

/-- Exact zero-free half-plane for `ζ` (`Re s > 1/2`, `s ≠ 1`), proved strictly from
`eventually_primeError_le_rpow` and `entireL_ne_zero_of_primeError_le` (NOT `New.grh`). -/
theorem hybrid_riemannZeta_ne_zero_of_half_lt_re {s : ℂ} (hs : 1 / 2 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s ≠ 0 := by
  intro hz
  let β : ℝ := (min s.re 1 + 1 / 2) / 2
  have hβ_gt : 1 / 2 < β := by
    have hmin : 1 / 2 < min s.re 1 := lt_min hs (by norm_num)
    dsimp only [β]; linarith
  have hβ_lt_re : β < s.re := by
    have hmin_le : min s.re 1 ≤ s.re := min_le_left _ _
    have hmin_gt : 1 / 2 < min s.re 1 := lt_min hs (by norm_num)
    dsimp only [β]; linarith
  let η : ℝ := min ((β - 1 / 2) / 16) (1 / 200)
  have hη : 0 < η / 6 ∧ η < 1 / 100 := by
    constructor
    · have : 0 < η := lt_min (by linarith) (by norm_num)
      linarith
    · have : η ≤ 1 / 200 := min_le_right _ _
      linarith
  let β' : ℝ := 8 * η + 1 / 2
  have hβ'_gt : 1 / 2 < β' := by
    have : 0 < η := lt_min (by linarith) (by norm_num)
    dsimp only [β']; linarith
  have hβ'_lt : β' < s.re := by
    have : η ≤ (β - 1 / 2) / 16 := min_le_left _ _
    dsimp only [β']; linarith
  have hsq_eq : (9239 : ZMod 18480) * (9239 : ZMod 18480) = 1 := by
    have hnat : 9239 * 9239 = 18480 * 4619 + 1 := by norm_num
    rw [show (9239 : ZMod 18480) = ((9239 : ℕ) : ZMod 18480) by norm_num,
        ← Nat.cast_mul, hnat, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self]
    simp
  have hunit : IsUnit (9239 : ZMod 18480) :=
    IsUnit.of_mul_eq_one (9239 : ZMod 18480) hsq_eq
  have hbound : ∀ d : Nat.Primes, (d.1 : ZMod 18480) = 9239 →
      (d.1 % 8 = 7 ∧ (18480 : ℕ).Coprime d.1) ∧
      ∀ᶠ x : ℝ in atTop, primeError d.1 18480 x ≤ x ^ (β' - 1) := fun d hd => by
    have hd_mod : d.1 ≡ 9239 [MOD 18480] := by
      have hv := congrArg ZMod.val hd
      rw [ZMod.val_natCast] at hv
      have h9239 : (9239 : ZMod 18480).val = 9239 := by
        rw [show (9239 : ZMod 18480) = ((9239 : ℕ) : ZMod 18480) by norm_num, ZMod.val_natCast]
      rw [h9239] at hv
      exact hv
    let P := parameters18480 d.1 d.2 hd_mod
    refine ⟨⟨P.instHeegD.2, (P.coprime_N₁_d 0).coprime_mul_right⟩, ?_⟩
    have hpe := eventually_primeError_le_rpow P hη
    have hexp : 8 * η + (2 : ℝ)⁻¹ - 1 = β' - 1 := by dsimp only [β']; norm_num
    rw [hexp] at hpe
    exact hpe
  have hne : entireL (1 : DirichletCharacter ℂ 18480) s ≠ 0 :=
    entireL_ne_zero_of_primeError_le hβ'_gt hunit hbound s hβ'_lt (1 : DirichletCharacter ℂ 18480)
  have hL0 : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 18480) s = 0 := by
    have hchg := (DirichletCharacter.LFunction_changeLevel (one_dvd 18480)
      (χ := (1 : DirichletCharacter ℂ 1)) (s := s)) (Or.inr hs1)
    have h1eq : (1 : DirichletCharacter ℂ 1).changeLevel (one_dvd 18480) =
        (1 : DirichletCharacter ℂ 18480) := by
      ext x; simp
    rw [h1eq] at hchg
    rw [hchg]
    have hz_L : DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s = riemannZeta s := by
      rw [DirichletCharacter.LFunction_modOne_eq]
    rw [hz_L, hz, zero_mul]
  have hent0 : entireL (1 : DirichletCharacter ℂ 18480) s = 0 := by
    rw [entireL, ite_eq_left rfl, DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs1]
    have htriv : DirichletCharacter.LFunctionTrivChar 18480 s =
        DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 18480) s := by
      simp [DirichletCharacter.LFunction]
    rw [htriv, hL0, mul_zero]
  exact hne hent0

/-- Hybrid proof of Mathlib's `RiemannHypothesis`, strictly routed through
`eventually_primeError_le_rpow` → `entireL_ne_zero_of_primeError_le` → functional equation
(NOT calling `New.grh` / `riemannHypothesis` / `New.zeta_zeros_on_line`). -/
theorem hybrid_riemannHypothesis : RiemannHypothesis := by
  intro s hs htriv hs1
  by_contra hne_half
  rcases lt_or_gt_of_ne hne_half with hlt | hgt
  · have hre_gt : 1 / 2 < (1 - s).re := by simp [Complex.sub_re]; linarith
    have h1s_ne1 : 1 - s ≠ 1 := by
      intro h
      have hs0 : s = 0 := by linear_combination -h
      subst hs0
      simp [riemannZeta_zero] at hs
    have hcomp : completedRiemannZeta (1 - s) = 0 := by
      rw [completedRiemannZeta_one_sub]
      have hG : Complex.Gammaℝ s ≠ 0 := by
        intro hGz
        rw [Complex.Gammaℝ_eq_zero_iff] at hGz
        obtain ⟨n, hn⟩ := hGz
        have hpos_or_neg : n = 0 ∨ ∃ m : ℕ, n = m + 1 :=
          Nat.eq_zero_or_pos n |>.imp id (fun hp => ⟨n - 1, by omega⟩)
        rcases hpos_or_neg with rfl | ⟨m, rfl⟩
        · simp at hn; subst hn; simp [riemannZeta_zero] at hs
        · apply htriv ⟨m, ?_⟩
          push_cast at hn ⊢; linear_combination hn
      have hs_ne0 : s ≠ 0 := by
        intro h; subst h; simp [riemannZeta_zero] at hs
      have hdef := riemannZeta_def_of_ne_zero hs_ne0
      rw [hs] at hdef
      exact (div_eq_zero_iff.mp hdef.symm).resolve_right hG
    have hz1s : riemannZeta (1 - s) = 0 := by
      have h1s_ne0 : 1 - s ≠ 0 := by intro h; rw [h, zero_re] at hre_gt; norm_num at hre_gt
      rw [riemannZeta_def_of_ne_zero h1s_ne0, hcomp, zero_div]
    exact hybrid_riemannZeta_ne_zero_of_half_lt_re hre_gt h1s_ne1 hz1s
  · exact hybrid_riemannZeta_ne_zero_of_half_lt_re hgt hs1 hs

end HybridB4

#check HybridB4.parameters18480
#check HybridB4.primeError_eq_R_dQ
#check HybridB4.eventually_R_dQ_le_rpow
#check HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re
#check HybridB4.hybrid_riemannHypothesis
#print axioms HybridB4.eventually_R_dQ_le_rpow
#print axioms HybridB4.hybrid_riemannHypothesis

open Lean in
run_cmd do
  let e ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let axs ← Lean.Elab.Command.liftCoreM (Lean.collectAxioms `HybridB4.hybrid_riemannHypothesis)
  let extra := axs.toList.filter fun a => !allowed.contains a
  let mut bad : Nat := extra.length
  let mut forbiddenHits : List Name := []
  let forbiddenRoots : List Name := [`New.grh, `New.zeros_on_line, `New.zeta_zeros_on_line, `riemannHypothesis, `Challenge]
  let mut visited : NameSet := {}
  let mut stack : List Name := [`HybridB4.hybrid_riemannHypothesis]
  while !stack.isEmpty do
    let cur := stack.head!
    stack := stack.tail!
    if visited.contains cur then continue
    visited := visited.insert cur
    if forbiddenRoots.contains cur then
      forbiddenHits := cur :: forbiddenHits
      bad := bad + 1
    if let some ci := e.find? cur then
      let used := ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]
      for u in used do
        if !visited.contains u then
          stack := u :: stack
  logInfo m!"HYBRID_AUDIT axioms={axs.toList} extra={extra} visited={visited.size} forbiddenHits={forbiddenHits} BAD={bad}"
