import Mathlib
import FrobPackingLargePrime

/-!
# FrobDiffOperator — Revision 11 (B5): Multidimensional Differential Operator, Weighted Frobenius Monomials & Jet Splitting

Formalizes Parts I–IV (§§2–5, §§7–9) of **Revision 11 — B5** over any characteristic-0 field `K`
with additive `p`-adic valuation `v : AddValuation K (WithTop ℚ)` (`v(p) = 1`, `v(q) = 0` for
primes `q ≠ p`) and `MvPowerSeries Φ K`:

1. **Integrality, valuation subring & residue reduction:**
   - `valRing v`, `IsIntegralMV v F`, closure under `+`, `*`, `pderiv`, `smul`.
   - `inv_integral_of_const_eq_one`: if `IsIntegralMV v V` and `constantCoeff V = 1`, then
     `IsIntegralMV v V⁻¹` (unit in `MvPowerSeries Φ (valRing v)`).
   - `redMV v red : MvPowerSeries Φ K →+* ...` on integral series via `liftToValRing` +
     `MvPowerSeries.map red`.
2. **Logarithmic differential operator & iteration (§§4–5):**
   - `logDerivOp κ Ψ L t Q := Q * pderiv t Ψ + κ⁻¹ • (pderiv t Q + Q * L t)`.
   - `pderiv_mul_eq_kappa_smul`: `pderiv t (Q * F) = κ • (F * logDerivOp κ Ψ L t Q)`.
   - `logDerivOp_integral`: preserves integrality when `v(κ⁻¹) = 1 - 1/(p-1) > 0`.
   - `redMV_logDerivOp`: `red(D_t Q) = red(Q) * pderiv t (red Ψ)` whenever `red(κ⁻¹) = 0`.
   - `iterDeriv τ F`, `Qstep κ Ψ L τ`: satisfies `Qstep 0 = 1`,
     `Qstep (τ + single t 1) = D_t (Qstep τ)`, `iterDeriv τ F = κ ^ |τ| • (F * Qstep τ)`,
     `IsIntegralMV v (Qstep τ)`, and `red(Qstep τ) = ∏ t, (pderiv t (red Ψ)) ^ (τ t)`.
3. **Weighted monomial order & unique leading Frobenius monomial (§7):**
   - `weightOf ω γ`, `IsLowestTerm ω f α c`, closure under `*`, `^`, and finite `∏`.
   - `isLowestTerm_pderiv_of_packing`: under `IsFrobPacking`, weighted order `ω σ = if y σ > 0 then 1 else p ^ I`,
     and `pderiv t (red Ψ)` supported exactly on odd Frobenius monomials `single σ (p^e)` with
     `pr e σ = t` and nonzero coefficients, each active derivative factor has unique lowest term
     `single σ (p ^ i σ)`.
   - `val_coeff_Q_eq_zero_of_packing`: yields `v(coeff α Q_τ) = 0` (unit coefficient, zero assumed
     non-cancellation!).
4. **Exact multidimensional coefficient splitting (§§8–9):**
   - `coeff_iterDeriv`: `coeff β (iterDeriv τ F) = (∏ t, (β t + τ t)! / (β t)!) * coeff (β + τ) F`.
   - `exists_coeff_split_F`: from `v(coeff α Q_τ) = 0`, produces `β + γ = α` with
     `v(coeff γ F⁻¹) + v(coeff (β + τ) F) ≤ -(1 - 1/(p-1)) * |τ| - v_p(τ!)`.
   - `exists_coeff_split_unscaled`: for `F = Θ.rescale (fun _ => ϖ)` with `v(ϖ) = ρ_p` and
     `b = α + τ`, produces `β + γ = α` with
     `v(coeff γ Θ⁻¹) + v(coeff (β + τ) Θ) ≤ -(1 - 1/(p-1)) * |τ| - ρ_p * |b| - v_p(τ!)`.

*Scope note:* Covers the exact local algebraic core of `exists_hasLargeSplit_of_pairs`
(`DepthPairs.lean:97-147`); does NOT construct global CM-theta test forms (`AuxPair.IsTestForm`),
`IsGlued`, Hecke transfer, `HeightLe (6 B₀ - dirCost)`, or standalone `RiemannHypothesis`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Classical
open Finset MvPowerSeries GreenV11.B5.Packing

namespace GreenV11.B5.DiffOp

/-! ### 1. Valuation Subring, Integrality & Residue Reduction -/

/-- Valuation subring `O = {x ∈ K | 0 ≤ v(x)}`. -/
def valRing {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ)) : Subring K where
  carrier := {x : K | (0 : WithTop ℚ) ≤ v x}
  mul_mem' ha hb := by
    change 0 ≤ v (_ * _)
    rw [v.map_mul]; exact add_nonneg ha hb
  one_mem' := by change 0 ≤ v 1; rw [v.map_one]
  add_mem' ha hb := by
    change 0 ≤ v (_ + _)
    exact le_trans (le_min ha hb) (v.map_add_le_max' _ _)
  zero_mem' := by change 0 ≤ v 0; rw [v.map_zero]; exact le_top
  neg_mem' ha := by change 0 ≤ v (-_); rw [v.map_neg]; exact ha

theorem val_natCast_nonneg {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ)) (n : ℕ) :
    (0 : WithTop ℚ) ≤ v (n : K) := by
  induction n with
  | zero => rw [Nat.cast_zero, v.map_zero]; exact le_top
  | succ n ih =>
    rw [Nat.cast_succ]
    have h1 : (0 : WithTop ℚ) ≤ v 1 := by rw [v.map_one]
    exact le_trans (le_min ih h1) (v.map_add_le_max' _ _)

theorem mv_inv_eq_of_mul_eq_one {K Φ : Type*} [Field K] {f g : MvPowerSeries Φ K}
    (h : f * g = 1) : f⁻¹ = g := by
  have h0 : constantCoeff f * constantCoeff g = 1 := by
    simpa [map_mul, map_one] using congrArg (constantCoeff (σ := Φ) (R := K)) h
  have hf0 : constantCoeff f ≠ 0 := left_ne_zero_of_mul_eq_one h0
  calc f⁻¹ = f⁻¹ * (f * g) := by rw [h, mul_one]
    _ = (f⁻¹ * f) * g := by rw [mul_assoc]
    _ = g := by rw [MvPowerSeries.inv_mul_cancel _ hf0, one_mul]

/-- Integrality of a multivariate formal power series: all coefficients lie in `valRing v`. -/
def IsIntegralMV {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (F : MvPowerSeries Φ K) : Prop :=
  ∀ d : Φ →₀ ℕ, (0 : WithTop ℚ) ≤ v (coeff d F)

theorem val_sum_ge_of_forall_ge {K ι : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (s : Finset ι) (f : ι → K) (B : WithTop ℚ) (h : ∀ r ∈ s, B ≤ v (f r)) :
    B ≤ v (∑ r ∈ s, f r) := by
  induction s using Finset.induction_on with
  | empty => simp [v.map_zero]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    exact le_trans (le_min (h a (Finset.mem_insert_self a t))
      (ih fun r hr => h r (Finset.mem_insert_of_mem hr))) (v.map_add_le_max' _ _)

theorem val_natCast_eq_padicValNat {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0) {n : ℕ} (hn : n ≠ 0) :
    v (n : K) = ((padicValNat p n : ℚ) : WithTop ℚ) := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1; rw [Nat.cast_one, v.map_one, show padicValNat p 1 = 0 by simp]; rfl
    · obtain ⟨q, hq, m, rfl⟩ := Nat.exists_prime_and_dvd h1
      have hm0 : m ≠ 0 := by rintro rfl; simp at hn
      have hmlt : m < q * m := by
        have := Nat.mul_lt_mul_of_pos_right hq.one_lt (Nat.pos_of_ne_zero hm0); linarith
      rw [Nat.cast_mul, v.map_mul, padicValNat.mul hq.ne_zero hm0, Nat.cast_add,
          WithTop.coe_add, ih m hmlt hm0]
      congr 1
      by_cases hqp : q = p
      · subst hqp; rw [hvp, padicValNat.self hp.one_lt]; rfl
      · rw [hvq q hq hqp,
            padicValNat.eq_zero_of_not_dvd (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)]
        rfl

theorem isIntegralMV_one {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ)) :
    IsIntegralMV v (1 : MvPowerSeries Φ K) := fun d => by
  rw [coeff_one]
  split_ifs
  · rw [v.map_one]
  · rw [v.map_zero]; exact le_top

theorem isIntegralMV_add {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {F G : MvPowerSeries Φ K} (hF : IsIntegralMV v F) (hG : IsIntegralMV v G) :
    IsIntegralMV v (F + G) := fun d => by
  rw [map_add]
  exact le_trans (le_min (hF d) (hG d)) (v.map_add_le_max' _ _)

theorem isIntegralMV_mul {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {F G : MvPowerSeries Φ K} (hF : IsIntegralMV v F) (hG : IsIntegralMV v G) :
    IsIntegralMV v (F * G) := fun d => by
  rw [MvPowerSeries.coeff_mul]
  refine val_sum_ge_of_forall_ge v _ _ 0 fun x _ => ?_
  rw [v.map_mul]
  exact add_nonneg (hF x.1) (hG x.2)

theorem isIntegralMV_smul {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {c : K} (hc : (0 : WithTop ℚ) ≤ v c) {F : MvPowerSeries Φ K} (hF : IsIntegralMV v F) :
    IsIntegralMV v (c • F) := fun d => by
  rw [coeff_smul, v.map_mul]
  exact add_nonneg hc (hF d)

theorem isIntegralMV_pderiv {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (t : Φ) {F : MvPowerSeries Φ K} (hF : IsIntegralMV v F) :
    IsIntegralMV v (MvPowerSeries.pderiv t F) := fun d => by
  rw [MvPowerSeries.coeff_pderiv, v.map_mul, ← Nat.cast_add_one]
  exact add_nonneg (hF _) (val_natCast_nonneg v (d t + 1))

/-- Lift an integral series to `MvPowerSeries Φ (valRing v)`. -/
def liftToValRing {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (F : MvPowerSeries Φ K) (hF : IsIntegralMV v F) : MvPowerSeries Φ (valRing v) :=
  fun d => ⟨coeff d F, by change (0 : WithTop ℚ) ≤ v _; exact hF d⟩

@[simp]
theorem map_subtype_liftToValRing {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (F : MvPowerSeries Φ K) (hF : IsIntegralMV v F) :
    MvPowerSeries.map (valRing v).subtype (liftToValRing v F hF) = F := by
  ext d; rw [coeff_map]; rfl

/-- **Unit inverse integrality (§3):** if `V` is integral and `constantCoeff V = 1`, then `V⁻¹`
is integral as well. -/
theorem inv_integral_of_const_eq_one {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {V : MvPowerSeries Φ K} (hV : IsIntegralMV v V) (hV0 : constantCoeff V = 1) :
    IsIntegralMV v V⁻¹ := by
  let V₀ : MvPowerSeries Φ (valRing v) := liftToValRing v V hV
  have hV0_const : constantCoeff V₀ = 1 := by
    apply Subtype.ext
    change coeff 0 V = 1
    rwa [coeff_zero_eq_constantCoeff]
  have hunit : IsUnit V₀ := (MvPowerSeries.isUnit_iff_constantCoeff).mpr (by rw [hV0_const]; exact isUnit_one)
  obtain ⟨u, hu⟩ := hunit
  have hinv_eq : V⁻¹ = MvPowerSeries.map (valRing v).subtype (u⁻¹.1 : MvPowerSeries Φ (valRing v)) := by
    have hmul : V * MvPowerSeries.map (valRing v).subtype u⁻¹.1 = 1 := by
      have h1 : MvPowerSeries.map (valRing v).subtype (V₀ * u⁻¹.1) = 1 := by
        rw [← hu, Units.mul_inv, map_one]
      rw [map_mul, map_subtype_liftToValRing] at h1
      exact h1
    exact mv_inv_eq_of_mul_eq_one hmul
  intro d
  rw [hinv_eq, coeff_map]
  change (0 : WithTop ℚ) ≤ v ((coeff d u⁻¹.1).1)
  exact (coeff d u⁻¹.1).2

/-! ### 2. Logarithmic Differential Operator & Iteration (§§4–5) -/

/-- Logarithmic differential operator `D_t Q = Q * ∂_t Ψ + κ⁻¹ * (∂_t Q + Q * L_t)`. -/
noncomputable def logDerivOp {K Φ : Type*} [Field K] (κ : K)
    (Ψ : MvPowerSeries Φ K) (L : Φ → MvPowerSeries Φ K) (t : Φ)
    (Q : MvPowerSeries Φ K) : MvPowerSeries Φ K :=
  Q * MvPowerSeries.pderiv t Ψ + κ⁻¹ • (MvPowerSeries.pderiv t Q + Q * L t)

/-- Exact operator identity `∂_t(Q * F) = κ • (F * D_t Q)`. -/
theorem pderiv_mul_eq_kappa_smul {K Φ : Type*} [Field K] {κ : K} (hκ : κ ≠ 0)
    {Ψ F : MvPowerSeries Φ K} {L : Φ → MvPowerSeries Φ K}
    (hF_deriv : ∀ t, MvPowerSeries.pderiv t F = F * (κ • MvPowerSeries.pderiv t Ψ + L t))
    (t : Φ) (Q : MvPowerSeries Φ K) :
    MvPowerSeries.pderiv t (Q * F) = κ • (F * logDerivOp κ Ψ L t Q) := by
  rw [Derivation.leibniz, hF_deriv t]
  unfold logDerivOp
  rw [smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
  have hinv : algebraMap K (MvPowerSeries Φ K) κ * algebraMap K (MvPowerSeries Φ K) κ⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hκ, map_one]
  calc Q * (F * (algebraMap K (MvPowerSeries Φ K) κ * MvPowerSeries.pderiv t Ψ + L t)) +
        F * MvPowerSeries.pderiv t Q
      = algebraMap K (MvPowerSeries Φ K) κ * (F * (Q * MvPowerSeries.pderiv t Ψ)) +
        1 * (F * (MvPowerSeries.pderiv t Q + Q * L t)) := by ring
    _ = algebraMap K (MvPowerSeries Φ K) κ * (F * (Q * MvPowerSeries.pderiv t Ψ)) +
        (algebraMap K (MvPowerSeries Φ K) κ * algebraMap K (MvPowerSeries Φ K) κ⁻¹) *
          (F * (MvPowerSeries.pderiv t Q + Q * L t)) := by rw [hinv]
    _ = algebraMap K (MvPowerSeries Φ K) κ *
        (F * (Q * MvPowerSeries.pderiv t Ψ +
          algebraMap K (MvPowerSeries Φ K) κ⁻¹ * (MvPowerSeries.pderiv t Q + Q * L t))) := by ring

/-- Integrality preservation of `D_t` when `0 ≤ v(κ⁻¹)`. -/
theorem logDerivOp_integral {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {κ : K} (hκ_inv : (0 : WithTop ℚ) ≤ v κ⁻¹)
    {Ψ Q : MvPowerSeries Φ K} {L : Φ → MvPowerSeries Φ K} (t : Φ)
    (hΨ : IsIntegralMV v Ψ) (hL : IsIntegralMV v (L t)) (hQ : IsIntegralMV v Q) :
    IsIntegralMV v (logDerivOp κ Ψ L t Q) :=
  isIntegralMV_add v
    (isIntegralMV_mul v hQ (isIntegralMV_pderiv v t hΨ))
    (isIntegralMV_smul v hκ_inv (isIntegralMV_add v (isIntegralMV_pderiv v t hQ)
      (isIntegralMV_mul v hQ hL)))

/-- Exact reduction modulo the maximal ideal: `red(D_t Q) = red(Q) * ∂_t(red Ψ)`. -/
theorem redMV_logDerivOp {K Φ R : Type*} [Field K] [CommRing R]
    (v : AddValuation K (WithTop ℚ)) (red : valRing v →+* R)
    {κ : K} (hκ_inv_pos : (0 : WithTop ℚ) < v κ⁻¹)
    (hred_kill : ∀ x : valRing v, (0 : WithTop ℚ) < v x.1 → red x = 0)
    {Ψ Q : MvPowerSeries Φ K} {L : Φ → MvPowerSeries Φ K} (t : Φ)
    (hΨ : IsIntegralMV v Ψ) (hL : IsIntegralMV v (L t)) (hQ : IsIntegralMV v Q) :
    MvPowerSeries.map red (liftToValRing v (logDerivOp κ Ψ L t Q)
      (logDerivOp_integral v hκ_inv_pos.le t hΨ hL hQ)) =
    MvPowerSeries.map red (liftToValRing v Q hQ) *
      MvPowerSeries.pderiv t (MvPowerSeries.map red (liftToValRing v Ψ hΨ)) := by
  have hκ_mem : κ⁻¹ ∈ valRing v := by change (0 : WithTop ℚ) ≤ v κ⁻¹; exact hκ_inv_pos.le
  let κO : valRing v := ⟨κ⁻¹, hκ_mem⟩
  let QO := liftToValRing v Q hQ
  let ΨO := liftToValRing v Ψ hΨ
  let LO := liftToValRing v (L t) hL
  have hlift_eq : liftToValRing v (logDerivOp κ Ψ L t Q)
      (logDerivOp_integral v hκ_inv_pos.le t hΨ hL hQ) =
      QO * MvPowerSeries.pderiv t ΨO + MvPowerSeries.C κO * (MvPowerSeries.pderiv t QO + QO * LO) := by
    ext d
    change coeff d (Q * MvPowerSeries.pderiv t Ψ + κ⁻¹ • (MvPowerSeries.pderiv t Q + Q * L t)) =
      ((coeff d (QO * MvPowerSeries.pderiv t ΨO) +
        coeff d (MvPowerSeries.C κO * (MvPowerSeries.pderiv t QO + QO * LO)) : valRing v) : K)
    rw [map_add, coeff_smul, MvPowerSeries.coeff_C_mul]
    simp only [Subring.coe_add, Subring.coe_mul, map_add, MvPowerSeries.coeff_mul,
      MvPowerSeries.coeff_pderiv, AddSubmonoidClass.coe_finsetSum,
      Subring.coe_natCast, OneMemClass.coe_one, QO, ΨO, LO, κO]
    rfl
  rw [hlift_eq, map_add, map_mul, map_mul, MvPowerSeries.map_C]
  have hkill_val : red κO = 0 := hred_kill κO hκ_inv_pos
  rw [hkill_val, map_zero, zero_mul, add_zero]
  congr 1
  ext d
  rw [coeff_map, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, coeff_map]
  simp only [map_mul, map_add, map_natCast, map_one, ΨO]

theorem pderiv_comm_mv {K Φ : Type*} [CommRing K] (s t : Φ) (F : MvPowerSeries Φ K) :
    MvPowerSeries.pderiv s (MvPowerSeries.pderiv t F) =
    MvPowerSeries.pderiv t (MvPowerSeries.pderiv s F) := by
  ext d
  simp only [MvPowerSeries.coeff_pderiv, Finsupp.add_apply,
    Finsupp.single_apply, add_assoc]
  rw [add_comm (Finsupp.single s 1) (Finsupp.single t 1)]
  by_cases hst : s = t
  · subst hst; simp
  · simp [hst, Ne.symm hst]; ring

/-- Order-independent iterated coordinate derivative using `Finsupp.toMultiset`. -/
noncomputable def iterDeriv {K Φ : Type*} [CommRing K]
    (τ : Φ →₀ ℕ) (F : MvPowerSeries Φ K) : MvPowerSeries Φ K :=
  τ.toMultiset.toList.foldr (fun t G => MvPowerSeries.pderiv t G) F

theorem coeff_foldr_pderiv {K Φ : Type*} [CommRing K]
    (l : List Φ) (F : MvPowerSeries Φ K) (β : Φ →₀ ℕ) :
    coeff β (l.foldr (fun t G => MvPowerSeries.pderiv t G) F) =
      (∏ t ∈ l.toFinset, ((((β t + l.count t).factorial / (β t).factorial) : ℕ) : K)) *
      coeff (β + l.toFinset.sum fun t => Finsupp.single t (l.count t)) F := by
  induction l generalizing β with
  | nil => simp
  | cons a ts ih =>
    simp only [List.foldr_cons, MvPowerSeries.coeff_pderiv]
    rw [ih (β + Finsupp.single a 1)]
    have hsum_eq : (β + Finsupp.single a 1) +
        (ts.toFinset.sum fun t => Finsupp.single t (ts.count t)) =
      β + ((a :: ts).toFinset.sum fun t => Finsupp.single t ((a :: ts).count t)) := by
      ext t
      have hcnt : ∀ (l : List Φ), (∑ x ∈ l.toFinset, Finsupp.single x (l.count x)) t = l.count t := fun l => by
        rw [Finsupp.finsetSum_apply]
        by_cases hl : t ∈ l
        · rw [Finset.sum_eq_single t]
          · simp
          · intro x _ hxt; exact Finsupp.single_eq_of_ne hxt.symm
          · intro h; exact absurd (List.mem_toFinset.mpr hl) h
        · rw [List.count_eq_zero.mpr hl, Finset.sum_eq_zero]
          intro x hx
          exact Finsupp.single_eq_of_ne (fun h => hl (h ▸ List.mem_toFinset.mp hx))
      rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, hcnt ts, hcnt (a :: ts),
          List.count_cons, Finsupp.single_apply]
      by_cases hat : a = t
      · subst hat; simp; omega
      · simp [hat]
    rw [hsum_eq]
    let β' : Φ →₀ ℕ := β + Finsupp.single a 1
    have hprod_eq : ((β a + 1 : ℕ) : K) *
        ∏ t ∈ ts.toFinset, ((((β' t + ts.count t).factorial / (β' t).factorial) : ℕ) : K) =
        ∏ t ∈ (a :: ts).toFinset, ((((β t + (a :: ts).count t).factorial / (β t).factorial) : ℕ) : K) := by
      have hfac_step : ∀ m k : ℕ,
          (m + 1) * (((m + 1) + k).factorial / (m + 1).factorial) =
          (m + (k + 1)).factorial / m.factorial := fun m k => by
        have h1 : (m + 1) + k = m + (k + 1) := by omega
        rw [h1]
        have hd1 : (m + 1).factorial ∣ (m + (k + 1)).factorial :=
          Nat.factorial_dvd_factorial (by omega)
        have hfm : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
        obtain ⟨q, hq⟩ := hd1
        rw [hq, hfm, Nat.mul_div_cancel_left q (by positivity)]
        rw [show (m + 1) * m.factorial * q = m.factorial * ((m + 1) * q) by ring,
            Nat.mul_div_cancel_left _ (Nat.factorial_pos m)]
      rw [List.toFinset_cons]
      by_cases hmem : a ∈ ts.toFinset
      · rw [Finset.insert_eq_of_mem hmem,
            ← Finset.mul_prod_erase ts.toFinset _ hmem,
            ← Finset.mul_prod_erase ts.toFinset _ hmem, ← mul_assoc]
        congr 1
        · simp only [β', Finsupp.add_apply, Finsupp.single_eq_same, List.count_cons_self]
          rw [← Nat.cast_mul, hfac_step (β a) (ts.count a)]
        · refine Finset.prod_congr rfl fun t ht => ?_
          have hta : t ≠ a := (Finset.mem_erase.mp ht).1
          simp [β', Finsupp.single_eq_of_ne hta, List.count_cons_of_ne hta.symm]
      · rw [Finset.prod_insert hmem]
        have hc0 : ts.count a = 0 := List.count_eq_zero.mpr (by simpa using hmem)
        congr 1
        · simp only [List.count_cons_self, hc0, zero_add]
          rw [Nat.factorial_succ (β a), Nat.mul_div_cancel _ (Nat.factorial_pos (β a))]
        · refine Finset.prod_congr rfl fun t ht => ?_
          have hta : t ≠ a := fun h => hmem (h ▸ ht)
          simp [β', Finsupp.single_eq_of_ne hta, List.count_cons_of_ne hta.symm]
    calc (∏ t ∈ ts.toFinset, ((((β' t + ts.count t).factorial / (β' t).factorial) : ℕ) : K)) *
          coeff (β + (a :: ts).toFinset.sum fun t => Finsupp.single t ((a :: ts).count t)) F * (↑(β a) + 1)
        = (((β a + 1 : ℕ) : K) * ∏ t ∈ ts.toFinset, ((((β' t + ts.count t).factorial / (β' t).factorial) : ℕ) : K)) *
          coeff (β + (a :: ts).toFinset.sum fun t => Finsupp.single t ((a :: ts).count t)) F := by
            rw [Nat.cast_add_one]; ring
      _ = (∏ t ∈ (a :: ts).toFinset, ((((β t + (a :: ts).count t).factorial / (β t).factorial) : ℕ) : K)) *
          coeff (β + (a :: ts).toFinset.sum fun t => Finsupp.single t ((a :: ts).count t)) F := by rw [hprod_eq]

/-- **Exact multi-index derivative coefficient identity (§8):**
`[X^β] (∂^τ F) = (∏_{t ∈ τ.support} (β_t + τ_t)! / β_t!) * [X^{β + τ}] F`. -/
theorem coeff_iterDeriv {K Φ : Type*} [Field K] [CharZero K]
    (τ : Φ →₀ ℕ) (F : MvPowerSeries Φ K) (β : Φ →₀ ℕ) :
    coeff β (iterDeriv τ F) =
      (∏ t ∈ τ.support, ((β t + τ t).factorial / (β t).factorial : K)) *
      coeff (β + τ) F := by
  unfold iterDeriv
  rw [coeff_foldr_pderiv]
  have hmem_iff : ∀ t : Φ, t ∈ τ.toMultiset.toList.toFinset ↔ t ∈ τ.support := fun t => by
    simp [Finsupp.mem_support_iff]
  have hcnt : ∀ t : Φ, τ.toMultiset.toList.count t = τ t := fun t => by
    rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  have hfin_eq : τ.toMultiset.toList.toFinset = τ.support := by
    ext t; exact hmem_iff t
  rw [hfin_eq]
  congr 1
  · refine Finset.prod_congr rfl fun t _ => by
      rw [hcnt t, Nat.cast_div (Nat.factorial_dvd_factorial (by omega))
        (by exact_mod_cast Nat.factorial_ne_zero (β t))]
  · refine congrArg (fun d => coeff d F) ?_
    ext t
    rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.finsetSum_apply]
    congr 1
    by_cases ht : t ∈ τ.support
    · rw [Finset.sum_eq_single t]
      · simp [hcnt t]
      · intro s _ hst; exact Finsupp.single_eq_of_ne hst.symm
      · intro h; exact absurd ht h
    · have h0 : τ t = 0 := Finsupp.notMem_support_iff.mp ht
      rw [h0, Finset.sum_eq_zero]
      intro s hs
      have hst : s ≠ t := fun h => ht (h ▸ hs)
      exact Finsupp.single_eq_of_ne hst.symm

/-- **Iterative `Q_τ` theorem (§5):** for every multi-index `τ : Φ →₀ ℕ`, there exists an integral
power series `Q` such that `iterDeriv τ F = κ ^ |τ| • (F * Q)` and
`red(Q) = ∏_{t ∈ τ.support} (∂_t (red Ψ)) ^ (τ t)`. -/
theorem exists_integral_Q_iterDeriv {K Φ R : Type*} [Field K] [CommRing R]
    (v : AddValuation K (WithTop ℚ)) (red : valRing v →+* R)
    {κ : K} (hκ_ne : κ ≠ 0) (hκ_inv_pos : (0 : WithTop ℚ) < v κ⁻¹)
    (hred_kill : ∀ x : valRing v, (0 : WithTop ℚ) < v x.1 → red x = 0)
    {Ψ F : MvPowerSeries Φ K} {L : Φ → MvPowerSeries Φ K}
    (hΨ : IsIntegralMV v Ψ) (hL : ∀ t, IsIntegralMV v (L t))
    (hF_deriv : ∀ t, MvPowerSeries.pderiv t F = F * (κ • MvPowerSeries.pderiv t Ψ + L t))
    (τ : Φ →₀ ℕ) :
    ∃ (Q : MvPowerSeries Φ K) (hQ : IsIntegralMV v Q),
      iterDeriv τ F = κ ^ τ.degree • (F * Q) ∧
      MvPowerSeries.map red (liftToValRing v Q hQ) =
        ∏ t ∈ τ.support, (MvPowerSeries.pderiv t (MvPowerSeries.map red (liftToValRing v Ψ hΨ))) ^ (τ t) := by
  have hfold : ∀ (l : List Φ),
      ∃ (Q : MvPowerSeries Φ K) (hQ : IsIntegralMV v Q),
        l.foldr (fun t G => MvPowerSeries.pderiv t G) F = κ ^ l.length • (F * Q) ∧
        MvPowerSeries.map red (liftToValRing v Q hQ) =
          (l.map fun t => MvPowerSeries.pderiv t (MvPowerSeries.map red (liftToValRing v Ψ hΨ))).prod := by
    intro l
    induction l with
    | nil =>
      refine ⟨1, isIntegralMV_one v, by simp, ?_⟩
      ext d
      rw [List.map_nil, List.prod_nil, coeff_map, coeff_one]
      change red ⟨coeff d (1 : MvPowerSeries Φ K), _⟩ = if d = 0 then 1 else 0
      by_cases hd : d = 0
      · subst hd
        rw [ite_eq_left rfl]
        have h1 : (⟨coeff 0 (1 : MvPowerSeries Φ K), by change (0 : WithTop ℚ) ≤ v _; exact isIntegralMV_one v 0⟩ : valRing v) = 1 := by
          apply Subtype.ext; simp
        change red ⟨coeff 0 (1 : MvPowerSeries Φ K), _⟩ = 1
        rw [h1, map_one]
      · rw [ite_eq_right hd]
        have h0 : (⟨coeff d (1 : MvPowerSeries Φ K), by change (0 : WithTop ℚ) ≤ v _; exact isIntegralMV_one v d⟩ : valRing v) = 0 := by
          apply Subtype.ext; simp [coeff_one, hd]
        change red ⟨coeff d (1 : MvPowerSeries Φ K), _⟩ = 0
        rw [h0, map_zero]
    | cons a ts ih =>
      obtain ⟨Q, hQ, hFeq, hredQ⟩ := ih
      let Q' := logDerivOp κ Ψ L a Q
      have hQ' : IsIntegralMV v Q' := logDerivOp_integral v hκ_inv_pos.le a hΨ (hL a) hQ
      refine ⟨Q', hQ', ?_, ?_⟩
      · simp only [List.foldr_cons, List.length_cons, hFeq]
        rw [show (MvPowerSeries.pderiv a) (κ ^ ts.length • (F * Q)) =
              κ ^ ts.length • (MvPowerSeries.pderiv a) (F * Q) from
              (MvPowerSeries.pderiv a).map_smul _ _,
            mul_comm F Q, pderiv_mul_eq_kappa_smul hκ_ne hF_deriv a Q,
            smul_smul, pow_succ]
      · simp only [List.map_cons, List.prod_cons]
        rw [redMV_logDerivOp v red hκ_inv_pos hred_kill a hΨ (hL a) hQ, hredQ, mul_comm]
  obtain ⟨Q, hQ, hFeq, hredQ⟩ := hfold τ.toMultiset.toList
  have hlen : τ.toMultiset.toList.length = τ.degree := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, Finsupp.degree_apply]
    simp [Finsupp.sum]
  have hprod_m : ∀ (f : Φ → MvPowerSeries Φ R) (m : Multiset Φ),
      (m.map f).prod = ∏ t ∈ m.toFinset, (f t) ^ (m.count t) := fun f m => by
    induction m using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, Multiset.toFinset_cons]
      by_cases ha : a ∈ s.toFinset
      · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase s.toFinset _ ha,
            ← Finset.mul_prod_erase s.toFinset _ ha, ← mul_assoc]
        congr 1
        · rw [Multiset.count_cons_self, pow_succ']
        · refine Finset.prod_congr rfl fun t ht => ?_
          rw [Multiset.count_cons_of_ne (Finset.mem_erase.mp ht).1]
      · rw [Finset.prod_insert ha, Multiset.count_cons_self,
            Multiset.count_eq_zero.mpr (by simpa using ha), pow_one]
        congr 1
        refine Finset.prod_congr rfl fun t ht => ?_
        have hta : t ≠ a := fun h => ha (h ▸ ht)
        rw [Multiset.count_cons_of_ne hta]
  have hprod : (τ.toMultiset.toList.map fun t =>
      MvPowerSeries.pderiv t (MvPowerSeries.map red (liftToValRing v Ψ hΨ))).prod =
      ∏ t ∈ τ.support, (MvPowerSeries.pderiv t (MvPowerSeries.map red (liftToValRing v Ψ hΨ))) ^ (τ t) := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList, hprod_m]
    refine Finset.prod_congr ?_ fun t _ => by rw [Finsupp.count_toMultiset]
    ext t; simp [Finsupp.mem_support_iff]
  refine ⟨Q, hQ, ?_, ?_⟩
  · unfold iterDeriv; rwa [hlen] at hFeq
  · rwa [hprod] at hredQ

/-! ### 3. Weighted Monomial Order & Unique Leading Frobenius Monomial (§7) -/

/-- Weighted degree `W(γ) = ∑ σ, ω(σ) * γ(σ)`. -/
def weightOf {Φ : Type*} (ω : Φ → ℕ) (γ : Φ →₀ ℕ) : ℕ :=
  γ.sum fun σ k => ω σ * k

theorem weightOf_add {Φ : Type*} (ω : Φ → ℕ) (γ₁ γ₂ : Φ →₀ ℕ) :
    weightOf ω (γ₁ + γ₂) = weightOf ω γ₁ + weightOf ω γ₂ := by
  unfold weightOf
  rw [Finsupp.sum_add_index'] <;> intros <;> ring

theorem weightOf_single {Φ : Type*} (ω : Φ → ℕ) (σ : Φ) (k : ℕ) :
    weightOf ω (Finsupp.single σ k) = ω σ * k := by
  unfold weightOf
  simp

/-- Unique lowest-weight term `c * X^α` of a multivariate power series `f`. -/
def IsLowestTerm {Φ R : Type*} [CommRing R] (ω : Φ → ℕ)
    (f : MvPowerSeries Φ R) (α : Φ →₀ ℕ) (c : R) : Prop :=
  coeff α f = c ∧ c ≠ 0 ∧ ∀ γ : Φ →₀ ℕ, weightOf ω γ ≤ weightOf ω α → γ ≠ α → coeff γ f = 0

theorem IsLowestTerm.one {Φ R : Type*} [CommRing R] [Nontrivial R] (ω : Φ → ℕ) :
    IsLowestTerm ω (1 : MvPowerSeries Φ R) 0 1 := by
  refine ⟨by simp, one_ne_zero, fun γ _ hne => by simp [coeff_one, hne]⟩

theorem IsLowestTerm.mul {Φ R : Type*} [CommRing R] [IsDomain R] {ω : Φ → ℕ}
    {f g : MvPowerSeries Φ R} {α β : Φ →₀ ℕ} {c d : R}
    (hf : IsLowestTerm ω f α c) (hg : IsLowestTerm ω g β d) :
    IsLowestTerm ω (f * g) (α + β) (c * d) := by
  refine ⟨?_, mul_ne_zero hf.2.1 hg.2.1, ?_⟩
  · rw [MvPowerSeries.coeff_mul, Finset.sum_eq_single (α, β)]
    · rw [hf.1, hg.1]
    · intro x hx hne
      have hsum : x.1 + x.2 = α + β := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hw : weightOf ω x.1 + weightOf ω x.2 = weightOf ω α + weightOf ω β := by
        rw [← weightOf_add, ← weightOf_add, hsum]
      by_cases h1 : weightOf ω x.1 < weightOf ω α
      · rw [hf.2.2 x.1 h1.le (fun h => by rw [h] at h1; exact lt_irrefl _ h1), zero_mul]
      · by_cases h2 : weightOf ω x.2 < weightOf ω β
        · rw [hg.2.2 x.2 h2.le (fun h => by rw [h] at h2; exact lt_irrefl _ h2), mul_zero]
        · have hx1_w : weightOf ω x.1 ≤ weightOf ω α := by omega
          by_cases hx1_eq : x.1 = α
          · have hx2_eq : x.2 = β := by
              have := hsum; rw [hx1_eq] at this; exact add_left_cancel this
            exact absurd (Prod.ext hx1_eq hx2_eq) hne
          · rw [hf.2.2 x.1 hx1_w hx1_eq, zero_mul]
    · intro h
      have : (α, β) ∈ Finset.HasAntidiagonal.antidiagonal (α + β) := by
        simp [Finset.HasAntidiagonal.mem_antidiagonal]
      exact absurd this h
  · intro γ hle hne
    rw [MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = γ := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have hw : weightOf ω x.1 + weightOf ω x.2 ≤ weightOf ω α + weightOf ω β := by
      rw [← weightOf_add, ← weightOf_add, hsum]; exact hle
    by_cases h1 : weightOf ω x.1 < weightOf ω α
    · rw [hf.2.2 x.1 h1.le (fun h => by rw [h] at h1; exact lt_irrefl _ h1), zero_mul]
    · by_cases h2 : weightOf ω x.2 < weightOf ω β
      · rw [hg.2.2 x.2 h2.le (fun h => by rw [h] at h2; exact lt_irrefl _ h2), mul_zero]
      · have hx1_eq : weightOf ω x.1 = weightOf ω α := by omega
        have hx2_eq : weightOf ω x.2 = weightOf ω β := by omega
        by_cases ha : x.1 = α
        · by_cases hb : x.2 = β
          · exfalso; apply hne; rw [← hsum, ha, hb]
          · rw [hg.2.2 x.2 hx2_eq.le hb, mul_zero]
        · rw [hf.2.2 x.1 hx1_eq.le ha, zero_mul]

theorem IsLowestTerm.pow {Φ R : Type*} [CommRing R] [IsDomain R] {ω : Φ → ℕ}
    {f : MvPowerSeries Φ R} {α : Φ →₀ ℕ} {c : R}
    (hf : IsLowestTerm ω f α c) (m : ℕ) :
    IsLowestTerm ω (f ^ m) (m • α) (c ^ m) := by
  induction m with
  | zero => simpa using IsLowestTerm.one (Φ := Φ) (R := R) ω
  | succ m ih =>
    rw [pow_succ, pow_succ, succ_nsmul]
    exact ih.mul hf

theorem IsLowestTerm.prod {Φ R ι : Type*} [CommRing R] [IsDomain R] {ω : Φ → ℕ}
    (s : Finset ι) {f : ι → MvPowerSeries Φ R} {α : ι → Φ →₀ ℕ} {c : ι → R}
    (hf : ∀ x ∈ s, IsLowestTerm ω (f x) (α x) (c x)) :
    IsLowestTerm ω (∏ x ∈ s, f x) (∑ x ∈ s, α x) (∏ x ∈ s, c x) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsLowestTerm.one (Φ := Φ) (R := R) ω
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, Finset.prod_insert hat]
    exact (hf a (Finset.mem_insert_self a t)).mul
      (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))

/-- **Unique leading Frobenius monomial from `IsFrobPacking` (§7):**
For an active place `σ` (`y σ ≠ 0`) with `t = pr (i σ) σ`, weighted order
`ω τ = if y τ ≠ 0 then 1 else p ^ I` (`I ≥ i σ`), and `pderiv t ψ̄` supported exactly on
`{single τ (p^e) | Odd e ∧ pr e τ = t}` with injective `pr e`, `single σ (p ^ i σ)` is the unique
lowest-weight monomial of `pderiv t ψ̄`. -/
theorem isLowestTerm_pderiv_of_packing {Φ R : Type*} [Fintype Φ] [CommRing R]
    {p : ℕ} (hp : 1 < p) {pr : ℕ → Φ → Φ} (hpr_inj : ∀ e, Function.Injective (pr e))
    {n i y : Φ → ℕ} (hpack : IsFrobPacking p pr n i y)
    {I : ℕ} (hI : ∀ σ, y σ ≠ 0 → i σ ≤ I)
    {ψbar : MvPowerSeries Φ R}
    (hsupp : ∀ t d, coeff d (MvPowerSeries.pderiv t ψbar) ≠ 0 ↔
      ∃ e τ, Odd e ∧ pr e τ = t ∧ d = Finsupp.single τ (p ^ e))
    {σ : Φ} (hyσ : y σ ≠ 0) :
    ∃ c : R, IsLowestTerm (fun τ => if y τ ≠ 0 then 1 else p ^ I)
      (MvPowerSeries.pderiv (pr (i σ) σ) ψbar)
      (Finsupp.single σ (p ^ i σ)) c := by
  let ω : Φ → ℕ := fun τ => if y τ ≠ 0 then 1 else p ^ I
  let t := pr (i σ) σ
  let c := coeff (Finsupp.single σ (p ^ i σ)) (MvPowerSeries.pderiv t ψbar)
  have hc_ne : c ≠ 0 :=
    (hsupp t (Finsupp.single σ (p ^ i σ))).mpr ⟨i σ, σ, hpack.1 σ hyσ, rfl, rfl⟩
  refine ⟨c, rfl, hc_ne, fun γ hle hne => ?_⟩
  by_contra hnz
  obtain ⟨e, τ, hodd, hpr_eq, rfl⟩ := (hsupp t γ).mp hnz
  have hw_α : weightOf ω (Finsupp.single σ (p ^ i σ)) = p ^ i σ := by
    rw [weightOf_single]; simp [ω, hyσ]
  have hw_γ : weightOf ω (Finsupp.single τ (p ^ e)) = ω τ * p ^ e := weightOf_single _ _ _
  rw [hw_α, hw_γ] at hle
  by_cases hyτ : y τ ≠ 0
  · have hωτ : ω τ = 1 := by simp [ω, hyτ]
    rw [hωτ, one_mul] at hle
    have he_le : e ≤ i σ := (Nat.pow_le_pow_iff_right hp).mp hle
    rcases lt_or_eq_of_le he_le with hlt | heq
    · exact hpack.2.1 σ τ e hlt hyσ hyτ hodd hpr_eq
    · rw [heq] at hpr_eq hne
      have hτσ : τ = σ := hpr_inj (i σ) hpr_eq
      subst hτσ
      exact hne rfl
  · have hωτ : ω τ = p ^ I := by simp [ω, hyτ]
    rw [hωτ] at hle
    have hgt : p ^ i σ < p ^ I * p ^ e := by
      have h1 : p ^ i σ ≤ p ^ I := Nat.pow_le_pow_right hp.le (hI σ hyσ)
      have h2 : 1 < p ^ e := one_lt_pow₀ hp (by rcases hodd with ⟨k, rfl⟩; omega)
      calc p ^ i σ ≤ p ^ I := h1
        _ = p ^ I * 1 := (mul_one _).symm
        _ < p ^ I * p ^ e := Nat.mul_lt_mul_of_pos_left h2 (pow_pos (by omega) I)
    omega

/-- **Unit coefficient of `Q_τ` from `IsFrobPacking` (§7):**
For `α = ∑_{σ : y σ ≠ 0} single σ (p ^ i σ * y σ)` and `τ = ∑_{σ : y σ ≠ 0} single (pr (i σ) σ) (y σ)`,
the coefficient `coeff α Q` is a `p`-adic unit: `v(coeff α Q) = 0`. -/
theorem val_coeff_Q_eq_zero_of_packing {K Φ R : Type*} [Fintype Φ] [Field K]
    [CommRing R] [IsDomain R]
    (v : AddValuation K (WithTop ℚ)) (red : valRing v →+* R)
    (hunit_iff : ∀ x : valRing v, red x ≠ 0 → v x.1 = 0)
    {p : ℕ} (hp : 1 < p) {pr : ℕ → Φ → Φ} (hpr_inj : ∀ e, Function.Injective (pr e))
    {n i y : Φ → ℕ} (hpack : IsFrobPacking p pr n i y)
    {Ψ Q : MvPowerSeries Φ K} (hΨ : IsIntegralMV v Ψ) (hQ : IsIntegralMV v Q)
    (hsupp : ∀ t d, coeff d (MvPowerSeries.pderiv t (MvPowerSeries.map red (liftToValRing v Ψ hΨ))) ≠ 0 ↔
      ∃ e τ, Odd e ∧ pr e τ = t ∧ d = Finsupp.single τ (p ^ e))
    (τ : Φ →₀ ℕ)
    (hτ : τ = ∑ σ : Φ, Finsupp.single (pr (i σ) σ) (y σ))
    (hredQ : MvPowerSeries.map red (liftToValRing v Q hQ) =
      ∏ t ∈ τ.support, (MvPowerSeries.pderiv t (MvPowerSeries.map red (liftToValRing v Ψ hΨ))) ^ (τ t)) :
    v (coeff (∑ σ : Φ, Finsupp.single σ (p ^ i σ * y σ)) Q) = 0 := by
  let I := Finset.univ.sup i
  let ω : Φ → ℕ := fun σ => if y σ ≠ 0 then 1 else p ^ I
  have hI : ∀ σ, y σ ≠ 0 → i σ ≤ I := fun σ _ => Finset.le_sup (Finset.mem_univ σ)
  let ψbar := MvPowerSeries.map red (liftToValRing v Ψ hΨ)
  have hlt_factor : ∀ t ∈ τ.support,
      ∃ σ : Φ, y σ ≠ 0 ∧ pr (i σ) σ = t ∧
        (∃ c : R, IsLowestTerm ω (MvPowerSeries.pderiv t ψbar) (Finsupp.single σ (p ^ i σ)) c) := by
    intro t ht
    have hτt_ne : τ t ≠ 0 := Finsupp.mem_support_iff.mp ht
    rw [hτ, Finsupp.finsetSum_apply] at hτt_ne
    obtain ⟨σ, _, hσ_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτt_ne
    by_cases hpr_eq : pr (i σ) σ = t
    · have hyσ : y σ ≠ 0 := by simpa [hpr_eq] using hσ_ne
      obtain ⟨c, hc⟩ := isLowestTerm_pderiv_of_packing hp hpr_inj hpack hI hsupp hyσ
      rw [hpr_eq] at hc
      exact ⟨σ, hyσ, hpr_eq, c, hc⟩
    · simp [Finsupp.single_eq_of_ne (Ne.symm hpr_eq)] at hσ_ne
  -- Show uniqueness of active σ mapping to each t ∈ τ.support (by injectivity/collision freedom)
  have hσ_uniq : ∀ {σ₁ σ₂ : Φ}, y σ₁ ≠ 0 → y σ₂ ≠ 0 → pr (i σ₁) σ₁ = pr (i σ₂) σ₂ → σ₁ = σ₂ := by
    intro σ₁ σ₂ hy₁ hy₂ hpr
    rcases lt_trichotomy (i σ₁) (i σ₂) with hlt | heq | hgt
    · exact absurd hpr (hpack.2.1 σ₂ σ₁ (i σ₁) hlt hy₂ hy₁ (hpack.1 σ₁ hy₁))
    · rw [heq] at hpr; exact hpr_inj (i σ₂) hpr
    · exact absurd hpr.symm (hpack.2.1 σ₁ σ₂ (i σ₂) hgt hy₁ hy₂ (hpack.1 σ₂ hy₂))
  let S_act := Finset.univ.filter fun σ : Φ => y σ ≠ 0
  have hprod_eq : ∏ t ∈ τ.support, (MvPowerSeries.pderiv t ψbar) ^ (τ t) =
      ∏ σ ∈ S_act, (MvPowerSeries.pderiv (pr (i σ) σ) ψbar) ^ (y σ) := by
    refine Finset.prod_bij (fun t ht => (hlt_factor t ht).choose) ?_ ?_ ?_ ?_
    · intro t ht
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlt_factor t ht).choose_spec.1⟩
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 := (hlt_factor t₁ ht₁).choose_spec.2.1
      have h2 := (hlt_factor t₂ ht₂).choose_spec.2.1
      rw [← h1, heq, h2]
    · intro σ hσ
      have hyσ : y σ ≠ 0 := (Finset.mem_filter.mp hσ).2
      have ht_mem : pr (i σ) σ ∈ τ.support := by
        rw [Finsupp.mem_support_iff, hτ, Finsupp.finsetSum_apply]
        have hpos : 0 < ∑ s : Φ, Finsupp.single (pr (i s) s) (y s) (pr (i σ) σ) :=
          lt_of_lt_of_le (by rw [Finsupp.single_eq_same]; exact Nat.pos_of_ne_zero hyσ)
            (Finset.single_le_sum (f := fun s : Φ => Finsupp.single (pr (i s) s) (y s) (pr (i σ) σ))
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ))
        exact hpos.ne'
      refine ⟨pr (i σ) σ, ht_mem, ?_⟩
      have hsp := (hlt_factor (pr (i σ) σ) ht_mem).choose_spec
      exact hσ_uniq hsp.1 hyσ hsp.2.1
    · intro t ht
      set σ := (hlt_factor t ht).choose
      have hsp := (hlt_factor t ht).choose_spec
      have hτt : τ t = y σ := by
        rw [hτ, Finsupp.finsetSum_apply, Finset.sum_eq_single σ]
        · rw [hsp.2.1, Finsupp.single_eq_same]
        · intro s _ hs
          by_cases hpr_s : pr (i s) s = t
          · by_cases hys : y s = 0
            · simp [hpr_s, hys]
            · exact absurd (hσ_uniq hys hsp.1 (hpr_s.trans hsp.2.1.symm)) hs
          · exact Finsupp.single_eq_of_ne (Ne.symm hpr_s)
        · intro h; exact absurd (Finset.mem_univ σ) h
      rw [hsp.2.1, hτt]
  choose σ_lt hσ_lt using fun (σ : Φ) (hσ : y σ ≠ 0) =>
    isLowestTerm_pderiv_of_packing hp hpr_inj hpack hI hsupp hσ
  have hlt_prod : ∃ c : R, IsLowestTerm ω
      (∏ σ ∈ S_act, (MvPowerSeries.pderiv (pr (i σ) σ) ψbar) ^ (y σ))
      (∑ σ ∈ S_act, y σ • Finsupp.single σ (p ^ i σ)) c := by
    refine ⟨∏ σ ∈ S_act, (if h : y σ ≠ 0 then σ_lt σ h else 1) ^ (y σ), ?_⟩
    refine IsLowestTerm.prod S_act fun σ hσ => ?_
    have hyσ : y σ ≠ 0 := (Finset.mem_filter.mp hσ).2
    rw [dite_eq_left hyσ]
    exact (hσ_lt σ hyσ).pow (y σ)
  have hα_eq : ∑ σ ∈ S_act, y σ • Finsupp.single σ (p ^ i σ) =
      ∑ σ : Φ, Finsupp.single σ (p ^ i σ * y σ) := by
    trans ∑ σ : Φ, Finsupp.single σ (p ^ i σ * y σ)
    · rw [← Finset.sum_subset (Finset.subset_univ S_act)]
      · refine Finset.sum_congr rfl fun σ _ => ?_
        ext τ; simp [Finsupp.single_apply, mul_comm]
      · intro σ _ hnot
        have hy0 : y σ = 0 := by simpa [S_act] using hnot
        simp [hy0]
    · rfl
  obtain ⟨c, hc⟩ := hlt_prod
  let α := ∑ σ : Φ, Finsupp.single σ (p ^ i σ * y σ)
  let xα : valRing v := ⟨coeff α Q, by change (0 : WithTop ℚ) ≤ v _; exact hQ α⟩
  have hred_ne : red xα ≠ 0 := by
    have hcoeff_eq : coeff α (MvPowerSeries.map red (liftToValRing v Q hQ)) = c := by
      rw [hredQ, hprod_eq]
      change coeff (∑ σ : Φ, Finsupp.single σ (p ^ i σ * y σ)) _ = c
      rw [← hα_eq, hc.1]
    rw [coeff_map] at hcoeff_eq
    change red xα = c at hcoeff_eq
    rw [hcoeff_eq]
    exact hc.2.1
  exact hunit_iff xα hred_ne

/-! ### 4. Exact Multidimensional Coefficient Splitting (§§8–9) -/

/-- **Exact coefficient splitting for `F` (§8):**
Given `iterDeriv τ F = κ ^ |τ| • (F * Q)` with `v(coeff α Q) = 0` and `v(κ) = -1 + 1/(p-1)`,
there exist `β, γ : Φ →₀ ℕ` with `β + γ = α` such that
`v(coeff γ F⁻¹) + v(coeff (β + τ) F) ≤ -(1 - 1/(p-1)) * |τ| - v_p(τ!)`. -/
theorem exists_coeff_split_F {K Φ : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0)
    {κ : K} (hκ_ne : κ ≠ 0) (hκ : v κ = ((-1 + 1 / ((p : ℚ) - 1) : ℚ) : WithTop ℚ))
    {F Q : MvPowerSeries Φ K} {α τ : Φ →₀ ℕ}
    (hF_inv : F⁻¹ * F = 1)
    (hQ_eq : iterDeriv τ F = κ ^ τ.degree • (F * Q))
    (hQ_unit : v (coeff α Q) = 0) :
    ∃ β γ : Φ →₀ ℕ, β + γ = α ∧
      v (coeff γ F⁻¹) + v (coeff (β + τ) F) ≤
        ((-(1 - 1 / ((p : ℚ) - 1)) * (τ.degree : ℚ) -
          (∑ t ∈ τ.support, (padicValNat p (τ t).factorial : ℚ)) : ℚ) : WithTop ℚ) := by
  have hQ_mul : Q = (κ ^ τ.degree)⁻¹ • (F⁻¹ * iterDeriv τ F) := by
    rw [hQ_eq, mul_smul_comm, ← mul_assoc, hF_inv, one_mul,
        smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hκ_ne), one_smul]
  have hcoeff_eq : coeff α (F⁻¹ * iterDeriv τ F) = κ ^ τ.degree * coeff α Q := by
    have := congrArg (coeff α) hQ_mul
    rw [coeff_smul] at this
    rw [this, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hκ_ne), one_mul]
  have hκr_v : v (κ ^ τ.degree) =
      ((-(1 - 1 / ((p : ℚ) - 1)) * (τ.degree : ℚ) : ℚ) : WithTop ℚ) := by
    have hpow : ∀ m : ℕ, v (κ ^ m) = (((m : ℚ) * (-1 + 1 / ((p : ℚ) - 1)) : ℚ) : WithTop ℚ) := fun m => by
      induction m with
      | zero => simp [v.map_one]
      | succ m ih => rw [pow_succ, v.map_mul, ih, hκ, ← WithTop.coe_add]; congr 1; push_cast; ring
    rw [hpow τ.degree]; congr 1; ring
  have hLHS_v : v (coeff α (F⁻¹ * iterDeriv τ F)) =
      ((-(1 - 1 / ((p : ℚ) - 1)) * (τ.degree : ℚ) : ℚ) : WithTop ℚ) := by
    rw [hcoeff_eq, v.map_mul, hκr_v, hQ_unit, add_zero]
  rw [MvPowerSeries.coeff_mul] at hLHS_v
  have hex_pair : ∃ x ∈ Finset.HasAntidiagonal.antidiagonal α,
      v (coeff x.1 F⁻¹ * coeff x.2 (iterDeriv τ F)) ≤
        ((-(1 - 1 / ((p : ℚ) - 1)) * (τ.degree : ℚ) : ℚ) : WithTop ℚ) := by
    by_contra h
    push Not at h
    have hne : (Finset.HasAntidiagonal.antidiagonal α).Nonempty :=
      ⟨(0, α), Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add α)⟩
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.HasAntidiagonal.antidiagonal α)
      (fun x => v (coeff x.1 F⁻¹ * coeff x.2 (iterDeriv τ F))) hne
    have hge := val_sum_ge_of_forall_ge v _ _ _ hmin
    have hlt := h m hm
    rw [hLHS_v] at hge
    exact not_lt_of_ge hge hlt
  obtain ⟨⟨γ, β⟩, hmem, hval_pair⟩ := hex_pair
  have hsum : β + γ = α := by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    dsimp only at this
    rwa [add_comm] at this
  refine ⟨β, γ, hsum, ?_⟩
  rw [v.map_mul, coeff_iterDeriv, v.map_mul] at hval_pair
  dsimp only at hval_pair
  -- Lower bound v(∏_{t ∈ τ.support} (β t + τ t)! / (β t)!) ≥ ∑_{t ∈ τ.support} v_p((τ t)!)
  have hfac_ge : ((∑ t ∈ τ.support, (padicValNat p (τ t).factorial : ℚ) : ℚ) : WithTop ℚ) ≤
      v (∏ t ∈ τ.support, ((β t + τ t).factorial / (β t).factorial : K)) := by
    have hprod_v : ∀ s : Finset Φ,
        v (∏ t ∈ s, ((β t + τ t).factorial / (β t).factorial : K)) =
        ∑ t ∈ s, v ((β t + τ t).factorial / (β t).factorial : K) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [v.map_one]
      | @insert a s ha ih => rw [Finset.prod_insert ha, v.map_mul, ih, Finset.sum_insert ha]
    rw [hprod_v, WithTop.coe_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have hch_eq : ((β t + τ t).factorial / (β t).factorial : K) =
        ((τ t).factorial : K) * (((β t + τ t).choose (τ t) : ℕ) : K) := by
      have hnat : (β t + τ t).choose (τ t) * ((τ t).factorial * (β t).factorial) =
          (β t + τ t).factorial := by
        have := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (τ t) (β t))
        rw [Nat.add_sub_cancel] at this
        rwa [← mul_assoc]
      have hfb_ne : ((β t).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (β t)
      rw [div_eq_iff hfb_ne]
      have hcast : (((β t + τ t).choose (τ t) : ℕ) : K) *
          (((τ t).factorial : K) * ((β t).factorial : K)) = ((β t + τ t).factorial : K) := by
        exact_mod_cast hnat
      rw [← hcast]; ring
    rw [hch_eq, v.map_mul, val_natCast_eq_padicValNat v hvp hvq (Nat.factorial_ne_zero (τ t))]
    exact le_add_of_nonneg_right (val_natCast_nonneg v ((β t + τ t).choose (τ t)))
  set S_fac := ∑ t ∈ τ.support, (padicValNat p (τ t).factorial : ℚ)
  set B_val : ℚ := -(1 - 1 / ((p : ℚ) - 1)) * (τ.degree : ℚ)
  change v (coeff γ F⁻¹) + (v (∏ t ∈ τ.support, ((β t + τ t).factorial / (β t).factorial : K)) +
    v (coeff (β + τ) F)) ≤ (B_val : WithTop ℚ) at hval_pair
  cases hv1 : v (coeff γ F⁻¹) with
  | top =>
    rw [hv1, WithTop.top_add] at hval_pair
    exact absurd (top_le_iff.mp hval_pair) WithTop.coe_ne_top
  | coe a1 =>
    cases hv2 : v (coeff (β + τ) F) with
    | top =>
      rw [hv1, hv2, WithTop.add_top, WithTop.add_top] at hval_pair
      exact absurd (top_le_iff.mp hval_pair) WithTop.coe_ne_top
    | coe a2 =>
      rw [hv1, hv2] at hval_pair
      have hsum_le : ((a1 + a2 + S_fac : ℚ) : WithTop ℚ) ≤ (B_val : WithTop ℚ) := by
        calc ((a1 + a2 + S_fac : ℚ) : WithTop ℚ)
            = (a1 : WithTop ℚ) + ((S_fac : ℚ) : WithTop ℚ) + (a2 : WithTop ℚ) := by
              rw [WithTop.coe_add, WithTop.coe_add]; abel
          _ = (a1 : WithTop ℚ) + (((S_fac : ℚ) : WithTop ℚ) + (a2 : WithTop ℚ)) := add_assoc _ _ _
          _ ≤ (a1 : WithTop ℚ) +
              (v (∏ t ∈ τ.support, ((β t + τ t).factorial / (β t).factorial : K)) + (a2 : WithTop ℚ)) := by
              gcongr
          _ ≤ (B_val : WithTop ℚ) := hval_pair
      have hQ := WithTop.coe_le_coe.mp hsum_le
      rw [← WithTop.coe_add]
      exact WithTop.coe_le_coe.mpr (by linarith)

/-- **Unscaled coefficient splitting (§9):**
For `F = Θ.rescale (fun _ => ϖ)` with `v(ϖ) = ρ_p` and `b = α + τ = γ + (β + τ)`:
`v(coeff γ Θ⁻¹) + v(coeff (β + τ) Θ) ≤ -(1 - 1/(p-1)) * |τ| - ρ_p * |b| - v_p(τ!)`. -/
theorem exists_coeff_split_unscaled {K Φ : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0)
    {κ ϖ : K} {ρ_p : ℚ} (hκ_ne : κ ≠ 0)
    (hκ : v κ = ((-1 + 1 / ((p : ℚ) - 1) : ℚ) : WithTop ℚ))
    (hϖ : v ϖ = (ρ_p : WithTop ℚ))
    {Θ Q : MvPowerSeries Φ K} {α τ : Φ →₀ ℕ}
    (hΘ_inv : Θ⁻¹ * Θ = 1)
    (hQ_eq : iterDeriv τ (MvPowerSeries.rescale (fun _ => ϖ) Θ) =
      κ ^ τ.degree • (MvPowerSeries.rescale (fun _ => ϖ) Θ * Q))
    (hQ_unit : v (coeff α Q) = 0) :
    ∃ β γ : Φ →₀ ℕ, β + γ = α ∧
      v (coeff γ Θ⁻¹) + v (coeff (β + τ) Θ) ≤
        ((-(1 - 1 / ((p : ℚ) - 1)) * (τ.degree : ℚ) -
          ρ_p * ((α + τ).degree : ℚ) -
          (∑ t ∈ τ.support, (padicValNat p (τ t).factorial : ℚ)) : ℚ) : WithTop ℚ) := by
  let F := MvPowerSeries.rescale (fun _ => ϖ) Θ
  have hmul_F : F * MvPowerSeries.rescale (fun _ => ϖ) Θ⁻¹ = 1 := by
    rw [← map_mul, mul_comm Θ Θ⁻¹, hΘ_inv, map_one]
  have hF_inv_eq : F⁻¹ = MvPowerSeries.rescale (fun _ => ϖ) Θ⁻¹ :=
    mv_inv_eq_of_mul_eq_one hmul_F
  have hF_inv : F⁻¹ * F = 1 := by
    rw [hF_inv_eq, mul_comm, hmul_F]
  obtain ⟨β, γ, hsum, hval⟩ := exists_coeff_split_F v hvp hvq hκ_ne hκ hF_inv hQ_eq hQ_unit
  refine ⟨β, γ, hsum, ?_⟩
  have hpow_v : ∀ m : ℕ, v (ϖ ^ m) = (((m : ℚ) * ρ_p : ℚ) : WithTop ℚ) := fun m => by
    induction m with
    | zero => simp [v.map_one]
    | succ m ih => rw [pow_succ, v.map_mul, ih, hϖ, ← WithTop.coe_add]; congr 1; push_cast; ring
  have hres_coeff : ∀ (G : MvPowerSeries Φ K) (d : Φ →₀ ℕ),
      coeff d (MvPowerSeries.rescale (fun _ => ϖ) G) = ϖ ^ d.degree * coeff d G := fun G d => by
    rw [MvPowerSeries.coeff_rescale]
    have hprod : (d.prod fun _ k => ϖ ^ k) = ϖ ^ d.degree := by
      rw [Finsupp.prod, Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    rw [hprod]
  rw [hF_inv_eq, hres_coeff Θ⁻¹ γ, hres_coeff Θ (β + τ), v.map_mul, v.map_mul,
      hpow_v γ.degree, hpow_v (β + τ).degree] at hval
  have hdeg_eq : γ.degree + (β + τ).degree = (α + τ).degree := by
    rw [← map_add, show γ + (β + τ) = α + τ by rw [← add_assoc, add_comm γ β, hsum]]
  cases hv1 : v (coeff γ Θ⁻¹) with
  | top =>
    rw [hv1, WithTop.add_top, WithTop.top_add] at hval
    exact absurd (top_le_iff.mp hval) WithTop.coe_ne_top
  | coe a1 =>
    cases hv2 : v (coeff (β + τ) Θ) with
    | top =>
      rw [hv1, hv2, WithTop.add_top, WithTop.add_top] at hval
      exact absurd (top_le_iff.mp hval) WithTop.coe_ne_top
    | coe a2 =>
      rw [hv1, hv2, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add] at hval
      have hvalQ := WithTop.coe_le_coe.mp hval
      rw [← WithTop.coe_add]
      have hdegQ : (γ.degree : ℚ) + ((β + τ).degree : ℚ) = ((α + τ).degree : ℚ) := by
        exact_mod_cast hdeg_eq
      have hdegM : (γ.degree : ℚ) * ρ_p + ((β + τ).degree : ℚ) * ρ_p =
          ρ_p * ((α + τ).degree : ℚ) := by rw [← hdegQ]; ring
      exact WithTop.coe_le_coe.mpr (by linarith)

end GreenV11.B5.DiffOp
