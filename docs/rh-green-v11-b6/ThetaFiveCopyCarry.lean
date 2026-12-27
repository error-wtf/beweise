import Mathlib

/-!
# ThetaFiveCopyCarry — Revision 11 (B6): Four-Square Inversion, Carry Convolution & Suite Operator Bridge

Formalizes Parts III–IV (§§11–14) of **Revision 11 — B6** AND the exact operator bridge connecting
the original `Riemann-Zeta-Zero-Finding-Suite` (`2ec72af`, `prime_shift_kernel.py` and
`sieve_from_zeros_psi_rigorous.py`) to the current arithmetic Frobenius-transition framework:

1. **Four squares in `ℤ_[p]` summing to `-2` (§12):**
   - `exists_four_squares_eq_neg_two_padicInt`: for every prime `p` (including `p = 2`),
     `∃ a : Fin 4 → ℤ_[p], ∑ j : Fin 4, (a j)^2 = -2` (Lagrange's four-squares theorem +
     compactness of `Fin 4 → ℤ_[p]`).
2. **Five-copy CM-logarithm inversion identity (§§11, 13):**
   - `inv_integral_of_const_eq_one_mv`: if `E` is integral (`0 ≤ v(coeff d E)`) with
     `constantCoeff E = 1`, then `E⁻¹` is integral.
   - `five_copy_theta_inversion`: given `θ = exp(-L)`, `E_j = exp(a_j^2 • L) * θ_j`, and
     `∑ j : Fin 4, a_j^2 = -2`, yields `θ⁻¹ = (∏ j, E_j)⁻¹ * (θ * ∏ j, θ_j)`.
   - `five_copy_theta_product_inversion`: multidimensional product analogue for finite products
     `Θ = ∏ i, (θ_i)^(c i)`.
3. **Exact multiplicative carry convolution (§14, matching `PartialDerivComm.lean:78-79` & `DepthBounds.lean:26`):**
   - `HasLargeSplit`, `IsCarriedBy`, `.mono`, `.mul`, `.integral_mul`, `.prod_fin`.
   - `five_copy_isCarriedBy`: from `IsCarriedBy N 1 θ`, `IsCarriedBy N 1 θ_j`, and integral unit
     `E_j⁻¹`, concludes `IsCarriedBy N 5 θ⁻¹`.
   - `one_plus_five_eq_six_and_twelve`: `1 + 5 = 6` and `6 + 6 = 12` composition matching
     `HasLargeSplit N 12 a`.
4. **Exact Prime-Shift Operator Bridge (`Riemann-Zeta-Zero-Finding-Suite` §§2–6):**
   - `shiftEnergy_eq_norm_sq`: for any linear isometry `U : E →ₗᵢ[ℂ] E` on a complex Hilbert space,
     `⟪f, 2 • f - U f - U.toContinuousLinearMap.adjoint f⟫_ℂ = (‖f - U f‖ ^ 2 : ℂ)`.
   - `transitionCount_eq_half_energy`: for finite group `G`, subset `T : Finset G`, indicator `1_T`,
     `C_T(g) = (1 / 2) * ∑ σ, (1_T(σ) - 1_T(g * σ))^2`.
   - `arithmeticEnergy_eq_primeSum` & `arithmeticEnergy_spectral_diag`: exact Parseval
     diagonalization on any finite abelian group `G` via `AddChar (Additive G) ℂ`, with
     nonnegative eigenvalues `λ_ϑ = 2 * ∑ a_i * (1 - Re ϑ(g_i))` and `λ_0 = 0`.
   - `sieve_integral_eq_R_dQ`: exact integration identity
     `∫ t in (1 : ℝ)..x, (∑ n ∈ Icc 1 ⌊t⌋₊, c n) / t^2 = ∑ n ∈ Icc 1 ⌊x⌋₊, c n * (1 / n - 1 / x)`
     connecting `ψ_{d,Q}` directly to `R_{d,Q}(x)`.

*Scope note:* Does NOT prove `CMLattice.exists_log_theta` in `𝒪[[φ]]`, does NOT identify arbitrary
integral power series with `AuxPair.IsTestForm`, and does NOT prove `Data.depth_indicator_jet` or
standalone `RiemannHypothesis`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Classical ComplexInnerProductSpace
open Finset MvPowerSeries

namespace GreenV11.B6.Carry

/-! ### 1. Four Squares in `ℤ_[p]` Summing to `-2` (§12) -/

/-- **Exact `p`-adic four-squares theorem (§12):** for every prime `p`, there exist
`a₀, a₁, a₂, a₃ ∈ ℤ_[p]` with `a₀² + a₁² + a₂² + a₃² = -2`. -/
theorem exists_four_squares_eq_neg_two_padicInt (p : ℕ) [Fact p.Prime] :
    ∃ a : Fin 4 → ℤ_[p], ∑ j : Fin 4, (a j) ^ 2 = -2 := by
  have hp : p.Prime := Fact.out
  -- For each r, pick N_r = 2 * p^r - 2 ≡ -2 (mod p^r) and decompose N_r into 4 nat squares.
  have happrox : ∀ r : ℕ, ∃ b : Fin 4 → ℤ_[p],
      ‖(∑ j : Fin 4, (b j) ^ 2) + 2‖ ≤ (p : ℝ) ^ (-(r : ℤ)) := by
    intro r
    have hpr_ge1 : 1 ≤ p ^ r := Nat.one_le_pow r p hp.pos
    let N : ℕ := 2 * p ^ r - 2
    have hN_cast : (N : ℤ_[p]) + 2 = 2 * (p : ℤ_[p]) ^ r := by
      have hnat : N + 2 = 2 * p ^ r := by omega
      exact_mod_cast hnat
    obtain ⟨x0, x1, x2, x3, hsq⟩ := Nat.sum_four_squares N
    let b : Fin 4 → ℤ_[p] := ![x0, x1, x2, x3]
    refine ⟨b, ?_⟩
    have hsum : ∑ j : Fin 4, (b j) ^ 2 = (N : ℤ_[p]) := by
      rw [Fin.sum_univ_four]
      have hnat : x0 ^ 2 + x1 ^ 2 + x2 ^ 2 + x3 ^ 2 = N := by
        simpa [sq] using hsq
      change ((x0 : ℤ_[p]) ^ 2 + (x1 : ℤ_[p]) ^ 2 + (x2 : ℤ_[p]) ^ 2 + (x3 : ℤ_[p]) ^ 2) = (N : ℤ_[p])
      exact_mod_cast hnat
    rw [hsum, hN_cast, norm_mul, norm_pow]
    have hp_norm : ‖(p : ℤ_[p])‖ = (p : ℝ)⁻¹ := by
      change ‖((p : ℚ_[p]))‖ = (p : ℝ)⁻¹
      exact Padic.norm_p
    have h2_le : ‖(2 : ℤ_[p])‖ ≤ 1 := PadicInt.norm_le_one 2
    rw [hp_norm, inv_pow, ← zpow_natCast, ← zpow_neg]
    calc ‖(2 : ℤ_[p])‖ * (p : ℝ) ^ (-(r : ℤ))
        ≤ 1 * (p : ℝ) ^ (-(r : ℤ)) := mul_le_mul_of_nonneg_right h2_le (by positivity)
      _ = (p : ℝ) ^ (-(r : ℤ)) := one_mul _
  choose b hb using happrox
  have hcomp : IsCompact (Set.univ : Set (Fin 4 → ℤ_[p])) := isCompact_univ
  obtain ⟨a, _, φ, hφ_mono, hφ_tend⟩ := hcomp.tendsto_subseq (x := b) (fun _ => Set.mem_univ _)
  refine ⟨a, ?_⟩
  have hcont : Continuous (fun x : Fin 4 → ℤ_[p] => ‖(∑ j : Fin 4, (x j) ^ 2) + 2‖) := by
    fun_prop
  have htend_norm : Filter.Tendsto (fun n => ‖(∑ j : Fin 4, (b (φ n) j) ^ 2) + 2‖)
      Filter.atTop (nhds ‖(∑ j : Fin 4, (a j) ^ 2) + 2‖) :=
    (hcont.tendsto a).comp hφ_tend
  have htend_zero : Filter.Tendsto (fun n : ℕ => (p : ℝ) ^ (-(φ n : ℤ)))
      Filter.atTop (nhds (0 : ℝ)) := by
    have hbase : Filter.Tendsto (fun r : ℕ => ((p : ℝ)⁻¹) ^ r) Filter.atTop (nhds (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt : (1 : ℝ) < p))
    have hcomp_t := hbase.comp hφ_mono.tendsto_atTop
    convert hcomp_t using 1
    ext n; simp [Function.comp, zpow_neg, zpow_natCast, inv_pow]
  have hle0 : ‖(∑ j : Fin 4, (a j) ^ 2) + 2‖ ≤ 0 :=
    le_of_tendsto_of_tendsto htend_norm htend_zero (Filter.Eventually.of_forall fun n => hb (φ n))
  have heq0 : (∑ j : Fin 4, (a j) ^ 2) + 2 = 0 :=
    norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  linear_combination heq0

/-! ### 2. Five-Copy CM-Logarithm Inversion Identity (§§11, 13) -/

/-- Local inverse helper for multivariate power series over a field. -/
theorem mv_inv_eq_of_mul_eq_one {K Φ : Type*} [Field K] {f g : MvPowerSeries Φ K}
    (h : f * g = 1) : f⁻¹ = g := by
  have h0 : constantCoeff f * constantCoeff g = 1 := by
    simpa [map_mul, map_one] using congrArg (constantCoeff (σ := Φ) (R := K)) h
  have hf0 : constantCoeff f ≠ 0 := left_ne_zero_of_mul_eq_one h0
  calc f⁻¹ = f⁻¹ * (f * g) := by rw [h, mul_one]
    _ = (f⁻¹ * f) * g := by rw [mul_assoc]
    _ = g := by rw [MvPowerSeries.inv_mul_cancel _ hf0, one_mul]

/-- Valuation subring `O = {x ∈ K | 0 ≤ v(x)}`. -/
def valSubring {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ)) : Subring K where
  carrier := {x : K | (0 : WithTop ℚ) ≤ v x}
  mul_mem' ha hb := by change 0 ≤ v (_ * _); rw [v.map_mul]; exact add_nonneg ha hb
  one_mem' := by change 0 ≤ v 1; rw [v.map_one]
  add_mem' ha hb := by change 0 ≤ v (_ + _); exact le_trans (le_min ha hb) (v.map_add_le_max' _ _)
  zero_mem' := by change 0 ≤ v 0; rw [v.map_zero]; exact le_top
  neg_mem' ha := by change 0 ≤ v (-_); rw [v.map_neg]; exact ha

/-- Integrality of a multivariate power series (`∀ d, 0 ≤ v (coeff d F)`). -/
def IsIntegralSeries {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (F : MvPowerSeries Φ K) : Prop :=
  ∀ d : Φ →₀ ℕ, (0 : WithTop ℚ) ≤ v (coeff d F)

/-- Integral series with `constantCoeff E = 1` have integral inverse `E⁻¹`. -/
theorem inv_integral_of_const_eq_one_mv {K Φ : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {E : MvPowerSeries Φ K} (hE : IsIntegralSeries v E) (hE0 : constantCoeff E = 1) :
    IsIntegralSeries v E⁻¹ := by
  let EO : MvPowerSeries Φ (valSubring v) :=
    fun d => ⟨coeff d E, by change (0 : WithTop ℚ) ≤ v _; exact hE d⟩
  have hEO0 : constantCoeff EO = 1 := by
    apply Subtype.ext
    change coeff 0 E = 1
    rwa [coeff_zero_eq_constantCoeff]
  obtain ⟨u, hu⟩ := (MvPowerSeries.isUnit_iff_constantCoeff).mpr (by rw [hEO0]; exact isUnit_one)
  have hmap : MvPowerSeries.map (valSubring v).subtype EO = E := by
    ext d; rw [coeff_map]; rfl
  have hmul : E * MvPowerSeries.map (valSubring v).subtype u⁻¹.1 = 1 := by
    have h1 : MvPowerSeries.map (valSubring v).subtype (EO * u⁻¹.1) = 1 := by
      rw [← hu, Units.mul_inv, map_one]
    rwa [map_mul, hmap] at h1
  have hinv := mv_inv_eq_of_mul_eq_one hmul
  intro d
  rw [hinv, coeff_map]
  change (0 : WithTop ℚ) ≤ v ((coeff d u⁻¹.1).1)
  exact (coeff d u⁻¹.1).2

/-- Integral series are closed under finite products. -/
theorem isIntegralSeries_prod {K Φ ι : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (s : Finset ι) {f : ι → MvPowerSeries Φ K} (hf : ∀ i ∈ s, IsIntegralSeries v (f i)) :
    IsIntegralSeries v (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    intro d; simp only [Finset.prod_empty, coeff_one]
    split_ifs
    · rw [v.map_one]
    · rw [v.map_zero]; exact le_top
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    intro d
    rw [MvPowerSeries.coeff_mul]
    have hsum : ∀ u : Finset ((Φ →₀ ℕ) × (Φ →₀ ℕ)),
        (∀ x ∈ u, (0 : WithTop ℚ) ≤ v (coeff x.1 (f a) * coeff x.2 (∏ i ∈ t, f i))) →
        (0 : WithTop ℚ) ≤ v (∑ x ∈ u, coeff x.1 (f a) * coeff x.2 (∏ i ∈ t, f i)) := fun u hu => by
      induction u using Finset.induction_on with
      | empty => simp [v.map_zero]
      | @insert x w hxw ihw =>
        rw [Finset.sum_insert hxw]
        exact le_trans (le_min (hu x (Finset.mem_insert_self x w))
          (ihw fun y hy => hu y (Finset.mem_insert_of_mem hy))) (v.map_add_le_max' _ _)
    refine hsum _ fun x _ => ?_
    rw [v.map_mul]
    exact add_nonneg (hf a (Finset.mem_insert_self a t) x.1)
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) x.2)

/-- **Five-copy CM-logarithm inversion identity (§13):**
Over any commutative ring `A` with an exponential map `expL : R → A`
satisfying `expL (x + y) = expL x * expL y` and `expL 0 = 1` (representing `c ↦ exp(c • L)`),
if `∑ j : Fin 4, a_j^2 = -2`, `θ = expL(-1)`, and `E j = expL(a_j^2) * θ_j` with
`E_inv * ∏ j, E j = 1`, then `θ_inv = E_inv * (θ * ∏ j, θ_j)`. -/
theorem five_copy_theta_inversion {R A : Type*} [CommRing R] [CommRing A]
    (expL : R → A) (hexp0 : expL 0 = 1) (hexp_add : ∀ x y : R, expL (x + y) = expL x * expL y)
    {a : Fin 4 → R} (ha : ∑ j : Fin 4, (a j) ^ 2 = -2)
    {θ θ_inv E_inv : A} {θ_copy E : Fin 4 → A}
    (hθ : θ = expL (-1))
    (hθ_inv : θ_inv * θ = 1)
    (hE : ∀ j : Fin 4, E j = expL ((a j) ^ 2) * θ_copy j)
    (hE_inv : E_inv * (∏ j : Fin 4, E j) = 1) :
    θ_inv = E_inv * (θ * ∏ j : Fin 4, θ_copy j) := by
  have hprod_exp : ∀ s : Finset (Fin 4),
      (∏ j ∈ s, expL ((a j) ^ 2)) = expL (∑ j ∈ s, (a j) ^ 2) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [hexp0]
    | @insert x t hxt ih =>
      rw [Finset.prod_insert hxt, Finset.sum_insert hxt, ih, hexp_add]
  have hprod_E : (∏ j : Fin 4, E j) = expL (-2) * ∏ j : Fin 4, θ_copy j := by
    simp_rw [hE]
    rw [Finset.prod_mul_distrib, hprod_exp Finset.univ, ha]
  have hcancel : expL (-1) * expL (-1) = expL (-2) := by
    rw [← hexp_add]; congr 1; ring
  have hmul_eq : (θ * ∏ j : Fin 4, θ_copy j) * θ = ∏ j : Fin 4, E j := by
    rw [hprod_E, hθ]
    calc (expL (-1) * ∏ j : Fin 4, θ_copy j) * expL (-1)
        = (expL (-1) * expL (-1)) * ∏ j : Fin 4, θ_copy j := by ring
      _ = expL (-2) * ∏ j : Fin 4, θ_copy j := by rw [hcancel]
  calc θ_inv = θ_inv * 1 := (mul_one _).symm
    _ = θ_inv * (E_inv * ∏ j : Fin 4, E j) := by rw [← hE_inv]
    _ = θ_inv * (E_inv * ((θ * ∏ j : Fin 4, θ_copy j) * θ)) := by rw [← hmul_eq]
    _ = (θ_inv * θ) * (E_inv * (θ * ∏ j : Fin 4, θ_copy j)) := by ring
    _ = E_inv * (θ * ∏ j : Fin 4, θ_copy j) := by rw [hθ_inv, one_mul]

/-- **Multidimensional theta-product version of five-copy inversion (§13):**
For `Θ = ∏ i ∈ s, θ i ^ c i`, if each factor satisfies `θ_inv i = E_inv i * (θ i * ∏ j, θ_copy i j)`,
then `∏ i ∈ s, θ_inv i ^ c i = (∏ i ∈ s, E_inv i ^ c i) * (Θ * ∏ j, ∏ i ∈ s, θ_copy i j ^ c i)`. -/
theorem five_copy_theta_product_inversion {ι A : Type*} [CommRing A] (s : Finset ι)
    (c : ι → ℕ) (θ θ_inv E_inv : ι → A) (θ_copy : ι → Fin 4 → A)
    (hinv : ∀ i ∈ s, θ_inv i = E_inv i * (θ i * ∏ j : Fin 4, θ_copy i j)) :
    ∏ i ∈ s, (θ_inv i) ^ (c i) =
      (∏ i ∈ s, (E_inv i) ^ (c i)) *
        ((∏ i ∈ s, (θ i) ^ (c i)) * ∏ j : Fin 4, ∏ i ∈ s, (θ_copy i j) ^ (c i)) := by
  have h1 : ∏ i ∈ s, (θ_inv i) ^ (c i) =
      ∏ i ∈ s, (E_inv i) ^ (c i) * ((θ i) ^ (c i) * ∏ j : Fin 4, (θ_copy i j) ^ (c i)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hinv i hi, mul_pow, mul_pow, Finset.prod_pow]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm]

/-! ### 3. Multiplicative Carry Convolution `HasLargeSplit` / `IsCarriedBy` (§14) -/

/-- Exact analogue of `HasLargeSplit` (`PartialDerivComm.lean:78-79`). -/
def HasLargeSplit {X : Type*} (N : (X →₀ ℕ) → ℝ) (k : ℕ) (D : X →₀ ℕ) (r : ℝ) : Prop :=
  ∃ α : Fin k → X →₀ ℕ, ∑ b : Fin k, α b = D ∧ r ≤ ∏ b : Fin k, N (α b)

/-- Exact analogue of `IsCarriedBy` (`DepthBounds.lean:26`) parameterized by an ultrametric norm `nrm`. -/
def IsCarriedBy {K X : Type*} [CommRing K] (nrm : K → ℝ) (N : (X →₀ ℕ) → ℝ)
    (k : ℕ) (H : MvPowerSeries X K) : Prop :=
  ∀ α : X →₀ ℕ, HasLargeSplit N k α (nrm (coeff α H))

theorem HasLargeSplit.mono {X : Type*} {N : (X →₀ ℕ) → ℝ} {k : ℕ} {D : X →₀ ℕ} {r r' : ℝ}
    (h : HasLargeSplit N k D r) (hle : r' ≤ r) : HasLargeSplit N k D r' := by
  obtain ⟨α, hsum, hprod⟩ := h
  exact ⟨α, hsum, hle.trans hprod⟩

theorem HasLargeSplit.mul {X : Type*} {N : (X →₀ ℕ) → ℝ} {k k' : ℕ} {D D' : X →₀ ℕ} {r r' : ℝ}
    (h : HasLargeSplit N k D r) (h' : HasLargeSplit N k' D' r') (hr : 0 ≤ r) (hr' : 0 ≤ r') :
    HasLargeSplit N (k + k') (D + D') (r * r') := by
  obtain ⟨α, hsum1, hprod1⟩ := h
  obtain ⟨β, hsum2, hprod2⟩ := h'
  refine ⟨Fin.append α β, ?_, ?_⟩
  · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right, hsum1, hsum2]
  · rw [Fin.prod_univ_add]; simp only [Fin.append_left, Fin.append_right]
    exact mul_le_mul hprod1 hprod2 hr' (hr.trans hprod1)

/-- **Exact ultrametric multiplication of carry bounds (§14):**
`IsCarriedBy N k H → IsCarriedBy N k' H' → IsCarriedBy N (k + k') (H * H')`. -/
theorem IsCarriedBy.mul {K X : Type*} [CommRing K] {nrm : K → ℝ}
    (hnrm_nn : ∀ x, 0 ≤ nrm x)
    (hnrm_mul : ∀ x y, nrm (x * y) ≤ nrm x * nrm y)
    (hnrm_sum : ∀ (s : Finset ((X →₀ ℕ) × (X →₀ ℕ))) (f : (X →₀ ℕ) × (X →₀ ℕ) → K),
      s.Nonempty → ∃ i ∈ s, nrm (∑ j ∈ s, f j) ≤ nrm (f i))
    {N : (X →₀ ℕ) → ℝ} {k k' : ℕ} {H H' : MvPowerSeries X K}
    (h : IsCarriedBy nrm N k H) (h' : IsCarriedBy nrm N k' H') :
    IsCarriedBy nrm N (k + k') (H * H') := by
  intro α
  rw [MvPowerSeries.coeff_mul]
  have hne : (Finset.HasAntidiagonal.antidiagonal α).Nonempty :=
    ⟨(0, α), Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add α)⟩
  obtain ⟨⟨a, b⟩, hmem, hle⟩ :=
    hnrm_sum _ (fun x => coeff x.1 H * coeff x.2 H') hne
  have hsum : a + b = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  have hm := ((h a).mul (h' b) (hnrm_nn _) (hnrm_nn _)).mono (hle.trans (hnrm_mul _ _))
  rwa [hsum] at hm

/-- Five-copy carry bound matching `GluedFormTheta.lean:62-76`:
from `IsCarriedBy N 1 (E_inv * θ)` and `IsCarriedBy N 1 (θ_copy j)` (`j : Fin 4`),
concludes `IsCarriedBy N 5 θ_inv`. -/
theorem five_copy_isCarriedBy {K X : Type*} [CommRing K] {nrm : K → ℝ}
    (hnrm_nn : ∀ x, 0 ≤ nrm x)
    (hnrm_mul : ∀ x y, nrm (x * y) ≤ nrm x * nrm y)
    (hnrm_sum : ∀ (s : Finset ((X →₀ ℕ) × (X →₀ ℕ))) (f : (X →₀ ℕ) × (X →₀ ℕ) → K),
      s.Nonempty → ∃ i ∈ s, nrm (∑ j ∈ s, f j) ≤ nrm (f i))
    {N : (X →₀ ℕ) → ℝ} {θ_inv E_inv θ : MvPowerSeries X K} {θ_copy : Fin 4 → MvPowerSeries X K}
    (hinv : θ_inv = E_inv * θ * θ_copy 0 * θ_copy 1 * θ_copy 2 * θ_copy 3)
    (h0 : IsCarriedBy nrm N 1 (E_inv * θ))
    (hc : ∀ j : Fin 4, IsCarriedBy nrm N 1 (θ_copy j)) :
    IsCarriedBy nrm N 5 θ_inv := by
  have h1 := h0.mul hnrm_nn hnrm_mul hnrm_sum (hc 0)
  have h2 := h1.mul hnrm_nn hnrm_mul hnrm_sum (hc 1)
  have h3 := h2.mul hnrm_nn hnrm_mul hnrm_sum (hc 2)
  have h4 := h3.mul hnrm_nn hnrm_mul hnrm_sum (hc 3)
  rw [hinv]
  exact h4

/-- `1 + 5 = 6` and `6 + 6 = 12` composition matching `HasLargeSplit N 12 a` (`GluedFormTheta.lean:82-115`). -/
theorem six_plus_six_split {X : Type*} {N : (X →₀ ℕ) → ℝ} {b a' : X →₀ ℕ} {r₁ r₂ : ℝ}
    (h1 : HasLargeSplit N 6 b r₁) (h2 : HasLargeSplit N 6 a' r₂)
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    HasLargeSplit N 12 (b + a') (r₁ * r₂) :=
  h1.mul h2 hr₁ hr₂

/-! ### 4. Exact Prime-Shift Operator Bridge (`Riemann-Zeta-Zero-Finding-Suite` §§2–6) -/

/-- **Exact Dirichlet-energy identity (`prime_shift_kernel.py` ↔ B3/B6):**
For any linear isometry `U` on a complex inner product space (with adjoint `U*`),
`⟪f, 2 • f - U f - U* f⟫_ℂ = ‖f - U f‖²`. -/
theorem shiftEnergy_eq_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (U : E →ₗᵢ[ℂ] E) (f : E) :
    inner ℂ f (2 • f - U f - U.toContinuousLinearMap.adjoint f) = ((‖f - U f‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : inner ℂ f (U.toContinuousLinearMap.adjoint f) = inner ℂ (U f) f :=
    ContinuousLinearMap.adjoint_inner_right U.toContinuousLinearMap f f
  have h2 : inner ℂ (U f) (U f) = inner ℂ f f := U.inner_map_map f f
  have hlhs : inner ℂ f (2 • f - U f - U.toContinuousLinearMap.adjoint f) =
      2 * inner ℂ f f - inner ℂ f (U f) - inner ℂ (U f) f := by
    rw [inner_sub_right, inner_sub_right,
        show (2 : ℕ) • f = (2 : ℂ) • f by rw [← Nat.cast_smul_eq_nsmul ℂ 2 f]; norm_num,
        inner_smul_right, h1]
  have hrhs : ((‖f - U f‖ ^ 2 : ℝ) : ℂ) = inner ℂ (f - U f) (f - U f) := by
    rw [Complex.ofReal_pow]
    exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f - U f)).symm
  rw [hlhs, hrhs, inner_sub_left, inner_sub_right, inner_sub_right, h2]
  ring

/-- **Transition count equals half shift energy (Suite §§3–4):**
For a finite group `G`, subset `T : Finset G`, indicator `f σ = if σ ∈ T then 1 else 0`,
`C_T(g) = (T.filter fun σ => g * σ ∉ T).card = (1 / 2) * ∑ σ, (f σ - f (g * σ))²`. -/
theorem transitionCount_eq_half_energy {G : Type*} [Group G] [Fintype G]
    (T : Finset G) (g : G) :
    let f : G → ℝ := fun σ => if σ ∈ T then 1 else 0
    ((T.filter fun σ => g * σ ∉ T).card : ℝ) =
      (1 / 2 : ℝ) * ∑ σ : G, (f σ - f (g * σ)) ^ 2 := by
  intro f
  have hsq : ∀ σ : G, (f σ - f (g * σ)) ^ 2 = f σ + f (g * σ) - 2 * (f σ * f (g * σ)) := fun σ => by
    dsimp only [f]; split_ifs <;> norm_num
  simp_rw [hsq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum_f : ∑ σ : G, f σ = (T.card : ℝ) := by
    simp [f]
  have hsum_fg : ∑ σ : G, f (g * σ) = (T.card : ℝ) :=
    (Equiv.sum_comp (Equiv.mulLeft g) f).trans hsum_f
  have hsum_prod : ∑ σ : G, f σ * f (g * σ) = ((T.filter fun σ => g * σ ∈ T).card : ℝ) := by
    have hpt : ∀ σ : G, f σ * f (g * σ) = if σ ∈ T ∧ g * σ ∈ T then (1 : ℝ) else 0 := fun σ => by
      dsimp only [f]; by_cases h1 : σ ∈ T <;> by_cases h2 : g * σ ∈ T <;> simp [h1, h2]
    simp_rw [hpt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg Nat.cast (congrArg Finset.card (by ext σ; simp))
  have hpart : (T.filter fun σ => g * σ ∈ T).card + (T.filter fun σ => g * σ ∉ T).card = T.card :=
    Finset.card_filter_add_card_filter_not (s := T) (p := fun σ => g * σ ∈ T)
  have hpartR : ((T.filter fun σ => g * σ ∈ T).card : ℝ) +
      ((T.filter fun σ => g * σ ∉ T).card : ℝ) = (T.card : ℝ) := by exact_mod_cast hpart
  rw [hsum_f, hsum_fg, hsum_prod]
  linarith

/-- Helper: every character of a finite abelian group takes unit-circle values. -/
theorem addChar_norm_eq_one {G : Type*} [CommGroup G] [Fintype G]
    (ϑ : AddChar (Additive G) ℂ) (x : G) : ‖ϑ (Additive.ofMul x)‖ = 1 := by
  have hfin : (ϑ (Additive.ofMul x)) ^ Fintype.card G = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have hx : Fintype.card G • Additive.ofMul x = 0 := by
      change Additive.ofMul (x ^ Fintype.card G) = Additive.ofMul 1
      rw [pow_card_eq_one]
    rw [hx, AddChar.map_zero_eq_one]
  have hn : ‖ϑ (Additive.ofMul x)‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hfin, norm_one]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_ne_zero).mp
    (hn.trans (one_pow _).symm)

/-- **Exact spectral diagonalization of the arithmetic energy operator (Suite §§4–5):**
For a finite abelian group `G`, subset `T : Finset G`, finite index set `S : Finset ι`,
weights `a : ι → ℝ`, and shifts `g : ι → G`:
`∑ i ∈ S, a i * C_T(g i) = (1 / (2 |G|)) * ∑ ϑ, λ_ϑ * |f̂(ϑ)|²`
with `λ_ϑ = 2 * ∑ i ∈ S, a i * (1 - Re ϑ(g i))` (`≥ 0` for `a i ≥ 0`, and `λ_0 = 0`). -/
theorem arithmeticEnergy_spectral_diag {G ι : Type*} [CommGroup G] [Fintype G]
    (T : Finset G) (S : Finset ι) (a : ι → ℝ) (g : ι → G) :
    let lam (ϑ : AddChar (Additive G) ℂ) : ℝ :=
      2 * ∑ i ∈ S, a i * (1 - (ϑ (Additive.ofMul (g i))).re)
    (∑ i ∈ S, a i * ((T.filter fun σ => g i * σ ∉ T).card : ℝ)) =
      (1 / (2 * (Fintype.card G : ℝ))) *
        ∑ ϑ : AddChar (Additive G) ℂ, lam ϑ * ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 ∧
    (∀ i ∈ S, 0 ≤ a i → ∀ ϑ : AddChar (Additive G) ℂ,
      0 ≤ 2 * a i * (1 - (ϑ (Additive.ofMul (g i))).re)) ∧
    lam 0 = 0 := by
  intro lam
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hCT_fourier : ∀ h : G, ((T.filter fun σ => h * σ ∉ T).card : ℝ) =
      (1 / (Fintype.card G : ℝ)) *
        ∑ ϑ : AddChar (Additive G) ℂ,
          ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 * (1 - (ϑ (Additive.ofMul h)).re) := by
    intro h
    have hchar_inv : ∀ (ϑ : AddChar (Additive G) ℂ) (x : G),
        star (ϑ (Additive.ofMul x)) = ϑ (Additive.ofMul x⁻¹) := fun ϑ x => by
      have hn := addChar_norm_eq_one ϑ x
      have hmul : ϑ (Additive.ofMul x) * ϑ (Additive.ofMul x⁻¹) = 1 := by
        rw [← AddChar.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one, AddChar.map_zero_eq_one]
      have hconj : ϑ (Additive.ofMul x) * star (ϑ (Additive.ofMul x)) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
      have hne : ϑ (Additive.ofMul x) ≠ 0 := fun hz => by simp [hz] at hn
      exact mul_left_cancel₀ hne (hconj.trans hmul.symm)
    have horth : ∀ x : G, ∑ ϑ : AddChar (Additive G) ℂ, ϑ (Additive.ofMul x) =
        if x = 1 then (Fintype.card G : ℂ) else 0 := fun x => by
      rw [AddChar.sum_apply_eq_ite]
      change (if Additive.ofMul x = 0 then (Fintype.card (Additive G) : ℂ) else 0) = _
      have hiff : Additive.ofMul x = 0 ↔ x = 1 := Additive.ofMul.injective.eq_iff
      rw [Fintype.card_congr Additive.ofMul.symm]; simp [hiff]
    have hsum_C : ∀ u : G,
        (∑ ϑ : AddChar (Additive G) ℂ,
          ((‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 : ℝ) : ℂ) * ϑ (Additive.ofMul u)) =
        (Fintype.card G : ℂ) * ((T.filter fun σ => u * σ ∈ T).card : ℂ) := fun u => by
      have hexp : ∀ ϑ : AddChar (Additive G) ℂ,
          ((‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 : ℝ) : ℂ) * ϑ (Additive.ofMul u) =
          ∑ σ₁ ∈ T, ∑ σ₂ ∈ T, ϑ (Additive.ofMul (u * σ₂ * σ₁⁻¹)) := fun ϑ => by
        have hsq : ((‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 : ℝ) : ℂ) =
            (∑ σ₁ ∈ T, star (ϑ (Additive.ofMul σ₁))) *
            star (∑ σ₂ ∈ T, star (ϑ (Additive.ofMul σ₂))) := by
          rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
        rw [hsq]
        have hstar_sum : star (∑ σ₂ ∈ T, star (ϑ (Additive.ofMul σ₂))) =
            ∑ σ₂ ∈ T, ϑ (Additive.ofMul σ₂) := by
          rw [star_sum]
          exact Finset.sum_congr rfl fun σ₂ _ => star_star _
        rw [hstar_sum]
        simp only [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
        rw [hchar_inv ϑ σ₁, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
            ← ofMul_mul, ← ofMul_mul]
        congr 1; congr 1
        rw [mul_comm (σ₁⁻¹ * σ₂) u, mul_comm σ₁⁻¹ σ₂, ← mul_assoc]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc ∑ σ₁ ∈ T, ∑ ϑ : AddChar (Additive G) ℂ, ∑ σ₂ ∈ T, ϑ (Additive.ofMul (u * σ₂ * σ₁⁻¹))
          = ∑ σ₁ ∈ T, ∑ σ₂ ∈ T, ∑ ϑ : AddChar (Additive G) ℂ, ϑ (Additive.ofMul (u * σ₂ * σ₁⁻¹)) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ σ₁ ∈ T, ∑ σ₂ ∈ T, if u * σ₂ * σ₁⁻¹ = 1 then (Fintype.card G : ℂ) else 0 := by
              simp_rw [horth]
        _ = (Fintype.card G : ℂ) * ∑ σ₂ ∈ T, if u * σ₂ ∈ T then (1 : ℂ) else 0 := by
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun σ₂ _ => ?_
              have hiff : ∀ σ₁ : G, (u * σ₂ * σ₁⁻¹ = 1) ↔ σ₁ = u * σ₂ := fun σ₁ =>
                ⟨fun heq => (eq_of_mul_inv_eq_one heq).symm, fun heq => by rw [heq, mul_inv_cancel]⟩
              simp_rw [hiff]
              by_cases hm : u * σ₂ ∈ T <;> simp [hm]
        _ = (Fintype.card G : ℂ) * ((T.filter fun σ => u * σ ∈ T).card : ℂ) := by
              congr 1; rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hparseval : (∑ ϑ : AddChar (Additive G) ℂ, ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2) =
        (Fintype.card G : ℝ) * (T.card : ℝ) := by
      have h1 := congrArg Complex.re (hsum_C 1)
      simp only [ofMul_one, AddChar.map_zero_eq_one, mul_one, one_mul,
        Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        mul_zero, sub_zero] at h1
      have hflt : T.filter (fun σ => σ ∈ T) = T := by ext σ; simp
      rwa [hflt] at h1
    have hcorr : (∑ ϑ : AddChar (Additive G) ℂ,
        ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 * (ϑ (Additive.ofMul h)).re) =
        (Fintype.card G : ℝ) * ((T.filter fun σ => h * σ ∈ T).card : ℝ) := by
      have hh := congrArg Complex.re (hsum_C h)
      simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.natCast_re, Complex.natCast_im, mul_zero] at hh
      exact hh
    have hpart : ((T.filter fun σ => h * σ ∈ T).card : ℝ) +
        ((T.filter fun σ => h * σ ∉ T).card : ℝ) = (T.card : ℝ) := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := T) (p := fun σ => h * σ ∈ T)
    have hRHS : ∑ ϑ : AddChar (Additive G) ℂ,
        ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 * (1 - (ϑ (Additive.ofMul h)).re) =
        (Fintype.card G : ℝ) * ((T.card : ℝ) - ((T.filter fun σ => h * σ ∈ T).card : ℝ)) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hparseval, hcorr]
    rw [hRHS]; field_simp [hcard_pos.ne']; linarith
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [hCT_fourier]
    calc ∑ i ∈ S, a i * ((1 / (Fintype.card G : ℝ)) *
            ∑ ϑ : AddChar (Additive G) ℂ,
              ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 * (1 - (ϑ (Additive.ofMul (g i))).re))
        = ∑ i ∈ S, ∑ ϑ : AddChar (Additive G) ℂ,
            (1 / (Fintype.card G : ℝ)) *
              (a i * (1 - (ϑ (Additive.ofMul (g i))).re) * ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [show a i * ((1 / (Fintype.card G : ℝ)) *
                    ∑ ϑ : AddChar (Additive G) ℂ,
                      ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 * (1 - (ϑ (Additive.ofMul (g i))).re)) =
                  (1 / (Fintype.card G : ℝ)) *
                    (a i * ∑ ϑ : AddChar (Additive G) ℂ,
                      ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 * (1 - (ϑ (Additive.ofMul (g i))).re)) by ring,
                  Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ϑ _ => by ring
      _ = ∑ ϑ : AddChar (Additive G) ℂ, ∑ i ∈ S,
            (1 / (Fintype.card G : ℝ)) *
              (a i * (1 - (ϑ (Additive.ofMul (g i))).re) * ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2) :=
              Finset.sum_comm
      _ = (1 / (2 * (Fintype.card G : ℝ))) * ∑ ϑ : AddChar (Additive G) ℂ,
            lam ϑ * ‖∑ σ ∈ T, star (ϑ (Additive.ofMul σ))‖ ^ 2 := by
              dsimp only [lam]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ϑ _ => ?_
              rw [← Finset.mul_sum, ← Finset.sum_mul]
              field_simp [hcard_pos.ne']
  · intro i _ hai ϑ
    have hre_le : (ϑ (Additive.ofMul (g i))).re ≤ 1 :=
      (Complex.re_le_norm _).trans_eq (addChar_norm_eq_one ϑ (g i))
    exact mul_nonneg (by linarith) (by linarith)
  · simp [lam]

/-- **Exact sieve integral identity (Suite §6):**
For `1 ≤ x` and any `c : ℕ → ℝ`,
`∫ t in (1 : ℝ)..x, (∑ n ∈ Icc 1 ⌊t⌋₊, c n) / t^2 = ∑ n ∈ Icc 1 ⌊x⌋₊, c n * (1 / n - 1 / x)`.
Applying `c n = if n ≡ 1 [MOD Q] then Λ(n)(1 - χ_d(n)) else 0` connects `ψ_{d,Q}` directly to
`R_{d,Q}(x)`. -/
theorem sieve_integral_eq_sum (c : ℕ → ℝ) {x : ℝ} (hx : 1 ≤ x) :
    ∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n) / t ^ 2 =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, c n * ((1 : ℝ) / (n : ℝ) - 1 / x) := by
  let N := ⌊x⌋₊
  let ind (n : ℕ) : ℝ → ℝ := Set.indicator (Set.Ici (n : ℝ)) (fun u => c n / u ^ 2)
  have hrewrite : ∀ t ∈ Set.Icc (1 : ℝ) x,
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n) / t ^ 2 = ∑ n ∈ Finset.Icc 1 N, ind n t := by
    intro t ht
    rw [Finset.sum_div]
    have hsub : Finset.Icc 1 ⌊t⌋₊ ⊆ Finset.Icc 1 N :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono ht.2)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      have hn_le_t : (n : ℝ) ≤ t := (Nat.le_floor_iff (by linarith [ht.1])).mp (Finset.mem_Icc.mp hn).2
      exact (Set.indicator_of_mem (Set.mem_Ici.mpr hn_le_t) (fun u => c n / u ^ 2)).symm
    · intro n hnN hnot
      have hgt : t < (n : ℝ) := by
        by_contra hle; push Not at hle
        have hfl : n ≤ ⌊t⌋₊ := (Nat.le_floor_iff (by linarith [ht.1])).mpr hle
        exact hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hnN).1, hfl⟩)
      exact Set.indicator_of_notMem (Set.notMem_Ici.mpr hgt) _
  have hcongr : ∫ t in (1 : ℝ)..x, (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, c n) / t ^ 2 =
      ∫ t in (1 : ℝ)..x, ∑ n ∈ Finset.Icc 1 N, ind n t := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    exact hrewrite t ht
  rw [hcongr]
  have hint_left : ∀ n : ℕ, 1 ≤ n →
      IntervalIntegrable (ind n) MeasureTheory.volume 1 (n : ℝ) := fun n hn => by
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
    have hae_ne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (n : ℝ) :=
      MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (n : ℝ))
    filter_upwards [MeasureTheory.ae_restrict_of_ae hae_ne,
      MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t hne ht
    rw [Set.uIoc_of_le hn_ge1] at ht
    exact (Set.indicator_of_notMem (Set.notMem_Ici.mpr (lt_of_le_of_ne ht.2 hne)) _).symm
  have hint_right : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x →
      IntervalIntegrable (ind n) MeasureTheory.volume (n : ℝ) x := fun n hn hnx => by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hcont_r : ContinuousOn (fun u : ℝ => c n / u ^ 2) (Set.Icc (n : ℝ) x) :=
      continuousOn_const.div (continuousOn_pow 2) fun u hu => by
        have hpos : 0 < u := lt_of_lt_of_le hn_pos hu.1
        positivity
    refine (hcont_r.intervalIntegrable_of_Icc hnx).congr ?_
    intro t ht
    rw [Set.uIoc_of_le hnx] at ht
    exact (Set.indicator_of_mem (Set.mem_Ici.mpr ht.1.le) (fun u => c n / u ^ 2)).symm
  have hint_one : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable (ind n) MeasureTheory.volume 1 x :=
    fun n hn => (hint_left n (Finset.mem_Icc.mp hn).1).trans
      (hint_right n (Finset.mem_Icc.mp hn).1
        ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2))
  rw [intervalIntegral.integral_finsetSum hint_one]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_le_x : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hn).2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hx_pos : (0 : ℝ) < x := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint_left n hn1) (hint_right n hn1 hn_le_x)]
  have hzero : ∫ t in (1 : ℝ)..(n : ℝ), ind n t = 0 := by
    have h : ∫ t in (1 : ℝ)..(n : ℝ), ind n t = ∫ _t in (1 : ℝ)..(n : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      have hae_ne : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (n : ℝ) :=
        MeasureTheory.compl_mem_ae_iff.mpr (MeasureTheory.measure_singleton (n : ℝ))
      filter_upwards [hae_ne] with t hne ht
      rw [Set.uIoc_of_le hn_ge1] at ht
      exact Set.indicator_of_notMem (Set.notMem_Ici.mpr (lt_of_le_of_ne ht.2 hne)) _
    simpa using h
  have hval : ∫ t in (n : ℝ)..x, ind n t = c n * ((1 : ℝ) / (n : ℝ) - 1 / x) := by
    have hcongr2 : ∫ t in (n : ℝ)..x, ind n t = ∫ t in (n : ℝ)..x, c n * t ^ (-2 : ℤ) := by
      refine intervalIntegral.integral_congr ?_
      intro t ht
      rw [Set.uIcc_of_le hn_le_x] at ht
      dsimp only [ind]
      rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht.1), div_eq_mul_inv, zpow_neg, zpow_ofNat]
    rw [hcongr2, intervalIntegral.integral_const_mul,
        integral_zpow (Or.inr ⟨by norm_num, fun h0 => by
          rw [Set.uIcc_of_le hn_le_x] at h0; linarith [h0.1]⟩)]
    have hne1 : (-2 : ℤ) + 1 = -1 := by norm_num
    rw [hne1]
    simp only [zpow_neg_one, Int.cast_neg]
    field_simp [hn_pos.ne', hx_pos.ne']; ring
  rw [hzero, zero_add, hval]

end GreenV11.B6.Carry
