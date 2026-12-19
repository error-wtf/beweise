import Mathlib
import CatMapDynamics
import GoldenPhaseCatMap
import RelativePhaseLattice
import FivePhaseTorusConjugacy

/-!
# Ergodizität und Mischung ganzzahliger Torusautomorphismen

Für unimodulares `A` mit `det((A^k)ᵀ − I) ≠ 0` für jedes `k ≥ 1` wiederholt sich kein nichttrivialer
Fourier-Index unter der dualen Wirkung. Für zwei trigonometrische Polynome ist die Korrelation deshalb
ab einem endlichen Zeitpunkt gleich dem Produkt der Mittelwerte. Dichtheit und eine gleichmäßige
Fehlerabschätzung liefern den Grenzwert für stetige Testfunktionen gegen `L²`-Funktionen.
Invariante Mengen haben dann Haar-Maß null oder eins.

`torusMap_ergodic` und `torusMap_mixing` gelten insbesondere für `catM`, `goldBH`, `goldBH²` und `catM4`.
Die ursprüngliche schwächere Voraussetzung widerlegt `CatMapDynamicsErgodicErratum`.
Die zehn Zielsätze stammen aus `OFFEN_CatMapDynamics` in Commit `0f96326`. Beweise von ZCode, 19.12.2026.
-/

open Matrix Real MeasureTheory Set Filter
open scoped Topology ENNReal

/-- `L²` ist ein normierter Raum. -/
local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

namespace CarmenCore.V25

/-- `0 < 1` als Instanz: das Haar-Maß `AddCircle.haarAddCircle` verlangt `Fact (0 < T)`. -/
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Das Haar-Maß des Torus ist ein Wahrscheinlichkeitsmaß (als Instanz für `simp` und `Lp`). -/
local instance torusHaar_probability (n : Type*) [Fintype n] : IsProbabilityMeasure (torusHaar n) :=
  torusHaar_isProbabilityMeasure n

/-! ### Mittelwerte und Orthogonalität der Charaktere -/

/-- Ein nichttrivialer Charakter des Einheitskreises hat Mittelwert Null. -/
theorem integral_fourier_ne_zero' {m : ℤ} (hm : m ≠ 0) :
    ∫ x : UnitAddCircle, fourier m x ∂AddCircle.haarAddCircle = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle) (g := ((1 : ℝ) / 2 / m : ℝ))
    (fun x => fourier_add_half_inv_index hm zero_lt_one x)

/-- Fubini für das Haar-Maß des Torus. -/
theorem integral_prod_torusHaar (n : Type*) [Fintype n] (f : (i : n) → UnitAddCircle → ℂ) :
    ∫ x : UnitAddTorus n, ∏ i, f i (x i) ∂(torusHaar n) = ∏ i, ∫ x, f i x ∂AddCircle.haarAddCircle := by
  rw [torusHaar]
  exact integral_fintype_prod_eq_prod f

/-- Mittelwert eines Charakters des Torus. -/
theorem integral_mFourier (n : Type*) [Fintype n] (k : n → ℤ) :
    ∫ x : UnitAddTorus n, UnitAddTorus.mFourier k x ∂(torusHaar n) = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [UnitAddTorus.mFourier_zero]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
    rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk,
      integral_prod_torusHaar n (fun i (x : UnitAddCircle) => fourier (k i) x),
      Finset.prod_eq_zero (Finset.mem_univ i) (integral_fourier_ne_zero' hi)]
    simp [hk]

/-- Orthogonalität: `∫ χ_a χ_b` ist `1` für `a + b = 0` und sonst `0`. -/
theorem integral_mFourier_mul (n : Type*) [Fintype n] (a b : n → ℤ) :
    ∫ x : UnitAddTorus n, UnitAddTorus.mFourier a x * UnitAddTorus.mFourier b x ∂(torusHaar n)
      = if a + b = 0 then 1 else 0 := by
  have h : (fun x : UnitAddTorus n => UnitAddTorus.mFourier a x * UnitAddTorus.mFourier b x)
      = fun x => UnitAddTorus.mFourier (a + b) x := funext fun x => by rw [UnitAddTorus.mFourier_add]
  rw [h]
  exact integral_mFourier n (a + b)

/-! ### Charaktere unter der Iterierten -/

/-- Unter der `k`-ten Iterierten wird der Charakter `mFourier c` zu `mFourier ((A^k)ᵀ c)`. -/
theorem mFourier_torusMap_iterate {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (k : ℕ) (c : n → ℤ)
    (x : UnitAddTorus n) :
    UnitAddTorus.mFourier c ((torusMap A)^[k] x) = UnitAddTorus.mFourier (((A ^ k)ᵀ) *ᵥ c) x := by
  induction k generalizing c x with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', mFourier_torusMap, ih, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
        ← pow_succ']

/-- Die Bahnen `k ↦ (A^k)ᵀ a` nichttrivialer Indizes treffen jeden Wert höchstens einmal: unter der
Hypothese `det ((A^k)ᵀ − 1) ≠ 0` (`k ≥ 1`) ist die Folge der Charaktere unter der Iterierten irgendwann
von jedem festen Charakter verschieden. -/
theorem eventually_transpose_pow_mulVec_ne {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (hA : IsUnit A.det) (h : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0) (a b : n → ℤ) (ha : a ≠ 0) :
    ∀ᶠ k in atTop, (A ^ k)ᵀ *ᵥ a ≠ b := by
  have hdet : ∀ k : ℕ, ((A ^ k)ᵀ).det ≠ 0 := fun k => by
    rw [Matrix.det_transpose, Matrix.det_pow]; exact (hA.pow k).ne_zero
  have inj : ∀ k : ℕ, ∀ v : n → ℤ, (A ^ k)ᵀ *ᵥ v = 0 → v = 0 :=
    fun k v hv => Matrix.eq_zero_of_mulVec_eq_zero (hdet k) hv
  have key : ∀ {k l : ℕ}, k < l → (A ^ k)ᵀ *ᵥ a = (A ^ l)ᵀ *ᵥ a → False := by
    intro k l hkl heq
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hkl
    have hp : A ^ l = A ^ k * A ^ (d + 1) := by
      rw [hd, show k + d + 1 = k + (d + 1) by omega, pow_add]
    have h1 : ((A ^ (d + 1))ᵀ) *ᵥ ((A ^ k)ᵀ *ᵥ a) = (A ^ k)ᵀ *ᵥ a := by
      rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hp, heq]
    have h2 : ((A ^ (d + 1))ᵀ - 1) *ᵥ ((A ^ k)ᵀ *ᵥ a) = 0 := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1, sub_self]
    exact ha (inj k a (Matrix.eq_zero_of_mulVec_eq_zero (h (d + 1) (by omega)) h2))
  rw [Filter.eventually_atTop]
  by_cases hex : ∃ k, (A ^ k)ᵀ *ᵥ a = b
  · obtain ⟨k₀, hk₀⟩ := hex
    refine ⟨k₀ + 1, fun l hl hle => key (Nat.lt_of_succ_le hl) (hk₀.trans hle.symm)⟩
  · exact ⟨0, fun l _ hle => absurd ⟨l, hle⟩ hex⟩

/-- Schließlich ist die Korrelation zweier Charaktere genau das Produkt ihrer Mittelwerte. -/
theorem eventually_integral_mFourier_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (hA : IsUnit A.det) (h : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0) (a b : n → ℤ) :
    ∀ᶠ k in atTop, (∫ x : UnitAddTorus n,
        UnitAddTorus.mFourier a ((torusMap A)^[k] x) * UnitAddTorus.mFourier b x ∂(torusHaar n))
      = (∫ x, UnitAddTorus.mFourier a x ∂(torusHaar n)) * (∫ x, UnitAddTorus.mFourier b x ∂(torusHaar n)) := by
  by_cases ha : a = 0
  · subst ha
    filter_upwards [] with k
    simp [UnitAddTorus.mFourier_zero]
  · filter_upwards [eventually_transpose_pow_mulVec_ne A hA h a (-b) ha] with k hk
    have hf : (fun x : UnitAddTorus n =>
        UnitAddTorus.mFourier a ((torusMap A)^[k] x) * UnitAddTorus.mFourier b x)
        = fun x => UnitAddTorus.mFourier ((A ^ k)ᵀ *ᵥ a) x * UnitAddTorus.mFourier b x :=
      funext fun x => by rw [mFourier_torusMap_iterate]
    rw [hf]
    rw [integral_mFourier_mul, ite_eq_right (fun h0 => hk (eq_neg_of_add_eq_zero_left h0)), integral_mFourier,
      ite_eq_right ha, zero_mul]

/-- Korrelation zweier Charaktere gegen das Produkt der Mittelwerte. -/
theorem tendsto_integral_mFourier_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (hA : IsUnit A.det) (h : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0) (a b : n → ℤ) :
    Tendsto (fun k : ℕ => ∫ x : UnitAddTorus n,
        UnitAddTorus.mFourier a ((torusMap A)^[k] x) * UnitAddTorus.mFourier b x ∂(torusHaar n)) atTop
      (𝓝 ((∫ x, UnitAddTorus.mFourier a x ∂(torusHaar n)) *
        (∫ x, UnitAddTorus.mFourier b x ∂(torusHaar n)))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_integral_mFourier_mul A hA h a b] with k hk
  exact hk.symm

/-! ### Trigonometrische Polynome: endliche Linearkombinationen von Charakteren -/

/-- Lineare Hülle der Charaktere in `C(UnitAddTorus n, ℂ)`. -/
noncomputable def trigPoly (n : Type*) [Fintype n] : Submodule ℂ (C(UnitAddTorus n, ℂ)) :=
  Submodule.span ℂ (range (UnitAddTorus.mFourier : (n → ℤ) → C(UnitAddTorus n, ℂ)))

/-- Ein trigonometrisches Polynom ist eine endliche Linearkombination der Charaktere. -/
theorem trigPoly_eq_sum {n : Type*} [Fintype n] {p : C(UnitAddTorus n, ℂ)} (hp : p ∈ trigPoly n) :
    ∃ c : (n → ℤ) →₀ ℂ, ∑ i ∈ c.support, c i • UnitAddTorus.mFourier i = p := by
  have := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
  simpa [Finsupp.sum, Finset.sum_filter] using this

/-! ### Integrierbarkeit auf dem kompakten Torus -/

/-- Stetige Funktionen auf dem kompakten Torus liegen in jedem `Lᵖ`. -/
theorem Continuous.memLp_torusHaar {n : Type*} [Fintype n] {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus n → E} (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p (torusHaar n) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => hC x (Set.mem_univ x))

/-- Produkte stetiger Funktionen sind integrierbar. -/
theorem integrable_mul_continuous {n : Type*} [Fintype n] {f g : UnitAddTorus n → ℂ} (hf : Continuous f)
    (hg : Continuous g) : Integrable (fun x => f x * g x) (torusHaar n) := by
  have hb : ∀ᵐ x ∂(torusHaar n), (‖(fun a b : ℂ => a * b) (f x) (g x)‖₊ : NNReal)
      ≤ (1 : NNReal) * ‖f x‖₊ * ‖g x‖₊ := Filter.Eventually.of_forall fun x => by simp
  exact MemLp.integrable le_rfl (MemLp.of_bilin (fun a b : ℂ => a * b) 1
    (Continuous.memLp_torusHaar hf 2) (Continuous.memLp_torusHaar hg 2) (by fun_prop) hb)

/-- Stetigkeit unter der Iterierten. -/
theorem continuous_comp_iterate {n : Type*} [Fintype n] (A : Matrix n n ℤ) (k : ℕ) {E : Type*}
    [TopologicalSpace E] {f : UnitAddTorus n → E} (hf : Continuous f) :
    Continuous (fun x => f ((torusMap A)^[k] x)) := hf.comp ((torusMap_continuous A).iterate k)

theorem ContinuousMap.integrable_torusHaar {n : Type*} [Fintype n] (p : C(UnitAddTorus n, ℂ)) :
    Integrable (fun x => p x) (torusHaar n) :=
  MemLp.integrable le_rfl (Continuous.memLp_torusHaar p.continuous 1)

theorem ContinuousMap.integrable_comp_iterate {n : Type*} [Fintype n] (A : Matrix n n ℤ) (k : ℕ)
    (p q : C(UnitAddTorus n, ℂ)) : Integrable (fun x => p ((torusMap A)^[k] x) * q x) (torusHaar n) :=
  integrable_mul_continuous (continuous_comp_iterate A k p.continuous) q.continuous

/-! ### Zwei trigonometrische Polynome -/

/-- Zwei trigonometrische Polynome: die Korrelation ist ab einem Index genau das Produkt der Mittelwerte. -/
theorem mixing_trigPoly {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (hA : IsUnit A.det)
    (h : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0) {p q : C(UnitAddTorus n, ℂ)}
    (hp : p ∈ trigPoly n) (hq : q ∈ trigPoly n) : ∃ K : ℕ, ∀ k ≥ K,
      ∫ x, p ((torusMap A)^[k] x) * q x ∂(torusHaar n)
        = (∫ x, p x ∂(torusHaar n)) * (∫ x, q x ∂(torusHaar n)) := by
  induction hp, hq using Submodule.span_induction₂ with
  | mem_mem p q hp hq =>
      obtain ⟨a, rfl⟩ := Set.mem_range.mp hp
      obtain ⟨b, rfl⟩ := Set.mem_range.mp hq
      exact Filter.eventually_atTop.mp (eventually_integral_mFourier_mul A hA h a b)
  | zero_left q _ => exact ⟨0, fun k _ => by simp⟩
  | zero_right p _ => exact ⟨0, fun k _ => by simp⟩
  | add_left p₁ p₂ q _ _ _ ih₁ ih₂ =>
      obtain ⟨K₁, h₁⟩ := ih₁
      obtain ⟨K₂, h₂⟩ := ih₂
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      have hf : (fun x : UnitAddTorus n => (p₁ + p₂) ((torusMap A)^[k] x) * q x)
          = fun x => p₁ ((torusMap A)^[k] x) * q x + p₂ ((torusMap A)^[k] x) * q x := by
        funext x; rw [ContinuousMap.add_apply, add_mul]
      rw [hf, integral_add (ContinuousMap.integrable_comp_iterate A k p₁ q)
        (ContinuousMap.integrable_comp_iterate A k p₂ q),
        h₁ k ((le_max_left K₁ K₂).trans hk), h₂ k ((le_max_right K₁ K₂).trans hk)]
      simp only [ContinuousMap.add_apply, integral_add (ContinuousMap.integrable_torusHaar p₁) (ContinuousMap.integrable_torusHaar p₂), add_mul]
  | add_right p q₁ q₂ _ _ _ ih₁ ih₂ =>
      obtain ⟨K₁, h₁⟩ := ih₁
      obtain ⟨K₂, h₂⟩ := ih₂
      refine ⟨max K₁ K₂, fun k hk => ?_⟩
      have hf : (fun x : UnitAddTorus n => p ((torusMap A)^[k] x) * (q₁ + q₂) x)
          = fun x => p ((torusMap A)^[k] x) * q₁ x + p ((torusMap A)^[k] x) * q₂ x := by
        funext x; rw [ContinuousMap.add_apply, mul_add]
      rw [hf, integral_add (ContinuousMap.integrable_comp_iterate A k p q₁)
        (ContinuousMap.integrable_comp_iterate A k p q₂),
        h₁ k ((le_max_left K₁ K₂).trans hk), h₂ k ((le_max_right K₁ K₂).trans hk)]
      simp only [ContinuousMap.add_apply, integral_add (ContinuousMap.integrable_torusHaar q₁) (ContinuousMap.integrable_torusHaar q₂), mul_add]
  | smul_left c p q _ _ ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K, fun k hk => ?_⟩
      have hf : (fun x : UnitAddTorus n => (c • p) ((torusMap A)^[k] x) * q x)
          = fun x => c * (p ((torusMap A)^[k] x) * q x) := by
        funext x; rw [ContinuousMap.smul_apply, smul_eq_mul]; ring
      rw [hf, integral_const_mul, hK k hk]
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
      ring
  | smul_right c p q _ _ ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K, fun k hk => ?_⟩
      have hf : (fun x : UnitAddTorus n => p ((torusMap A)^[k] x) * (c • q) x)
          = fun x => c * (p ((torusMap A)^[k] x) * q x) := by
        funext x; rw [ContinuousMap.smul_apply, smul_eq_mul]; ring
      rw [hf, integral_const_mul, hK k hk]
      simp only [ContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
      ring

/-! ### Approximation in `L²` durch trigonometrische Polynome -/

/-- Die lineare Hülle der Charaktere liegt in `L²` dicht: jedes `L²`-Element lässt sich durch ein
trigonometrisches Polynom (als stetige Funktion) beliebig gut annähern. -/
theorem exists_trigPoly_approx {n : Type*} [Fintype n] (u : Lp ℂ 2 (torusHaar n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ∈ trigPoly n, ‖ContinuousMap.toLp 2 (torusHaar n) ℂ p - u‖ < ε := by
  have hmem : u ∈ (closure ((Submodule.span ℂ (range (fun i : n → ℤ => (UnitAddTorus.mFourierLp 2 i : Lp ℂ 2 (torusHaar n)))) : Submodule ℂ (Lp ℂ 2 (torusHaar n))) : Set _)) := by
    have h0 : u ∈ (Submodule.span ℂ (range (fun i : n → ℤ => (UnitAddTorus.mFourierLp 2 i : Lp ℂ 2 (torusHaar n))))).topologicalClosure := by
      rw [UnitAddTorus.span_mFourierLp_closure_eq_top (d := n) (by norm_num)]; trivial
    rw [← Submodule.topologicalClosure_coe]
    exact h0
  obtain ⟨P, hP, hd⟩ := Metric.mem_closure_iff.mp hmem ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP
  refine ⟨∑ i ∈ c.support, c i • UnitAddTorus.mFourier i, ?_, ?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · have hT : ContinuousMap.toLp 2 (torusHaar n) ℂ (∑ i ∈ c.support, c i • UnitAddTorus.mFourier i) = P := by
      rw [map_sum]
      simp only [map_smul]
      exact hc
    rw [hT]
    rw [dist_comm u P, dist_eq_norm] at hd
    exact hd

/-! ### Die Paarung `L² × L² → ℂ` als Bilinearform -/

section L2Paarung

variable {n : Type*} [Fintype n]

/-- Die Multiplikation in ℂ als stetige bilineare Abbildung (Argumente vertauscht: `(a, b) ↦ b * a`). -/
noncomputable def cmulMap : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.lsmul ℂ ℂ

@[simp] lemma cmulMap_apply (a b : ℂ) : cmulMap a b = b * a := by
  simp [cmulMap, ContinuousLinearMap.lsmul_apply, mul_comm]

/-- Die Paarung `(u, v) ↦ ∫ u v` auf `L²`, über das Produkt in `L¹` gefasst (Hölder). -/
noncomputable def integralMul (u v : Lp ℂ 2 (torusHaar n)) : ℂ :=
  MeasureTheory.L1.integral (cmulMap.holder 1 v u)

lemma integralMul_apply (u v : Lp ℂ 2 (torusHaar n)) :
    integralMul u v = ∫ x, u x * v x ∂(torusHaar n) := by
  rw [integralMul, MeasureTheory.L1.integral_eq_integral,
    integral_congr_ae (cmulMap.coeFn_holder (r := 1) v u)]
  rw [show (fun x => cmulMap (v x) (u x)) = fun x => u x * v x from funext fun x => cmulMap_apply _ _]

lemma integralMul_add_left (u u' v : Lp ℂ 2 (torusHaar n)) :
    integralMul (u + u') v = integralMul u v + integralMul u' v := by
  simp [integralMul, cmulMap.holder_add_right, MeasureTheory.L1.integral_add]

lemma integralMul_add_right (u v v' : Lp ℂ 2 (torusHaar n)) :
    integralMul u (v + v') = integralMul u v + integralMul u v' := by
  simp [integralMul, cmulMap.holder_add_left, MeasureTheory.L1.integral_add]

lemma norm_integralMul_le (u v : Lp ℂ 2 (torusHaar n)) : ‖integralMul u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [integralMul]
  refine (MeasureTheory.L1.norm_integral_le _).trans ((cmulMap.norm_holder_apply_apply_le (r := 1) v u).trans ?_)
  have h1 : ‖cmulMap‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le (𝕜 := ℂ) (R := ℂ)
  calc ‖cmulMap‖ * ‖v‖ * ‖u‖ ≤ 1 * ‖v‖ * ‖u‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
    _ = ‖u‖ * ‖v‖ := by ring

/-- Die konstante Eins in `L²`. -/
noncomputable def oneLp : Lp ℂ 2 (torusHaar n) := MeasureTheory.Lp.const 2 (torusHaar n) 1

lemma oneLp_coeFn : ∀ᵐ x ∂(torusHaar n), oneLp x = (1 : ℂ) := by
  simp only [oneLp]
  filter_upwards [MeasureTheory.Lp.coeFn_const (E := ℂ) 2 (torusHaar n) 1] with x hx
  exact hx

lemma norm_oneLp_le : ‖(oneLp : Lp ℂ 2 (torusHaar n))‖ ≤ 1 := by
  refine (MeasureTheory.Lp.norm_const_le (E := ℂ) 2 (torusHaar n) 1).trans ?_
  rw [MeasureTheory.measureReal_def]
  simp

lemma integralMul_one (u : Lp ℂ 2 (torusHaar n)) :
    integralMul u oneLp = ∫ x, u x ∂(torusHaar n) := by
  rw [integralMul_apply]
  refine integral_congr_ae ?_
  filter_upwards [oneLp_coeFn] with x hx
  simp only [hx, mul_one]

lemma norm_integral_le (u : Lp ℂ 2 (torusHaar n)) : ‖∫ x, u x ∂(torusHaar n)‖ ≤ ‖u‖ := by
  rw [← integralMul_one]
  calc ‖integralMul u oneLp‖ ≤ ‖u‖ * ‖(oneLp : Lp ℂ 2 (torusHaar n))‖ := norm_integralMul_le u oneLp
    _ ≤ ‖u‖ * 1 := mul_le_mul_of_nonneg_left norm_oneLp_le (norm_nonneg _)
    _ = ‖u‖ := mul_one _

lemma integrableLp (u : Lp ℂ 2 (torusHaar n)) : Integrable u (torusHaar n) :=
  (MeasureTheory.Lp.memLp u).integrable (show (1 : ℝ≥0∞) ≤ 2 by norm_num)

lemma integral_subLp (u v : Lp ℂ 2 (torusHaar n)) :
    ∫ x, (u - v) x ∂(torusHaar n) = ∫ x, u x ∂(torusHaar n) - ∫ x, v x ∂(torusHaar n) := by
  rw [integral_congr_ae (MeasureTheory.Lp.coeFn_sub u v)]
  exact integral_sub (integrableLp u) (integrableLp v)

lemma norm_integral_sub_le (u v : Lp ℂ 2 (torusHaar n)) :
    ‖∫ x, u x ∂(torusHaar n) - ∫ x, v x ∂(torusHaar n)‖ ≤ ‖u - v‖ := by
  rw [← integral_subLp u v]
  exact norm_integral_le _

variable [DecidableEq n]

/-- Der Kompositionsoperator von `(torusMap A)^[k]` auf `L²`. -/
noncomputable def compOp (A : Matrix n n ℤ) (hA : IsUnit A.det) (k : ℕ) :
    Lp ℂ 2 (torusHaar n) →+ Lp ℂ 2 (torusHaar n) :=
  MeasureTheory.Lp.compMeasurePreserving (torusMap A)^[k] ((torusMap_measurePreserving A hA).iterate k)

@[simp] lemma compOp_norm (A : Matrix n n ℤ) (hA : IsUnit A.det) (k : ℕ) (u : Lp ℂ 2 (torusHaar n)) :
    ‖compOp A hA k u‖ = ‖u‖ := MeasureTheory.Lp.norm_compMeasurePreserving u _

lemma compOp_coeFn (A : Matrix n n ℤ) (hA : IsUnit A.det) (k : ℕ) (u : Lp ℂ 2 (torusHaar n)) :
    ∀ᵐ x ∂(torusHaar n), compOp A hA k u x = u ((torusMap A)^[k] x) := by
  simp only [compOp]
  filter_upwards [MeasureTheory.Lp.coeFn_compMeasurePreserving u _] with x hx
  rw [hx, Function.comp_apply]

/-- Für stetige `g` ist `compOp` die Komposition mit `(torusMap A)^[k]`. -/
lemma compOp_toLp_coeFn (A : Matrix n n ℤ) (hA : IsUnit A.det) (k : ℕ) (g : C(UnitAddTorus n, ℂ)) :
    ∀ᵐ x ∂(torusHaar n),
    compOp A hA k (ContinuousMap.toLp 2 (torusHaar n) ℂ g) x = g ((torusMap A)^[k] x) := by
  have hgl : MemLp g 2 (torusHaar n) := Continuous.memLp_torusHaar g.continuous 2
  have hEq : ContinuousMap.toLp 2 (torusHaar n) ℂ g = MeasureTheory.MemLp.toLp g hgl := by
    refine MeasureTheory.Lp.ext ?_
    exact (ContinuousMap.coeFn_toLp (α := UnitAddTorus n) (𝕜 := ℂ) (E := ℂ) (μ := torusHaar n) (p := 2) g).trans
      (MeasureTheory.MemLp.coeFn_toLp hgl).symm
  rw [hEq]
  simp only [compOp, MeasureTheory.Lp.toLp_compMeasurePreserving]
  exact MeasureTheory.MemLp.coeFn_toLp _

lemma integral_comp_mul (A : Matrix n n ℤ) (hA : IsUnit A.det) (k : ℕ)
    (g : C(UnitAddTorus n, ℂ)) (v : Lp ℂ 2 (torusHaar n)) :
    ∫ x, g ((torusMap A)^[k] x) * v x ∂(torusHaar n) =
      integralMul (compOp A hA k (ContinuousMap.toLp 2 (torusHaar n) ℂ g)) v := by
  rw [integralMul_apply]
  have h : ∀ᵐ x ∂(torusHaar n), g ((torusMap A)^[k] x) * v x =
      compOp A hA k (ContinuousMap.toLp 2 (torusHaar n) ℂ g) x * v x := by
    filter_upwards [compOp_toLp_coeFn A hA k g] with x hx
    rw [hx]
  exact integral_congr_ae h

omit [DecidableEq n] in
/-- Der Term `toLp p` hat dasselbe Integral wie `p`. -/
lemma integral_toLp (p : C(UnitAddTorus n, ℂ)) :
    ∫ x, (ContinuousMap.toLp 2 (torusHaar n) ℂ p) x ∂(torusHaar n) = ∫ x, p x ∂(torusHaar n) :=
  MeasureTheory.integral_congr_ae
    (ContinuousMap.coeFn_toLp (α := UnitAddTorus n) (𝕜 := ℂ) (E := ℂ) (μ := torusHaar n) (p := 2) p)

/-- Die Paarung zweier trigonometrischer Polynome unter `compOp`. -/
lemma integral_comp_mul_cont (A : Matrix n n ℤ) (hA : IsUnit A.det) (k : ℕ) (p q : C(UnitAddTorus n, ℂ)) :
    ∫ x, p ((torusMap A)^[k] x) * q x ∂(torusHaar n) =
      integralMul (compOp A hA k (ContinuousMap.toLp 2 (torusHaar n) ℂ p))
        (ContinuousMap.toLp 2 (torusHaar n) ℂ q) := by
  rw [← integral_comp_mul A hA k p]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (α := UnitAddTorus n) (𝕜 := ℂ) (E := ℂ) (μ := torusHaar n) (p := 2) q] with x hx
  rw [hx]

/-! ### Zwei Abschätzungen -/

omit [DecidableEq n] in
/-- Erste Abschätzung: die Paarung hängt lipschitzstetig von beiden Argumenten ab; ein normerhaltender
Operator im linken Argument ändert daran nichts. -/
lemma norm_integralMul_sub_le {C : Lp ℂ 2 (torusHaar n) →+ Lp ℂ 2 (torusHaar n)}
    (hC : ∀ u, ‖C u‖ = ‖u‖) (Q v P R : Lp ℂ 2 (torusHaar n)) :
    ‖integralMul (C Q) v - integralMul (C P) R‖ ≤ ‖Q - P‖ * ‖v‖ + ‖P‖ * ‖v - R‖ := by
  have a1 : integralMul (C Q - C P) v + integralMul (C P) v = integralMul (C Q) v := by
    rw [← integralMul_add_left, sub_add_cancel]
  have a2 : integralMul (C P) (v - R) + integralMul (C P) R = integralMul (C P) v := by
    rw [← integralMul_add_right, sub_add_cancel]
  rw [show integralMul (C Q) v - integralMul (C P) R = integralMul (C Q - C P) v + integralMul (C P) (v - R) by
    linear_combination -(a1 + a2)]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_integralMul_le _ _).trans ?_
    rw [← map_sub, hC]
  · refine (norm_integralMul_le _ _).trans ?_
    rw [hC]

omit [DecidableEq n] in
/-- Zweite Abschätzung: das Produkt der Mittelwerte hängt lipschitzstetig von beiden Faktoren ab. -/
lemma norm_meanProduct_sub_le (Q v P R : Lp ℂ 2 (torusHaar n)) :
    ‖(∫ x, P x ∂(torusHaar n)) * (∫ x, R x ∂(torusHaar n)) -
      (∫ x, Q x ∂(torusHaar n)) * ∫ x, v x ∂(torusHaar n)‖ ≤ ‖P - Q‖ * ‖R‖ + ‖Q‖ * ‖R - v‖ := by
  rw [show (∫ x, P x ∂(torusHaar n)) * (∫ x, R x ∂(torusHaar n)) -
      (∫ x, Q x ∂(torusHaar n)) * ∫ x, v x ∂(torusHaar n) =
      (∫ x, P x ∂(torusHaar n) - ∫ x, Q x ∂(torusHaar n)) * (∫ x, R x ∂(torusHaar n)) +
        (∫ x, Q x ∂(torusHaar n)) * (∫ x, R x ∂(torusHaar n) - ∫ x, v x ∂(torusHaar n)) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [← integral_subLp P Q, norm_mul]
    exact mul_le_mul (norm_integral_le (P - Q)) (norm_integral_le R)
      (norm_nonneg (∫ x, R x ∂(torusHaar n))) (norm_nonneg (P - Q))
  · rw [← integral_subLp R v, norm_mul]
    exact mul_le_mul (norm_integral_le Q) (norm_integral_le (R - v))
      (norm_nonneg (∫ x, (R - v) x ∂(torusHaar n))) (norm_nonneg Q)

/-- Reelle Abschätzung: vier Fehlerterme, jeweils höchstens `δ` mal eine beschränkte Größe. -/
lemma four_errors_le {a b δ ε : ℝ} (hδ0 : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hδ1 : δ ≤ 1)
    (hδε : 4 * δ * (a + b + 1) ≤ ε) :
    (δ * b + (a + δ) * δ) + (δ * (b + δ) + a * δ) ≤ ε := by
  have h1 : δ * b ≤ δ * (a + b + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0
  have h2 : (a + δ) * δ ≤ (a + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
  have h3 : δ * (b + δ) ≤ δ * (b + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ0
  have h4 : a * δ ≤ (a + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0
  calc (δ * b + (a + δ) * δ) + (δ * (b + δ) + a * δ)
      ≤ (δ * (a + b + 1) + (a + 1) * δ) + (δ * (b + 1) + (a + 1) * δ) :=
        add_le_add (add_le_add h1 h2) (add_le_add h3 h4)
    _ = δ * (3 * a + 2 * b + 4) := by ring
    _ ≤ δ * (4 * a + 4 * b + 4) := mul_le_mul_of_nonneg_left (by linarith) hδ0
    _ = 4 * δ * (a + b + 1) := by ring
    _ ≤ ε := hδε

/-- **Hauptsatz (dichte Teilmengen).** Ist die Paarung auf einer dichten Teilmenge `D ⊂ L²` für große `k`
schon das Produkt der Mittelwerte, so auch für alle `L²`-Funktionen – sofern die Operatoren `𝒞 k`
die Norm erhalten. -/
theorem tendsto_integralMul_of_dense {n : Type*} [Fintype n]
    {𝒞 : ℕ → (Lp ℂ 2 (torusHaar n) →+ Lp ℂ 2 (torusHaar n))} (hC : ∀ k u, ‖𝒞 k u‖ = ‖u‖)
    (Q v : Lp ℂ 2 (torusHaar n)) (D : Set (Lp ℂ 2 (torusHaar n)))
    (hdicht : ∀ w : Lp ℂ 2 (torusHaar n), ∀ {ε}, 0 < ε → ∃ p ∈ D, ‖p - w‖ < ε)
    (hmisch : ∀ p ∈ D, ∀ r ∈ D, ∃ K : ℕ, ∀ k ≥ K,
      integralMul (𝒞 k p) r = (∫ x, p x ∂(torusHaar n)) * ∫ x, r x ∂(torusHaar n)) :
    Tendsto (fun k : ℕ => integralMul (𝒞 k Q) v) atTop
      (𝓝 ((∫ x, Q x ∂(torusHaar n)) * ∫ x, v x ∂(torusHaar n))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = min 1 (ε / (8 * (‖Q‖ + ‖v‖ + 1))) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]; exact lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ1 : δ ≤ 1 := by rw [hδ]; exact min_le_left _ _
  have hδε : 4 * δ * (‖Q‖ + ‖v‖ + 1) ≤ ε / 2 := by
    have hle : δ ≤ ε / (8 * (‖Q‖ + ‖v‖ + 1)) := by rw [hδ]; exact min_le_right _ _
    have hS : (8 : ℝ) * (‖Q‖ + ‖v‖ + 1) ≠ 0 := by positivity
    calc 4 * δ * (‖Q‖ + ‖v‖ + 1) ≤ 4 * (ε / (8 * (‖Q‖ + ‖v‖ + 1))) * (‖Q‖ + ‖v‖ + 1) := by gcongr
      _ = ε / 2 := by field_simp; norm_num
  obtain ⟨P, hP, hPd⟩ := hdicht Q hδ0
  obtain ⟨R, hR, hRd⟩ := hdicht v hδ0
  obtain ⟨K, hK⟩ := hmisch P hP R hR
  refine ⟨K, fun k hk => ?_⟩
  -- Schranken für die Näherungen
  have hPQ : ‖P - Q‖ ≤ δ := le_of_lt hPd
  have hRv : ‖R - v‖ ≤ δ := le_of_lt hRd
  have hQP : ‖Q - P‖ ≤ δ := (norm_sub_rev Q P).trans_le hPQ
  have hvR : ‖v - R‖ ≤ δ := (norm_sub_rev v R).trans_le hRv
  have hP : ‖P‖ ≤ ‖Q‖ + δ := by
    calc ‖P‖ = ‖Q + (P - Q)‖ := by rw [add_sub_cancel]
      _ ≤ ‖Q‖ + ‖P - Q‖ := norm_add_le _ _
      _ ≤ ‖Q‖ + δ := add_le_add le_rfl hPQ
  have hR : ‖R‖ ≤ ‖v‖ + δ := by
    calc ‖R‖ = ‖v + (R - v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v‖ + ‖R - v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + δ := add_le_add le_rfl hRv
  have b1 : ‖Q - P‖ * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right hQP (norm_nonneg _)
  have b2 : ‖P‖ * ‖v - R‖ ≤ (‖Q‖ + δ) * δ := mul_le_mul hP hvR (norm_nonneg _) (by positivity)
  have b3 : ‖P - Q‖ * ‖R‖ ≤ δ * (‖v‖ + δ) :=
    (mul_le_mul_of_nonneg_right hPQ (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left hR (le_of_lt hδ0))
  have b4 : ‖Q‖ * ‖R - v‖ ≤ ‖Q‖ * δ := mul_le_mul_of_nonneg_left hRv (norm_nonneg _)
  have total : ‖(integralMul (𝒞 k Q) v - integralMul (𝒞 k P) R) +
      ((∫ x, P x ∂(torusHaar n)) * (∫ x, R x ∂(torusHaar n)) -
        (∫ x, Q x ∂(torusHaar n)) * ∫ x, v x ∂(torusHaar n))‖ ≤
      (δ * ‖v‖ + (‖Q‖ + δ) * δ) + (δ * (‖v‖ + δ) + ‖Q‖ * δ) := by
    exact (norm_add_le _ _).trans (add_le_add ((norm_integralMul_sub_le (hC k) Q v P R).trans (add_le_add b1 b2))
      ((norm_meanProduct_sub_le Q v P R).trans (add_le_add b3 b4)))
  have hkey : integralMul (𝒞 k Q) v - (∫ x, Q x ∂(torusHaar n)) * ∫ x, v x ∂(torusHaar n) =
      (integralMul (𝒞 k Q) v - integralMul (𝒞 k P) R) +
      ((∫ x, P x ∂(torusHaar n)) * (∫ x, R x ∂(torusHaar n)) -
        (∫ x, Q x ∂(torusHaar n)) * ∫ x, v x ∂(torusHaar n)) := by
    rw [hK k hk]; ring
  rw [dist_eq_norm, hkey]
  exact lt_of_le_of_lt (total.trans (four_errors_le (le_of_lt hδ0) (norm_nonneg _) (norm_nonneg _) hδ1 hδε)) (by linarith)

/-- Die trigonometrischen Polynome als Teilmenge von `L²`. -/
noncomputable def trigPolyLp (n : Type*) [Fintype n] : Set (Lp ℂ 2 (torusHaar n)) :=
  (fun p : C(UnitAddTorus n, ℂ) => ContinuousMap.toLp 2 (torusHaar n) ℂ p) '' {p | p ∈ trigPoly n}

/-- **Hauptsatz.** Unter den Iterationen von `torusMap A` strebt die Korrelation einer stetigen Funktion
mit einer `L²`-Funktion gegen das Produkt der Mittelwerte. -/
theorem tendsto_integral_comp_mul {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (hA : IsUnit A.det) (h : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0)
    (G : C(UnitAddTorus n, ℂ)) (v : Lp ℂ 2 (torusHaar n)) :
    Tendsto (fun k : ℕ => ∫ x, G ((torusMap A)^[k] x) * v x ∂(torusHaar n)) atTop
      (𝓝 ((∫ x, G x ∂(torusHaar n)) * ∫ x, v x ∂(torusHaar n))) := by
  have hdicht : ∀ w : Lp ℂ 2 (torusHaar n), ∀ {ε}, 0 < ε → ∃ p ∈ trigPolyLp n, ‖p - w‖ < ε := by
    intro w ε hε
    obtain ⟨p, hp, hd⟩ := exists_trigPoly_approx w hε
    exact ⟨ContinuousMap.toLp 2 (torusHaar n) ℂ p, Set.mem_image_of_mem _ hp, hd⟩
  have hmisch : ∀ p ∈ trigPolyLp n, ∀ r ∈ trigPolyLp n, ∃ K : ℕ, ∀ k ≥ K,
      integralMul (compOp A hA k p) r = (∫ x, p x ∂(torusHaar n)) * ∫ x, r x ∂(torusHaar n) := by
    simp only [trigPolyLp, Set.mem_image, Set.mem_ofPred_eq]
    rintro p ⟨f, hf, rfl⟩ r ⟨g, hg, rfl⟩
    obtain ⟨K, hK⟩ := mixing_trigPoly A hA h hf hg
    refine ⟨K, fun k hk => ?_⟩
    rw [← integral_comp_mul_cont A hA k f g, hK k hk, integral_toLp f, integral_toLp g]
  have hstep : (fun k : ℕ => ∫ x, G ((torusMap A)^[k] x) * v x ∂(torusHaar n)) =
      fun k : ℕ => integralMul (compOp A hA k (ContinuousMap.toLp 2 (torusHaar n) ℂ G)) v :=
    funext fun k => integral_comp_mul A hA k G v
  rw [hstep, ← integral_toLp G]
  exact tendsto_integralMul_of_dense (𝒞 := fun k => compOp A hA k) (fun k u => compOp_norm A hA k u) _ v _
    hdicht hmisch

end L2Paarung

/-! ### Ergodizität über streng invariante Mengen -/

/-- Der Indikator einer konstanten Funktion unter einem Urbild. -/
lemma indicator_const_preimage {α : Type*} {M : Type*} [Zero M] (s : Set α) (f : α → α) (c : M) (x : α) :
    s.indicator (fun _ => c) (f x) = (f ⁻¹' s).indicator (fun _ => c) x := by
  by_cases h : f x ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_preimage.mpr h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun hx => h (Set.mem_preimage.mp hx))]

section Ergodizitaet

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Bei streng invarianter Menge `s` hängt das Integral `∫ (p ∘ T^k) · 1_s` nicht von `k` ab. -/
lemma integral_comp_mul_indicator (A : Matrix n n ℤ) (hA : IsUnit A.det) {s : Set (UnitAddTorus n)}
    (hsin : (torusMap A) ⁻¹' s = s) (p : C(UnitAddTorus n, ℂ)) (k : ℕ) :
    ∫ x, p ((torusMap A)^[k] x) * s.indicator (fun _ => (1 : ℂ)) x ∂(torusHaar n)
      = ∫ x, p x * s.indicator (fun _ => (1 : ℂ)) x ∂(torusHaar n) := by
  have hpre : (torusMap A)^[k] ⁻¹' s = s := by
    rw [Set.preimage_iterate_eq]
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ', Function.comp_apply, ih]
        exact hsin
  have hemb : MeasurableEmbedding ((torusMap A)^[k]) :=
    ((torusMap_continuous A).iterate k).measurableEmbedding ((torusMap_bijective A hA).injective.iterate k)
  have hg : (fun x => (fun y => p y * s.indicator (fun _ => (1 : ℂ)) y) ((torusMap A)^[k] x))
      = fun x => p ((torusMap A)^[k] x) * s.indicator (fun _ => (1 : ℂ)) x := by
    funext x
    show p ((torusMap A)^[k] x) * s.indicator (fun _ => (1 : ℂ)) ((torusMap A)^[k] x)
      = p ((torusMap A)^[k] x) * s.indicator (fun _ => (1 : ℂ)) x
    rw [indicator_const_preimage s ((torusMap A)^[k]) (1 : ℂ) x, hpre]
  calc ∫ x, p ((torusMap A)^[k] x) * s.indicator (fun _ => (1 : ℂ)) x ∂(torusHaar n)
      = ∫ x, (fun y => p y * s.indicator (fun _ => (1 : ℂ)) y) ((torusMap A)^[k] x) ∂(torusHaar n) := by rw [hg.symm]
    _ = ∫ y, p y * s.indicator (fun _ => (1 : ℂ)) y ∂(torusHaar n) :=
      ((torusMap_measurePreserving A hA).iterate k).integral_comp hemb
        (fun y => p y * s.indicator (fun _ => (1 : ℂ)) y)

/-- Grenzübergang: bei streng invarianter Menge ist `∫ p · 1_s` das Produkt der Mittelwerte
(für jede stetige Funktion `p`). -/
lemma integral_cont_indicator (A : Matrix n n ℤ) (hA : IsUnit A.det)
    (h : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0) {s : Set (UnitAddTorus n)} (hs : MeasurableSet s)
    (hsin : (torusMap A) ⁻¹' s = s) (p : C(UnitAddTorus n, ℂ)) :
    ∫ x, p x * s.indicator (fun _ => (1 : ℂ)) x ∂(torusHaar n)
      = (∫ x, p x ∂(torusHaar n)) * (((torusHaar n) s).toReal : ℂ) := by
  have hmem : MemLp (s.indicator fun _ => (1 : ℂ)) 2 (torusHaar n) :=
    MeasureTheory.MemLp.indicator (hs.nullMeasurableSet) (MeasureTheory.memLp_const 1)
  have hcoe : ∀ᵐ x ∂(torusHaar n),
      (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x = s.indicator (fun _ => (1 : ℂ)) x :=
    MeasureTheory.MemLp.coeFn_toLp hmem
  have hlim := tendsto_integral_comp_mul A hA h p (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)
  have hfun : (fun k : ℕ =>
      ∫ x, p ((torusMap A)^[k] x) * (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n))
      = fun _ : ℕ => ∫ x, p x * s.indicator (fun _ => (1 : ℂ)) x ∂(torusHaar n) := by
    funext k
    have e1 : ∫ x, p ((torusMap A)^[k] x) * (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)
        = ∫ x, p ((torusMap A)^[k] x) * s.indicator (fun _ => (1 : ℂ)) x ∂(torusHaar n) := by
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [hcoe] with x hx
      rw [hx]
    rw [e1, integral_comp_mul_indicator A hA hsin p k]
  have hIU : ∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)
      = ((torusHaar n) s).toReal := by
    rw [MeasureTheory.integral_congr_ae hcoe, MeasureTheory.integral_indicator_const 1 hs]
    simp [MeasureTheory.measureReal_def]
  rw [hfun, hIU] at hlim
  exact (tendsto_nhds_unique hlim tendsto_const_nhds).symm

/-- Das Integral des Indikators einer invarianten Menge genügt `μ(s) = μ(s)²`: Ergodizität. -/
lemma ergodic_of_integral_indicator (A : Matrix n n ℤ) (hA : IsUnit A.det)
    (h : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0) : Ergodic (torusMap A) (torusHaar n) := by
  refine Ergodic.of_preimage_eq (torusMap_measurePreserving A hA) ?_
  intro s hs hsin
  have hmem : MemLp (s.indicator fun _ => (1 : ℂ)) 2 (torusHaar n) :=
    MeasureTheory.MemLp.indicator (hs.nullMeasurableSet) (MeasureTheory.memLp_const 1)
  have hU : ∀ᵐ x ∂(torusHaar n),
      (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x = s.indicator (fun _ => (1 : ℂ)) x :=
    MeasureTheory.MemLp.coeFn_toLp hmem
  have hIU : ∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n) = ((torusHaar n) s).toReal := by
    rw [MeasureTheory.integral_congr_ae hU, MeasureTheory.integral_indicator_const 1 hs]
    simp [MeasureTheory.measureReal_def]
  have hJU : integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) = ((torusHaar n) s).toReal := by
    rw [integralMul_apply]
    calc ∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x * (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)
        = ∫ x, s.indicator (fun _ => (1 : ℂ)) x * s.indicator (fun _ => (1 : ℂ)) x ∂(torusHaar n) := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [hU] with x hx
          rw [hx]
      _ = ∫ x, s.indicator (fun _ => (1 : ℂ)) x ∂(torusHaar n) := by
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ s
          · simp only [Set.indicator_of_mem hx]
            exact mul_one _
          · simp only [Set.indicator_of_notMem hx]
            exact mul_zero _
      _ = ((torusHaar n) s).toReal := by
          rw [← MeasureTheory.integral_congr_ae hU]
          exact hIU
  -- Abschätzung durch trigonometrische Polynome
  have hsmall : ∀ ε : ℝ, 0 < ε →
      ‖integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) - (∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)) * ((((torusHaar n) s).toReal : ℂ))‖
        < ε * (‖(MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)‖ + ‖((((torusHaar n) s).toReal : ℂ))‖ + 1) := by
    intro ε hε
    obtain ⟨p, -, hd⟩ := exists_trigPoly_approx (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) hε
    have hPJ : integralMul (ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)
        = (∫ x, (ContinuousMap.toLp 2 (torusHaar n) ℂ p) x ∂(torusHaar n)) * ((((torusHaar n) s).toReal : ℂ)) := by
      rw [integralMul_apply, integral_toLp p]
      refine Eq.trans (MeasureTheory.integral_congr_ae ?_) (integral_cont_indicator A hA h hs hsin p)
      filter_upwards [hU, ContinuousMap.coeFn_toLp (α := UnitAddTorus n) (𝕜 := ℂ) (E := ℂ) (μ := torusHaar n) (p := 2) p] with x hx hx2
      rw [hx, hx2]
    have e1 : integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) - integralMul (ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)
        = integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem - ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) := by
      have hadd : integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem - ContinuousMap.toLp 2 (torusHaar n) ℂ p + ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)
          = integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem - ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) + integralMul (ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) :=
        integralMul_add_left _ _ _
      rw [sub_add_cancel] at hadd
      linear_combination hadd
    have hkey : integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) - (∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)) * ((((torusHaar n) s).toReal : ℂ))
        = integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem - ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)
          + ((∫ x, (ContinuousMap.toLp 2 (torusHaar n) ℂ p) x ∂(torusHaar n)) - ∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)) * ((((torusHaar n) s).toReal : ℂ)) := by
      linear_combination e1 + hPJ
    rw [hkey]
    calc ‖integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem - ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)
          + ((∫ x, (ContinuousMap.toLp 2 (torusHaar n) ℂ p) x ∂(torusHaar n)) - ∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)) * ((((torusHaar n) s).toReal : ℂ))‖
        ≤ ‖integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem - ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)‖
          + ‖((∫ x, (ContinuousMap.toLp 2 (torusHaar n) ℂ p) x ∂(torusHaar n)) - ∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)) * ((((torusHaar n) s).toReal : ℂ))‖ :=
          norm_add_le _ _
      _ ≤ ‖(MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) - ContinuousMap.toLp 2 (torusHaar n) ℂ p‖ * ‖(MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)‖ + ‖(ContinuousMap.toLp 2 (torusHaar n) ℂ p) - MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem‖ * ‖((((torusHaar n) s).toReal : ℂ))‖ :=
          add_le_add (norm_integralMul_le _ _)
            ((norm_mul _ _).trans_le (mul_le_mul_of_nonneg_right (norm_integral_sub_le (ContinuousMap.toLp 2 (torusHaar n) ℂ p) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)) (norm_nonneg _)))
      _ = ‖(ContinuousMap.toLp 2 (torusHaar n) ℂ p) - MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem‖ * (‖(MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)‖ + ‖((((torusHaar n) s).toReal : ℂ))‖) := by rw [norm_sub_rev]; ring
      _ ≤ ‖(ContinuousMap.toLp 2 (torusHaar n) ℂ p) - MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem‖ * (‖(MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)‖ + ‖((((torusHaar n) s).toReal : ℂ))‖ + 1) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < ε * (‖(MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)‖ + ‖((((torusHaar n) s).toReal : ℂ))‖ + 1) := mul_lt_mul_of_pos_right hd (by positivity)
  have hzero : integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) = (∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)) * ((((torusHaar n) s).toReal : ℂ)) := by
    by_contra hne
    have hX : 0 < ‖integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) - (∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)) * ((((torusHaar n) s).toReal : ℂ))‖ :=
      norm_sub_pos_iff.mpr hne
    have hS : 0 < ‖(MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)‖ + ‖((((torusHaar n) s).toReal : ℂ))‖ + 1 := by positivity
    have hs := hsmall (‖integralMul (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) - (∫ x, (MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem) x ∂(torusHaar n)) * ((((torusHaar n) s).toReal : ℂ))‖
        / (‖(MeasureTheory.MemLp.toLp (s.indicator fun _ => (1 : ℂ)) hmem)‖ + ‖((((torusHaar n) s).toReal : ℂ))‖ + 1)) (div_pos hX hS)
    rw [div_mul_cancel₀ _ (ne_of_gt hS)] at hs
    exact lt_irrefl _ hs
  -- μ(s) = μ(s)²
  rw [hJU, hIU] at hzero
  rw [← Complex.ofReal_mul] at hzero
  have hm2 : ((torusHaar n) s).toReal * ((torusHaar n) s).toReal = ((torusHaar n) s).toReal :=
    Complex.ofReal_inj.mp hzero.symm
  have hm01 : ((torusHaar n) s).toReal = 0 ∨ ((torusHaar n) s).toReal = 1 := by
    rcases eq_or_ne ((torusHaar n) s).toReal 0 with h0 | h0
    · exact Or.inl h0
    · refine Or.inr ?_
      have h3 : ((torusHaar n) s).toReal * (((torusHaar n) s).toReal - 1) = 0 := by linear_combination hm2
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h0)
  have hμ : (torusHaar n) s = 0 ∨ (torusHaar n) s = 1 := by
    rcases hm01 with h0 | h1
    · exact Or.inl ((ENNReal.toReal_eq_zero_iff _).mp h0 |>.resolve_right (measure_ne_top _ _))
    · exact Or.inr ((ENNReal.toReal_eq_one_iff _).mp h1)
  rw [Filter.eventuallyEmptyOrUniv_iff]
  rcases hμ with h0 | h1
  · exact Or.inr (MeasureTheory.measure_eq_zero_iff_ae_notMem.mp h0)
  · refine Or.inl ?_
    have hcomp : (torusHaar n) sᶜ = 0 := by
      rw [MeasureTheory.measure_compl hs (measure_ne_top _ _), h1, MeasureTheory.measure_univ]
      simp
    filter_upwards [MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hcomp] with x hx
    simpa [Set.mem_compl_iff, not_not] using hx

end Ergodizitaet

/-! ### Die konkreten Matrizen -/

section Matrizen

/-- Die Hypothese der Aussagen ist eine Aussage über `det (A^k − 1)`. -/
lemma det_transpose_pow_sub_one {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (k : ℕ) :
    ((A ^ k)ᵀ - 1).det = (A ^ k - 1).det := by
  rw [← Matrix.det_transpose, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_transpose]

lemma hyp_of_det {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (H : ∀ k : ℕ, 1 ≤ k → (A ^ k - 1).det ≠ 0) : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0 := by
  intro k hk
  rw [det_transpose_pow_sub_one]
  exact H k hk

/-- Potenzen konjugierter Matrizen. -/
lemma pow_conj {n : Type*} [Fintype n] [DecidableEq n] {U V M N : Matrix n n ℤ} (hUV : U * V = 1) (hVU : V * U = 1)
    (hM : M = U * N * V) (k : ℕ) : M ^ k = U * N ^ k * V := by
  induction k with
  | zero => simp [hUV]
  | succ k ih =>
      rw [pow_succ, ih, hM]
      have hstep : V * (U * N * V) = N * V := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hVU, Matrix.one_mul]
      calc (U * N ^ k * V) * (U * N * V) = U * N ^ k * (V * (U * N * V)) := by simp only [Matrix.mul_assoc]
        _ = U * N ^ k * (N * V) := by rw [hstep]
        _ = U * N ^ (k + 1) * V := by simp only [Matrix.mul_assoc, pow_succ]

/-- Die Determinantenbedingung ist invariant unter Konjugation. -/
lemma det_pow_sub_one_conj {n : Type*} [Fintype n] [DecidableEq n] {U V M N : Matrix n n ℤ}
    (hUV : U * V = 1) (hVU : V * U = 1) (hM : M = U * N * V) (k : ℕ) :
    (M ^ k - 1).det = (N ^ k - 1).det := by
  have h1 : M ^ k - 1 = U * (N ^ k - 1) * V := by
    rw [pow_conj hUV hVU hM k]
    calc U * N ^ k * V - 1 = U * N ^ k * V - U * V := by rw [hUV]
      _ = U * (N ^ k - 1) * V := by rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
  have hdet : U.det * V.det = 1 := by rw [← Matrix.det_mul, hUV, Matrix.det_one]
  rw [h1, Matrix.det_mul, Matrix.det_mul]
  calc U.det * (N ^ k - 1).det * V.det = (U.det * V.det) * (N ^ k - 1).det := by ring
    _ = (N ^ k - 1).det := by rw [hdet, one_mul]

/-- Die Einbettung ℤ → ℝ ist die Standard-Cast (definitorisch); für das Zerlegen von `algebraMap`-Termen. -/
lemma int_cast_real (m : ℤ) : (algebraMap ℤ ℝ) m = (m : ℝ) := rfl

/-- `det (F · B_H + d · 1) = (d² + d·F − F²)²` in ℝ (für `F ≠ 0`), aus dem charakteristischen Polynom. -/
lemma goldBH_det_smul_add (F d : ℝ) (hF : F ≠ 0) :
    (F • (goldBH.map (algebraMap ℤ ℝ)) + d • (1 : Matrix (Fin 4) (Fin 4) ℝ)).det
      = (d ^ 2 + d * F - F ^ 2) ^ 2 := by
  have hFx : (-F : ℝ) * (-d / F) = d := by field_simp
  have hEq : F • (goldBH.map (algebraMap ℤ ℝ)) + d • (1 : Matrix (Fin 4) (Fin 4) ℝ)
      = (-F) • ((-d / F) • (1 : Matrix (Fin 4) (Fin 4) ℝ) - goldBH.map (algebraMap ℤ ℝ)) := by
    rw [smul_sub, smul_smul, hFx]
    simp [add_comm]
  rw [hEq, Matrix.det_smul, Fintype.card_fin, goldBH_charpoly]
  have hFx2 : (-d / F) ^ 2 - (-d / F) - 1 = (d ^ 2 + d * F - F ^ 2) / F ^ 2 := by
    field_simp
    ring
  rw [hFx2]
  have hF4 : (-F : ℝ) ^ 4 = F ^ 4 := by ring
  rw [hF4]
  field_simp

/-- `det (B_H^(k+1) − 1)` über ℝ: `F_{k+1} · B_H + (F_k − 1) · 1`. -/
lemma goldBH_pow_sub_one_real (k : ℕ) :
    ((goldBH ^ (k + 1) - 1).map (algebraMap ℤ ℝ))
      = (Nat.fib (k + 1) : ℝ) • goldBH.map (algebraMap ℤ ℝ)
        + ((Nat.fib k : ℝ) - 1) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [aux_goldBH_pow_fib]
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul]
  simp only [int_cast_real, map_add, map_sub, map_mul, apply_ite, Int.cast_one, Int.cast_zero]
  push_cast
  split_ifs with h
  · ring
  · ring

/-- Der innere Faktor der Determinante von `F_{k+1} · B_H + (F_k − 1) · 1`:
Cassini und die Lucas-Zahlen geben `1 + (−1)^(k+1) − L_{k+1}`. -/
lemma goldBH_det_factor (k : ℕ) :
    ((Nat.fib k : ℝ) - 1) ^ 2 + ((Nat.fib k : ℝ) - 1) * (Nat.fib (k + 1) : ℝ) - (Nat.fib (k + 1) : ℝ) ^ 2
      = 1 + (-1 : ℝ) ^ (k + 1) - (lucas (k + 1) : ℝ) := by
  have hcas := fib_cassini_real k
  have hL : (lucas (k + 1) : ℝ) = (Nat.fib (k + 2) : ℝ) + (Nat.fib k : ℝ) := by
    exact_mod_cast (lucas_fib_pair k).1
  have hadd : (Nat.fib (k + 2) : ℝ) = (Nat.fib (k + 1) : ℝ) + (Nat.fib k : ℝ) := by
    rw [Nat.fib_add_two]
    push_cast
    ring
  linear_combination hcas + (1 - (Nat.fib k : ℝ)) * hadd + hL

lemma goldBH_pow_sub_one_det_ne_zero (k : ℕ) : (goldBH ^ (k + 1) - 1).det ≠ 0 := by
  intro h0
  have hF : (0 : ℝ) < (Nat.fib (k + 1) : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos k)
  have h2 := (algebraMap ℤ ℝ).map_det (goldBH ^ (k + 1) - 1)
  rw [RingHom.mapMatrix_apply, goldBH_pow_sub_one_real k, goldBH_det_smul_add _ _ (ne_of_gt hF),
    goldBH_det_factor, h0, map_zero] at h2
  have hz : 1 + (-1 : ℝ) ^ (k + 1) - (lucas (k + 1) : ℝ) = 0 := (pow_eq_zero_iff (two_ne_zero)).mp h2.symm
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [lucas] at hz
  · have hl : (2 : ℝ) < (lucas (k + 1) : ℝ) := by exact_mod_cast lucas_lt _ (by omega)
    have hs : (-1 : ℝ) ^ (k + 1) ≤ 1 := by
      calc (-1 : ℝ) ^ (k + 1) ≤ |(-1 : ℝ) ^ (k + 1)| := le_abs_self _
        _ = |-1| ^ (k + 1) := abs_pow _ _
        _ = 1 := by simp
    linarith

lemma goldBH_sq_pow (k : ℕ) : (goldBH * goldBH) ^ k = goldBH ^ (2 * k) := by
  rw [← pow_two, pow_mul]

lemma goldBH_hyp : ∀ k : ℕ, 1 ≤ k → ((goldBH ^ k)ᵀ - 1).det ≠ 0 := by
  intro k hk
  rw [det_transpose_pow_sub_one]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  exact goldBH_pow_sub_one_det_ne_zero k'

lemma goldBH_sq_hyp : ∀ k : ℕ, 1 ≤ k → (((goldBH * goldBH) ^ k)ᵀ - 1).det ≠ 0 := by
  intro k hk
  rw [det_transpose_pow_sub_one, goldBH_sq_pow k]
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  rw [h2k]
  exact goldBH_pow_sub_one_det_ne_zero _

lemma catM_pow_sub_one_int_det_ne_zero (k : ℕ) (hk : 1 ≤ k) : (catM ^ k - 1).det ≠ 0 := by
  intro h0
  have hmap : (catM ^ k - 1).map (algebraMap ℤ ℝ) = catMR ^ k - 1 := by
    have h1 : (algebraMap ℤ ℝ).mapMatrix (catM ^ k - 1) = (algebraMap ℤ ℝ).mapMatrix catM ^ k - 1 := by
      rw [map_sub, map_pow, map_one]
    rw [← RingHom.mapMatrix_apply, h1, RingHom.mapMatrix_apply, catMR]
  have h2 := (algebraMap ℤ ℝ).map_det (catM ^ k - 1)
  rw [RingHom.mapMatrix_apply, hmap, catM_pow_sub_one_det k hk, h0, map_zero] at h2
  have hl : (2 : ℝ) < (lucas (2 * k) : ℝ) := by exact_mod_cast lucas_lt _ (by omega)
  linarith

lemma catM_hyp : ∀ k : ℕ, 1 ≤ k → ((catM ^ k)ᵀ - 1).det ≠ 0 := hyp_of_det catM catM_pow_sub_one_int_det_ne_zero

lemma catM4_pow_sub_one_det_ne_zero (k : ℕ) (hk : 1 ≤ k) : (catM4 ^ k - 1).det ≠ 0 := by
  intro h0
  have hconj : (catM4 ^ k - 1).det = ((goldBH * goldBH) ^ k - 1).det :=
    det_pow_sub_one_conj conjUinv_mul conjU_mul_inv conjugation_catM.symm k
  rw [hconj] at h0
  exact goldBH_sq_hyp k hk (by rw [det_transpose_pow_sub_one]; exact h0)

lemma catM4_hyp : ∀ k : ℕ, 1 ≤ k → ((catM4 ^ k)ᵀ - 1).det ≠ 0 := hyp_of_det catM4 catM4_pow_sub_one_det_ne_zero

lemma isUnit_catM_det : IsUnit catM.det := by rw [catM_det]; exact isUnit_one

lemma isUnit_goldBH_det : IsUnit goldBH.det := by rw [goldBH_det]; exact isUnit_one

lemma isUnit_goldBH_sq_det : IsUnit (goldBH * goldBH).det := by
  rw [Matrix.det_mul, goldBH_det]; exact isUnit_one

lemma isUnit_catM4_det : IsUnit catM4.det := by
  have hd : (conjU * catM4 * conjUinv).det = catM4.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    calc conjU.det * catM4.det * conjUinv.det = (conjU.det * conjUinv.det) * catM4.det := by ring
      _ = catM4.det := by rw [← Matrix.det_mul, conjU_mul_inv, Matrix.det_one, one_mul]
  have h := isUnit_goldBH_sq_det
  rw [goldBH_sq_conjugated, hd] at h
  exact h

end Matrizen

theorem torusMap_ergodic {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (hA : IsUnit A.det)
    (h : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0) : Ergodic (torusMap A) (torusHaar n) := by
  exact ergodic_of_integral_indicator A hA h

theorem torusMap_mixing {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (hA : IsUnit A.det)
    (h : ∀ k : ℕ, 1 ≤ k → ((A ^ k)ᵀ - 1).det ≠ 0) (g h' : UnitAddTorus n → ℂ) (hg : Continuous g) (hh : Continuous h') :
    Tendsto (fun k : ℕ => ∫ x, g ((torusMap A)^[k] x) * h' x ∂(torusHaar n)) atTop
      (𝓝 ((∫ x, g x ∂(torusHaar n)) * (∫ x, h' x ∂(torusHaar n)))) := by
  have hv : MemLp h' 2 (torusHaar n) := Continuous.memLp_torusHaar hh 2
  have hH : (fun k : ℕ => ∫ x, g ((torusMap A)^[k] x) * h' x ∂(torusHaar n))
      = fun k : ℕ => ∫ x, (⟨g, hg⟩ : C(UnitAddTorus n, ℂ)) ((torusMap A)^[k] x)
          * (MeasureTheory.MemLp.toLp h' hv) x ∂(torusHaar n) := by
    funext k
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [MeasureTheory.MemLp.coeFn_toLp hv] with x hx
    rw [hx]
    rfl
  have hvI : (∫ x, h' x ∂(torusHaar n)) = ∫ x, (MeasureTheory.MemLp.toLp h' hv) x ∂(torusHaar n) :=
    MeasureTheory.integral_congr_ae (MeasureTheory.MemLp.coeFn_toLp hv).symm
  rw [hH, hvI]
  exact tendsto_integral_comp_mul A hA h ⟨g, hg⟩ (MeasureTheory.MemLp.toLp h' hv)

section ArnoldCatMap

/-- Die Arnold-Cat-Map ist ergodisch. -/
theorem catMap_ergodic : Ergodic (torusMap catM) (torusHaar (Fin 2)) := by
  exact torusMap_ergodic catM isUnit_catM_det catM_hyp

/-- Die Arnold-Cat-Map ist mischend. -/
theorem catMap_mixing (g h : UnitAddTorus (Fin 2) → ℂ) (hg : Continuous g) (hh : Continuous h) :
    Tendsto (fun k : ℕ => ∫ x, g ((torusMap catM)^[k] x) * h x ∂(torusHaar (Fin 2))) atTop
      (𝓝 ((∫ x, g x ∂(torusHaar (Fin 2))) * (∫ x, h x ∂(torusHaar (Fin 2))))) := by
  exact torusMap_mixing catM isUnit_catM_det catM_hyp g h hg hh

end ArnoldCatMap

section RelativePhaseTorus

theorem goldBH_ergodic : Ergodic (torusMap goldBH) (torusHaar (Fin 4)) := by
  exact torusMap_ergodic goldBH isUnit_goldBH_det goldBH_hyp

theorem goldBH_mixing (g h : UnitAddTorus (Fin 4) → ℂ) (hg : Continuous g) (hh : Continuous h) :
    Tendsto (fun k : ℕ => ∫ x, g ((torusMap goldBH)^[k] x) * h x ∂(torusHaar (Fin 4))) atTop
      (𝓝 ((∫ x, g x ∂(torusHaar (Fin 4))) * (∫ x, h x ∂(torusHaar (Fin 4))))) := by
  exact torusMap_mixing goldBH isUnit_goldBH_det goldBH_hyp g h hg hh

theorem goldBH_sq_ergodic : Ergodic (torusMap (goldBH * goldBH)) (torusHaar (Fin 4)) := by
  exact torusMap_ergodic (goldBH * goldBH) isUnit_goldBH_sq_det goldBH_sq_hyp

theorem goldBH_sq_mixing (g h : UnitAddTorus (Fin 4) → ℂ) (hg : Continuous g) (hh : Continuous h) :
    Tendsto (fun k : ℕ => ∫ x, g ((torusMap (goldBH * goldBH))^[k] x) * h x ∂(torusHaar (Fin 4))) atTop
      (𝓝 ((∫ x, g x ∂(torusHaar (Fin 4))) * (∫ x, h x ∂(torusHaar (Fin 4))))) := by
  exact torusMap_mixing (goldBH * goldBH) isUnit_goldBH_sq_det goldBH_sq_hyp g h hg hh

theorem catM4_ergodic : Ergodic (torusMap catM4) (torusHaar (Fin 4)) := by
  exact torusMap_ergodic catM4 isUnit_catM4_det catM4_hyp

theorem catM4_mixing (g h : UnitAddTorus (Fin 4) → ℂ) (hg : Continuous g) (hh : Continuous h) :
    Tendsto (fun k : ℕ => ∫ x, g ((torusMap catM4)^[k] x) * h x ∂(torusHaar (Fin 4))) atTop
      (𝓝 ((∫ x, g x ∂(torusHaar (Fin 4))) * (∫ x, h x ∂(torusHaar (Fin 4))))) := by
  exact torusMap_mixing catM4 isUnit_catM4_det catM4_hyp g h hg hh

end RelativePhaseTorus


end CarmenCore.V25
