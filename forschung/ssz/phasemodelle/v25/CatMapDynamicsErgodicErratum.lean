import Mathlib
import CatMapDynamics

/-!
# Erratum zu `CatMapDynamics`, Teil 2: die ursprünglichen Aussagen zu Ergodizität und Mischen sind falsch

Die am 18.12.2026 eingefrorenen Aussagen `torusMap_ergodic` und `torusMap_mixing` verlangten als Hypothese nur
`∀ k ≥ 1, (A^k)ᵀ ≠ 1`. Das genügt nicht. Gegenbeispiel ist die parabolische Matrix `P = [[1, 1], [0, 1]]`
(`parabolic`): `det P = 1`; `P^k = [[1, k], [0, 1]]` ist für kein `k ≥ 1` die Identität (`parabolic_pow`,
`parabolic_pow_transpose_ne_one`); aber `Pᵀ` lässt den Index `![0, 1]` fest, also ist der Charakter der zweiten
Koordinate `mFourier ![0, 1]` unter jeder Iterierten von `torusMap P` unverändert (`secondChar_iterate`).

* **Nicht ergodisch** (`not_ergodic_parabolic`): Wäre die Wirkung ergodisch, wäre dieser Charakter nach
  `Ergodic.ae_eq_const_of_ae_eq_comp₀` fast überall gleich einer Konstanten `c`. Sein Integral über das Haar-Maß
  ist aber `0` – ein nichttrivialer Charakter hat Mittelwert Null (`integral_fourier_ne_zero`,
  `integral_mFourier_ne_zero`) –, also `c = 0`, während `‖mFourier ![0, 1] x‖ = 1` für jedes `x` gilt
  (`secondChar_norm`).
* **Nicht mischend** (`not_mixing_parabolic`): Für `g = mFourier ![0, 1]` und `h' = mFourier ![0, -1]` ist die
  Korrelation `∫ g(Tᵏ x) h'(x) dx` für jedes `k` gleich `1` (`secondChar_dualChar`), das Produkt der Mittelwerte
  aber `0 · 0`.

`torusMap_ergodic_original_false` und `torusMap_mixing_original_false` widerlegen damit beide
ursprünglichen Aussagen. `CatMapErgodicity` enthält die Beweise für die korrigierte Hypothese
`det((A^k)ᵀ − I) ≠ 0` für alle `k ≥ 1` bei unimodularem `A`.

Änderungsprotokoll Nr. 29. HERMES CROSS AGENT AUDIT, 19.12.2026, ZCode (Orchestrator). -/

open Matrix Real MeasureTheory Set Filter
open scoped Topology

namespace CarmenCore.V25.CatMapDynamicsErgodicErratum

open CarmenCore.V25

/-- `0 < 1` als Instanz: das Haar-Maß `AddCircle.haarAddCircle` verlangt `Fact (0 < T)`. -/
local instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

/-- Parabolische Matrix `P = [[1, 1], [0, 1]]`: Determinante 1, keine Potenz die Identität. -/
def parabolic : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 0, 1]

theorem parabolic_pow (k : ℕ) : parabolic ^ (k + 1) = !![(1 : ℤ), (k + 1 : ℤ); 0, 1] := by
  induction k with
  | zero => simp [parabolic, pow_one]
  | succ k ih =>
      rw [pow_succ, ih]
      simp [parabolic, add_assoc]
      omega

theorem parabolic_det : parabolic.det = 1 := by decide

/-- Die Hypothese der ursprünglichen Aussagen ist für `P` erfüllt. -/
theorem parabolic_pow_transpose_ne_one (k : ℕ) (hk : 1 ≤ k) : (parabolic ^ k)ᵀ ≠ 1 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj, Nat.add_comm]
  intro h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℤ => M 1 0) h
  rw [Matrix.transpose_apply, parabolic_pow] at h10
  simp at h10
  omega

/-- Unter der Iterierten von `torusMap A` ist jeder Charakter mit `Aᵀ c = c` unverändert. -/
theorem mFourier_iterate_of_fixed {n : Type*} [Fintype n] (A : Matrix n n ℤ) {c : n → ℤ}
    (hc : (A ᵀ) *ᵥ c = c) (k : ℕ) (x : UnitAddTorus n) :
    UnitAddTorus.mFourier c ((torusMap A)^[k] x) = UnitAddTorus.mFourier c x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
      rw [Function.iterate_succ_apply', mFourier_torusMap, hc]
      exact ih x

/-- Charakter der zweiten Koordinate. -/
noncomputable def secondChar : C(UnitAddTorus (Fin 2), ℂ) := UnitAddTorus.mFourier ![0, 1]

/-- Das Konjugierte dazu. -/
noncomputable def dualChar : C(UnitAddTorus (Fin 2), ℂ) := UnitAddTorus.mFourier ![0, -1]

theorem secondChar_iterate (k : ℕ) (x : UnitAddTorus (Fin 2)) :
    secondChar ((torusMap parabolic)^[k] x) = secondChar x :=
  mFourier_iterate_of_fixed parabolic (c := ![0, 1]) (by decide) k x

theorem secondChar_dualChar (x : UnitAddTorus (Fin 2)) : secondChar x * dualChar x = 1 := by
  show UnitAddTorus.mFourier ![0, 1] x * UnitAddTorus.mFourier ![0, -1] x = 1
  rw [← UnitAddTorus.mFourier_add]
  have h : (![0, 1] : Fin 2 → ℤ) + ![0, -1] = 0 := by decide
  rw [h, UnitAddTorus.mFourier_zero]
  rfl

theorem secondChar_norm (x : UnitAddTorus (Fin 2)) : ‖secondChar x‖ = 1 := by
  simp [secondChar, UnitAddTorus.mFourier, fourier_apply]

theorem integral_fourier_ne_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ x : UnitAddCircle, fourier m x ∂AddCircle.haarAddCircle = 0 :=
  integral_eq_zero_of_add_right_eq_neg (μ := AddCircle.haarAddCircle) (g := ((1 : ℝ) / 2 / m : ℝ))
    (fun x => fourier_add_half_inv_index hm zero_lt_one x)

theorem integral_mFourier_ne_zero {n : Type*} [Fintype n] {k : n → ℤ} (hk : k ≠ 0) :
    ∫ x : UnitAddTorus n, UnitAddTorus.mFourier k x ∂(torusHaar n) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusHaar,
    integral_fintype_prod_eq_prod (μ := fun _ : n => AddCircle.haarAddCircle)
      (fun i (x : UnitAddCircle) => fourier (k i) x)]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (integral_fourier_ne_zero hi)

theorem integral_secondChar : ∫ x, secondChar x ∂(torusHaar (Fin 2)) = 0 :=
  integral_mFourier_ne_zero (by decide)

theorem integral_dualChar : ∫ x, dualChar x ∂(torusHaar (Fin 2)) = 0 :=
  integral_mFourier_ne_zero (by decide)

/-- Die Wirkung von `P` auf dem Zweiertorus ist nicht ergodisch. -/
theorem not_ergodic_parabolic : ¬ Ergodic (torusMap parabolic) (torusHaar (Fin 2)) := by
  intro h
  have instprob : IsProbabilityMeasure (torusHaar (Fin 2)) := torusHaar_isProbabilityMeasure _
  obtain ⟨c, hc⟩ := h.ae_eq_const_of_ae_eq_comp₀ (g := secondChar)
    secondChar.continuous.measurable.nullMeasurable
    (Filter.Eventually.of_forall fun x => secondChar_iterate 1 x)
  have hint : (0 : ℂ) = c := by
    rw [← integral_secondChar, integral_congr_ae hc]
    simp
  have hn := Filter.Eventually.mono hc fun x hx => congrArg norm hx
  have hnorm : (1 : ℝ) = ‖c‖ := by
    have h1 : ∫ x, ‖secondChar x‖ ∂(torusHaar (Fin 2)) = ∫ x : UnitAddTorus (Fin 2), ‖c‖ ∂(torusHaar (Fin 2)) :=
      integral_congr_ae hn
    have h2 : ∫ x, ‖secondChar x‖ ∂(torusHaar (Fin 2)) = 1 := by simp [secondChar_norm]
    simpa using h2.symm.trans h1
  rw [← hint] at hnorm
  norm_num at hnorm

/-- Die Wirkung von `P` auf dem Zweiertorus mischt nicht. -/
theorem not_mixing_parabolic :
    ¬ Tendsto (fun k : ℕ => ∫ x : UnitAddTorus (Fin 2),
        secondChar ((torusMap parabolic)^[k] x) * dualChar x ∂(torusHaar (Fin 2))) atTop
      (𝓝 ((∫ x, secondChar x ∂(torusHaar (Fin 2))) * (∫ x, dualChar x ∂(torusHaar (Fin 2))))) := by
  have instprob : IsProbabilityMeasure (torusHaar (Fin 2)) := torusHaar_isProbabilityMeasure _
  have h1 : (fun k : ℕ => ∫ x : UnitAddTorus (Fin 2),
      secondChar ((torusMap parabolic)^[k] x) * dualChar x ∂(torusHaar (Fin 2))) = fun _ : ℕ => (1 : ℂ) := by
    funext k
    simp only [secondChar_iterate k, secondChar_dualChar]
    simp
  rw [h1, integral_secondChar, integral_dualChar]
  intro h
  have h2 := tendsto_const_nhds_iff.mp h
  norm_num at h2

universe u

/-- A nonzero Fourier character has norm one. -/
theorem mFourier_norm {n : Type*} [Fintype n] (c : n → ℤ) (x : UnitAddTorus n) :
    ‖UnitAddTorus.mFourier c x‖ = 1 := by
  simp [UnitAddTorus.mFourier, fourier_apply]

/-- A character fixed by the transpose is invariant under every iterate. -/
theorem not_ergodic_of_fixed_character {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) {c : n → ℤ} (hc : (A ᵀ) *ᵥ c = c) (hc0 : c ≠ 0) :
    ¬ Ergodic (torusMap A) (torusHaar n) := by
  let g : C(UnitAddTorus n, ℂ) := UnitAddTorus.mFourier c
  have hg : ∀ k : ℕ, ∀ x : UnitAddTorus n, g ((torusMap A)^[k] x) = g x :=
    mFourier_iterate_of_fixed A hc
  have hzero : ∫ x, g x ∂(torusHaar n) = 0 := integral_mFourier_ne_zero hc0
  have hnorm : ∀ x : UnitAddTorus n, ‖g x‖ = 1 := mFourier_norm c
  intro h
  have instprob : IsProbabilityMeasure (torusHaar n) := torusHaar_isProbabilityMeasure _
  obtain ⟨c₀, hc₀⟩ := h.ae_eq_const_of_ae_eq_comp₀ (g := g)
    g.continuous.measurable.nullMeasurable (Filter.Eventually.of_forall fun x => hg 1 x)
  have hint : (0 : ℂ) = c₀ := by
    rw [← hzero, integral_congr_ae hc₀]
    simp
  have hn := Filter.Eventually.mono hc₀ fun x hx => congrArg norm hx
  have hnorm' : (1 : ℝ) = ‖c₀‖ := by
    have h1 : ∫ x, ‖g x‖ ∂(torusHaar n) = ∫ _x : UnitAddTorus n, ‖c₀‖ ∂(torusHaar n) :=
      integral_congr_ae hn
    have h2 : ∫ x, ‖g x‖ ∂(torusHaar n) = 1 := by simp [hnorm]
    simpa using h2.symm.trans h1
  rw [← hint] at hnorm'
  norm_num at hnorm'

/-- A fixed character and its negative give a non-mixing correlation. -/
theorem not_mixing_of_fixed_character {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℤ) {c : n → ℤ} (hc : (A ᵀ) *ᵥ c = c) (hc0 : c ≠ 0) :
    ¬ Tendsto (fun k : ℕ => ∫ x : UnitAddTorus n,
        UnitAddTorus.mFourier c ((torusMap A)^[k] x) * UnitAddTorus.mFourier (-c) x ∂(torusHaar n)) atTop
      (𝓝 ((∫ x, UnitAddTorus.mFourier c x ∂(torusHaar n)) *
          (∫ x, UnitAddTorus.mFourier (-c) x ∂(torusHaar n)))) := by
  have hzero : ∫ x, UnitAddTorus.mFourier c x ∂(torusHaar n) = 0 := integral_mFourier_ne_zero hc0
  have hzero_neg : ∫ x, UnitAddTorus.mFourier (-c) x ∂(torusHaar n) = 0 :=
    integral_mFourier_ne_zero (neg_ne_zero.mpr hc0)
  have hcorr : (fun k : ℕ => ∫ x : UnitAddTorus n,
      UnitAddTorus.mFourier c ((torusMap A)^[k] x) * UnitAddTorus.mFourier (-c) x ∂(torusHaar n)) =
      fun _ : ℕ => (1 : ℂ) := by
    funext k
    simp only [mFourier_iterate_of_fixed A hc k, ← UnitAddTorus.mFourier_add]
    have hz : c + -c = 0 := by simp
    rw [hz, UnitAddTorus.mFourier_zero]
    change (∫ _x : UnitAddTorus n, (1 : ℂ) ∂(torusHaar n)) = 1
    have hprob : IsProbabilityMeasure (torusHaar n) := torusHaar_isProbabilityMeasure _
    rw [integral_const, MeasureTheory.measureReal_def, hprob.measure_univ]
    norm_num
  rw [hcorr, hzero, hzero_neg]
  intro h
  have h2 := tendsto_const_nhds_iff.mp h
  norm_num at h2

/-- The parabolic matrix lifted to the universe of the theorem. -/
noncomputable def P : Matrix (ULift.{u} (Fin 2)) (ULift.{u} (Fin 2)) ℤ :=
  (Matrix.reindexRingEquiv ℤ (Equiv.ulift.{u,0}).symm) parabolic

/-- The second coordinate as a character index in the same universe. -/
def c : ULift.{u} (Fin 2) → ℤ := fun i => if i.down = 1 then 1 else 0

theorem P_det : P.det = 1 := by
  decide

theorem c_ne_zero : c ≠ 0 := by
  intro h
  have h1 := congrFun h (ULift.up 1)
  simp [c] at h1

theorem P_transpose_fixed : (P ᵀ) *ᵥ c = c := by
  decide

theorem P_pow (k : ℕ) :
    P ^ (k + 1) = (Matrix.reindexRingEquiv ℤ (Equiv.ulift.{u,0}).symm) (parabolic ^ (k + 1)) := by
  simpa [P] using (map_pow (Matrix.reindexRingEquiv ℤ (Equiv.ulift.{u,0}).symm) parabolic (k + 1)).symm

theorem P_pow_transpose_ne_one (k : ℕ) (hk : 1 ≤ k) : (P ^ k)ᵀ ≠ 1 := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk
  rw [hj, Nat.add_comm, P_pow, parabolic_pow]
  intro h
  have hp := congrFun (congrFun h (ULift.up 1)) (ULift.up 0)
  simp [Matrix.reindexRingEquiv, Matrix.reindex_apply] at hp
  omega

theorem not_ergodic_parabolicU : ¬ Ergodic (torusMap P) (torusHaar (ULift.{u} (Fin 2))) :=
  not_ergodic_of_fixed_character P P_transpose_fixed c_ne_zero

theorem not_mixing_parabolicU :
    ¬ Tendsto (fun k : ℕ => ∫ x : UnitAddTorus (ULift.{u} (Fin 2)),
        UnitAddTorus.mFourier c ((torusMap P)^[k] x) * UnitAddTorus.mFourier (-c) x
          ∂(torusHaar (ULift.{u} (Fin 2)))) atTop
      (𝓝 ((∫ x, UnitAddTorus.mFourier c x ∂(torusHaar (ULift.{u} (Fin 2)))) *
          (∫ x, UnitAddTorus.mFourier (-c) x ∂(torusHaar (ULift.{u} (Fin 2)))))) :=
  not_mixing_of_fixed_character P P_transpose_fixed c_ne_zero

/-- Die am 18.12.2026 eingefrorene Aussage `torusMap_ergodic` ist in jedem Universum falsch. -/
theorem torusMap_ergodic_original_false :
    ¬ ∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (_hA : IsUnit A.det)
      (_h : ∀ k : ℕ, 1 ≤ k → (A ^ k)ᵀ ≠ 1), Ergodic (torusMap A) (torusHaar n) := by
  intro h
  exact not_ergodic_parabolicU
    (h (n := ULift (Fin 2)) P (by rw [P_det]; exact isUnit_one) P_pow_transpose_ne_one)

/-- Die am 18.12.2026 eingefrorene Aussage `torusMap_mixing` ist in jedem Universum falsch. -/
theorem torusMap_mixing_original_false :
    ¬ ∀ {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (_hA : IsUnit A.det)
      (_h : ∀ k : ℕ, 1 ≤ k → (A ^ k)ᵀ ≠ 1) (g h' : UnitAddTorus n → ℂ) (_hg : Continuous g) (_hh : Continuous h'),
      Tendsto (fun k : ℕ => ∫ x, g ((torusMap A)^[k] x) * h' x ∂(torusHaar n)) atTop
        (𝓝 ((∫ x, g x ∂(torusHaar n)) * (∫ x, h' x ∂(torusHaar n)))) := by
  intro h
  exact not_mixing_parabolicU
    (h (n := ULift (Fin 2)) P (by rw [P_det]; exact isUnit_one) P_pow_transpose_ne_one
      (fun x => UnitAddTorus.mFourier c x) (fun x => UnitAddTorus.mFourier (-c) x)
      (UnitAddTorus.mFourier c).continuous (UnitAddTorus.mFourier (-c)).continuous)

end CarmenCore.V25.CatMapDynamicsErgodicErratum
