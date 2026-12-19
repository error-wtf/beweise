import FivePhaseTorusConjugacy

/-!
# Torusdynamik (Teil 4): Haar-Maß, Gruppenwirkung, Maßerhaltung, Fourier-Transport; Ergodizität und Mischung offen

Stand 19.12.2026 (Änderungsprotokoll Nr. 15). Dieses Modul enthält die *bewiesenen* Teile der Torusdynamik:
`torusHaar n` ist ein additives Haar-Maß (Wahrscheinlichkeitsmaß); `torusMap A` ist ein Gruppenhomomorphismus,
stetig, für einheitliche Determinante bijektiv und maßerhaltend; Charaktere werden durch die Transponierte
transportiert (`mFourier_torusMap`). Dazu die Maßerhaltung für `catM`, `B_H`, `B_H²` und `M ⊕ M`, die
Iterierten-Konjugation `(B_H²)ᵏ U = U (M ⊕ M)ᵏ`, die Fibonacci-Potenzen von `B_H` und die Lyapunov-Exponenten.

**Offen und nicht bewiesen** (eigener Tor `OFFEN_CatMapDynamics.lean`): die Ergodizität und das Mischen der
Torusdynamik (`torusMap_ergodic`, `torusMap_mixing` und die acht Spezialisierungen) – der Fourier–Parseval-Beweis
ist nicht formalisiert. Drei Aussagen des ursprünglichen Skeletts waren falsch und stehen hier korrigiert
(`torusMap_ergodic`, `torusMap_mixing`: die Hypothese `∀ k ≥ 1, (A^k)ᵀ ≠ 1` genügt nicht, gefordert ist
`((A ^ k)ᵀ - 1).det ≠ 0`; `torus_iterate_conjugacy`: Kompositionsrichtung; Widerlegung in `CatMapDynamicsErratum`).
Kontinuierlicher Torus und diskretes Gitter sind zu unterscheiden: auf dem kontinuierlichen Torus gibt es
keine Wiederkehr nach endlich vielen Schritten (`catMR_pow_ne_one`).

Agent C5: Grundgerüst und sieben Beweise. Orchestrator: Korrektur der zwei unvollendeten Beweise, acht weitere
Beweise, Zerlegung in bewiesenen Teil und offenes Tor. HERMES CROSS AGENT AUDIT, 19.12.2026. -/

open Matrix Real MeasureTheory Set Filter
open MeasureTheory.Measure
open scoped goldenRatio
open scoped Topology
open scoped ENNReal

namespace CarmenCore.V25

/-- Haar-Maß auf dem `n`-dimensionalen Einheitstorus: Produkt der Kreis-Haar-Maße. -/
noncomputable def torusHaar (n : Type*) [Fintype n] : Measure (UnitAddTorus n) :=
  Measure.pi (fun _ => AddCircle.haarAddCircle)

/-- Wirkung einer ganzzahligen Matrix auf den Torus. -/
def torusMap {n : Type*} [Fintype n] (A : Matrix n n ℤ) : UnitAddTorus n → UnitAddTorus n := intAction A

theorem torusHaar_isAddHaarMeasure (n : Type*) [Fintype n] : Measure.IsAddHaarMeasure (torusHaar n) := by
  have hprob : IsProbabilityMeasure (torusHaar n) := by
    refine ⟨?_⟩
    rw [show torusHaar n = Measure.pi (fun _ : n => AddCircle.haarAddCircle) from rfl]
    simp [measure_univ]
  refine { lt_top_of_isCompact := fun K _hK => ?_, map_add_left_eq_self := fun a => ?_, open_pos := ?_ }
  · exact lt_of_le_of_lt (measure_mono (subset_univ K)) (measure_lt_top _ _)
  · show Measure.map (fun x => a + x) (torusHaar n) = torusHaar n
    have hmeas : ∀ i : n, Measurable (fun x : UnitAddCircle => a i + x) :=
      fun i => measurable_const.add measurable_id
    have hfin : ∀ i : n, SigmaFinite
        (Measure.map (fun x : UnitAddCircle => a i + x) AddCircle.haarAddCircle) := by
      intro i
      have hfinmeas : IsFiniteMeasure
          (Measure.map (fun x : UnitAddCircle => a i + x) AddCircle.haarAddCircle) := by
        refine ⟨?_⟩
        rw [Measure.map_apply (hmeas i) MeasurableSet.univ, Set.preimage_univ, measure_univ]
        exact ENNReal.one_lt_top
      exact hfinmeas.toSigmaFinite
    rw [show torusHaar n = Measure.pi (fun _ : n => AddCircle.haarAddCircle) from rfl]
    show Measure.map (fun x i => a i + x i)
        (Measure.pi fun _ : n => AddCircle.haarAddCircle) = _
    rw [Measure.pi_map_pi (f := fun (i : n) (x : UnitAddCircle) => a i + x)
        (by intro i; exact (hmeas i).aemeasurable)]
    rw [show (fun i : n => Measure.map (fun x : UnitAddCircle => a i + x) AddCircle.haarAddCircle)
          = fun _ : n => AddCircle.haarAddCircle
        from funext fun i => IsAddLeftInvariant.map_add_left_eq_self (a i)]
  · exact fun U hU hne =>
      (Measure.pi.isOpenPosMeasure
        (μ := fun _ : n => (AddCircle.haarAddCircle (T := (1 : ℝ))))).open_pos U hU hne

theorem torusHaar_isProbabilityMeasure (n : Type*) [Fintype n] : IsProbabilityMeasure (torusHaar n) := by
  refine ⟨?_⟩
  rw [show torusHaar n = Measure.pi (fun _ : n => AddCircle.haarAddCircle) from rfl]
  simp [measure_univ]

attribute [local instance] torusHaar_isAddHaarMeasure torusHaar_isProbabilityMeasure

theorem torusMap_add {n : Type*} [Fintype n] (A : Matrix n n ℤ) (x y : UnitAddTorus n) :
    torusMap A (x + y) = torusMap A x + torusMap A y := by
  funext i
  show (∑ j, A i j • ((x + y) j)) = ((∑ j, A i j • x j) + (∑ j, A i j • y j))
  simp only [smul_add, Finset.sum_add_distrib, Pi.add_apply]

theorem torusMap_continuous {n : Type*} [Fintype n] (A : Matrix n n ℤ) : Continuous (torusMap A) := by
  show Continuous (intAction A)
  exact continuous_pi fun i => continuous_finsetSum _
    (fun j _ => (continuous_zsmul (A i j)).comp (continuous_apply j))

/-- Ganzzahlige, determinanteins Matrix wirkt bijektiv (die Inverse ist wieder ganzzahlig). -/
theorem torusMap_bijective {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ) (hA : IsUnit A.det) :
    Function.Bijective (torusMap A) := by
  constructor
  · intro x y hxy
    have h : intAction (A⁻¹) (intAction A x) = intAction (A⁻¹) (intAction A y) :=
      congrArg (torusMap (A⁻¹)) hxy
    rw [← intAction_mul, Matrix.nonsing_inv_mul A hA, intAction_one,
      ← intAction_mul, Matrix.nonsing_inv_mul A hA, intAction_one] at h
    exact h
  · intro y
    refine ⟨torusMap (A⁻¹) y, ?_⟩
    show intAction A (intAction (A⁻¹) y) = y
    rw [← intAction_mul, Matrix.mul_nonsing_inv A hA, intAction_one]

/-- Haar-Maßerhaltung: flächenerhaltender Torusautomorphismus. -/
theorem torusMap_measurePreserving {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℤ)
    (hA : IsUnit A.det) : MeasurePreserving (torusMap A) (torusHaar n) (torusHaar n) := by
  constructor
  · exact torusMap_continuous A |>.measurable
  · -- das Bildmaß ist translationsinvariant und daher (Haar-Eindeutigkeit) das Haar-Maß selbst
    have hrel : ∀ y : UnitAddTorus n, torusMap A (torusMap (A⁻¹) y) = y := by
      intro y
      show intAction A (intAction (A⁻¹) y) = y
      rw [← intAction_mul, Matrix.mul_nonsing_inv A hA, intAction_one]
    have hmeasAdd : ∀ a : UnitAddTorus n, Measurable (fun x => a + x) := fun a =>
      measurable_const.add measurable_id
    have hmeasT : Measurable (torusMap A) := torusMap_continuous A |>.measurable
    have hleft : ∀ a : UnitAddTorus n,
        Measure.map (fun x => a + x) (Measure.map (torusMap A) (torusHaar n))
          = Measure.map (torusMap A) (torusHaar n) := by
      intro a
      calc Measure.map (fun x => a + x) (Measure.map (torusMap A) (torusHaar n))
          = Measure.map ((fun x => a + x) ∘ torusMap A) (torusHaar n) := by
            rw [Measure.map_map (hmeasAdd a) hmeasT]
        _ = Measure.map ((torusMap A) ∘ (fun x => torusMap (A⁻¹) a + x)) (torusHaar n) := by
            refine Measure.map_congr (Eventually.of_forall (fun x => ?_))
            rw [Function.comp_apply, Function.comp_apply, torusMap_add, hrel a]
        _ = Measure.map (torusMap A)
              (Measure.map (fun x => torusMap (A⁻¹) a + x) (torusHaar n)) := by
            rw [← Measure.map_map hmeasT (hmeasAdd (torusMap (A⁻¹) a))]
        _ = Measure.map (torusMap A) (torusHaar n) := by
            rw [IsAddLeftInvariant.map_add_left_eq_self (torusMap (A⁻¹) a)]
    have hleftI : IsAddLeftInvariant (Measure.map (torusMap A) (torusHaar n)) := ⟨hleft⟩
    have hfinI : IsFiniteMeasureOnCompacts (Measure.map (torusMap A) (torusHaar n)) := by
      refine ⟨fun K _hK => ?_⟩
      rw [Measure.map_apply (torusMap_continuous A |>.measurable) _hK.isClosed.measurableSet]
      exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)
    have heq := Measure.isAddInvariant_eq_smul_of_compactSpace
      (μ' := Measure.map (torusMap A) (torusHaar n)) (μ := torusHaar n)
    have hc1 : Measure.addHaarScalarFactor (Measure.map (torusMap A) (torusHaar n)) (torusHaar n) = 1 := by
      have h := congrArg (fun ν : Measure (UnitAddTorus n) => ν univ) heq
      rw [Measure.smul_apply, measure_univ, measure_univ] at h
      have hsmul : ∀ c : ℝ≥0∞, c • (1 : ℝ≥0∞) = c := fun c => by
        rw [smul_eq_mul, mul_one]
      exact_mod_cast (hsmul _).symm.trans h.symm
    rw [heq, hc1, one_smul]

/-- Summe auf dem Kreis wird zum Produkt der `toCircle`-Werte. -/
private lemma toCircle_sum {d : Type*} [Fintype d] (w : d → UnitAddCircle) :
    AddCircle.toCircle (∑ j, w j) = ∏ j, AddCircle.toCircle (w j) := by
  classical
  have key : ∀ (s : Finset d), AddCircle.toCircle (∑ j ∈ s, w j) = ∏ j ∈ s, AddCircle.toCircle (w j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddCircle.toCircle_add, ih]
  simpa using key Finset.univ

/-- `fourier m` eines ganzzahligen Koordinatensummenvektors wird zum Produkt. -/
private lemma fourier_sum_smul_coord {d : Type*} [Fintype d] (m : ℤ) (c : d → ℤ) (y : d → UnitAddCircle) :
    fourier m (∑ j, c j • y j) = ∏ j, fourier (m * c j) (y j) := by
  rw [fourier_apply, Finset.smul_sum]
  simp only [smul_smul, toCircle_sum]
  have hprod := map_prod (Submonoid.subtype (Submonoid.unitSphere ℂ))
    (fun j => ((m * c j) • y j).toCircle) Finset.univ
  refine Eq.trans hprod (Finset.prod_congr rfl fun j _ => rfl)

/-- Charakter eines Index-Summenvektors wird zum Produkt. -/
private lemma fourier_sum_index {d : Type*} [Fintype d] (m : d → ℤ) (z : UnitAddCircle) :
    fourier (∑ i, m i) z = ∏ i, fourier (m i) z := by
  classical
  have key : ∀ (s : Finset d), fourier (∑ i ∈ s, m i) z = ∏ i ∈ s, fourier (m i) z := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, fourier_add, ih]
  simpa using key Finset.univ

/-- Fourier-Lemma: Charaktere werden durch die Transponierte transportiert:
`fourier n (A x) = fourier (Aᵀ n) x`. -/
theorem mFourier_torusMap {n : Type*} [Fintype n] (A : Matrix n n ℤ) (k : n → ℤ) (x : UnitAddTorus n) :
    UnitAddTorus.mFourier k (torusMap A x) = UnitAddTorus.mFourier ((A ᵀ) *ᵥ k) x := by
  have heq : ∀ j : n, ((A ᵀ) *ᵥ k) j = ∑ i, k i * A i j := by
    intro j
    rw [Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (A i j) (k i)
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusMap, intAction]
  rw [Finset.prod_congr rfl fun i _ => fourier_sum_smul_coord (k i) (fun j => A i j) x]
  rw [Finset.prod_comm]
  rw [Finset.prod_congr rfl fun j _ => (fourier_sum_index (fun i => k i * A i j) (x j)).symm]
  rw [Finset.prod_congr rfl (fun j _ => by rw [← heq j])]

/-- Einträge der Potenzen von `catM`: für `k ≥ 1` alle mindestens `1`, links oben mindestens `2`. -/
private theorem catM_pow_entries (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b c d : ℤ, (catM ^ k) 0 0 = a ∧ (catM ^ k) 0 1 = b ∧ (catM ^ k) 1 0 = c ∧ (catM ^ k) 1 1 = d
      ∧ 2 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧ 1 ≤ d := by
  have hcat : catM 0 0 = 2 ∧ catM 0 1 = 1 ∧ catM 1 0 = 1 ∧ catM 1 1 = 1 := by decide
  obtain ⟨e0, e1, e2, e3⟩ := hcat
  have hmul : ∀ (m : ℕ) (i j : Fin 2),
      (catM ^ (m + 1)) i j = (catM ^ m) i 0 * catM 0 j + (catM ^ m) i 1 * catM 1 j := by
    intro m i j
    rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
  induction k, hk using Nat.le_induction with
  | base =>
    exact ⟨2, 1, 1, 1, by rw [pow_one]; exact e0, by rw [pow_one]; exact e1, by rw [pow_one]; exact e2,
      by rw [pow_one]; exact e3, by decide, by decide, by decide, by decide⟩
  | succ k _hk ih =>
    obtain ⟨a, b, c, d, e00, e01, e10, e11, ha, hb, hc, hd⟩ := ih
    refine ⟨2 * a + b, a + b, 2 * c + d, c + d, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hmul, e00, e01, e0, e2]; omega
    · rw [hmul, e00, e01, e1, e3]; omega
    · rw [hmul, e10, e11, e0, e2]; omega
    · rw [hmul, e10, e11, e1, e3]; omega
    · omega
    · omega
    · omega
    · omega

theorem catM_transpose_pow_ne_one (k : ℕ) (hk : 1 ≤ k) : (catM ^ k)ᵀ ≠ 1 := by
  intro h
  obtain ⟨a, b, c, d, e00, -, -, -, ha, -, -, -⟩ := catM_pow_entries k hk
  have h' : catM ^ k = 1 := by simpa using congrArg Matrix.transpose h
  rw [h'] at e00
  simp only [Matrix.one_apply] at e00
  omega

/-- Die Arnold-Cat-Map auf dem kontinuierlichen Torus erhält das Haar-Maß. -/
theorem catMap_measurePreserving :
    MeasurePreserving (torusMap catM) (torusHaar (Fin 2)) (torusHaar (Fin 2)) := by
  have hd : IsUnit catM.det := by
    rw [show catM.det = 1 from by decide]
    exact isUnit_one
  exact torusMap_measurePreserving catM hd

/-- Der goldene Operator `B_H` auf dem relativen Phasentorus ist maßerhaltend. Ergodizität und Mischen sind offen (`OFFEN_CatMapDynamics`). -/
theorem goldBH_measurePreserving :
    MeasurePreserving (torusMap goldBH) (torusHaar (Fin 4)) (torusHaar (Fin 4)) := by
  have hd : IsUnit goldBH.det := by
    rw [goldBH_det]
    exact isUnit_one
  exact torusMap_measurePreserving goldBH hd

/-- Das Quadrat `B_H²` – konjugiert zu `M ⊕ M`, zwei entkoppelten Cat-Maps – ist ebenfalls maßerhaltend.
Ergodizität und Mischen sind offen (`OFFEN_CatMapDynamics`). -/
theorem goldBH_sq_measurePreserving :
    MeasurePreserving (torusMap (goldBH * goldBH)) (torusHaar (Fin 4)) (torusHaar (Fin 4)) := by
  have hd : IsUnit (goldBH * goldBH).det := by
    rw [Matrix.det_mul, goldBH_det]
    exact isUnit_one
  exact torusMap_measurePreserving _ hd

/-- `M ⊕ M` auf dem 4-Torus ist maßerhaltend. Ergodizität und Mischen sind offen (`OFFEN_CatMapDynamics`). -/
theorem catM4_measurePreserving :
    MeasurePreserving (torusMap catM4) (torusHaar (Fin 4)) (torusHaar (Fin 4)) := by
  have hd : IsUnit catM4.det := by
    rw [show catM4.det = 1 from by decide]
    exact isUnit_one
  exact torusMap_measurePreserving catM4 hd

/-- Die Iterierten des goldenen Operators und der Cat-Map stimmen nach Basiswechsel `U` überein.
KORREKTUR (AENDERUNGEN #15): Die gesperrte Richtung `(torusMap catM4)^[k] (U x) = U ((torusMap B_H²)^[k] x)`
ist falsch (Widerspruch zu `conjugation_catM`; Gegenbeispiel k = 1, Lift (0, 1/8, 0, 0), siehe
`FivePhaseTorusConjugacyErratum`). Richtig: `B_H²` und `M ⊕ M` werden durch `U` in dieser Richtung vermittelt. -/
theorem torus_iterate_conjugacy (k : ℕ) (x : UnitAddTorus (Fin 4)) :
    (torusMap (goldBH * goldBH))^[k] (intAction conjU x) = intAction conjU ((torusMap catM4)^[k] x) := by
  have hconj : ∀ y : UnitAddTorus (Fin 4),
      torusMap (goldBH * goldBH) (intAction conjU y) = intAction conjU (torusMap catM4 y) := by
    intro y
    have hc := torus_conjugacy_catM y
    rw [← intAction_mul] at hc
    exact hc
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hconj]

/-- Fibonacci-Struktur auf dem relativen Phasentorus: `B_H^{k+1} x = F_{k+1}·B_H x + F_k·x`
(dieselbe Rekursion wie `Q ⊕ Q`; Eigenwerte von `B_H²`: `φ², φ², φ⁻², φ⁻²`). -/
theorem goldBH_pow_fib_real (x : Fin 4 → ℝ) (k : ℕ) :
    ((goldBH.map (algebraMap ℤ ℝ)) ^ (k + 1)) *ᵥ x =
      (Nat.fib (k + 1) : ℝ) • ((goldBH.map (algebraMap ℤ ℝ)) *ᵥ x) + (Nat.fib k : ℝ) • x := by
  have h := goldBH_pow_fib (k + 1) (Nat.succ_pos k)
  have hm : goldBH.map (algebraMap ℤ ℝ) ^ (k + 1)
      = (Nat.fib (k + 1) : ℝ) • goldBH.map (algebraMap ℤ ℝ)
        + (Nat.fib k : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
    rw [← RingHom.mapMatrix_apply, ← map_pow, h]
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply]
    split <;> simp
  rw [hm]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

/-- Lyapunov-Exponenten auf jedem Cat-Map-Block des relativen Phasentorus: `± 2 ln φ`, je zweifach. -/
theorem relative_torus_lyapunov :
    Real.log ((φ : ℝ) ^ 2) = 2 * Real.log φ ∧ Real.log (((φ : ℝ)⁻¹) ^ 2) = -(2 * Real.log φ) := by
  have hpos : (0 : ℝ) < φ := Real.goldenRatio_pos
  have hne : (φ : ℝ) ≠ 0 := ne_of_gt hpos
  refine ⟨?_, ?_⟩
  · exact Real.log_pow φ 2
  · rw [Real.log_pow (φ : ℝ)⁻¹ 2, Real.log_inv]
    ring

end CarmenCore.V25
