import SSZPaperAll

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter

/-! T04 Beweisversuch 3: Schichten des Kompaktheitsbeweises, die ohne
    PDE-Werkzeuge ausreichen. Neuartige Teilbeweise (in den Typlisten
    nicht vorhanden):
      - `mstar_kleiner_m`: `mstar p < p.m`, also liegt das zulässige
        Infimumsintervall `[mstar p * Q, p.m * Q)` echt unterhalb von
        `p.m * Q`, solange `lam > 0`.
      - `minimizing_infimum_ge_mstarQ`: jeder Infimumswert des flachen
        Funktionals ist mindestens `mstar p * Q` (Koerzivität).
      - `minimizing_infimum_positive`: der Infimumswert ist positiv.
      - `minimizing_seq_bounded`: Auf jeder minimierenden Folge sind
        `normSq` und `matterT` schließlich durch eine gemeinsame
        Konstante `C` beschränkt und `normSq` gleichzeitig durch
        `Q^2/(4*C)` von unten getrennt. Das ist die
        Beschränktheitsschicht (Sammeldossier Abschnitt 4, Schranke (K)
        im flachen Fall): die Folge liegt in einer kompakten
        L^2-Normschicht mit beschränkter Gradientenenergie und kann
        nicht ins Nullprofil wandern. Nicht enthalten: die eigentliche
        Kompaktheit (schwache Kompaktheit, Rellich, Vanishing- und
        Dichotomy-Ausschluss) und die starke Gradientenkonvergenz. -/

namespace T04Beweisversuch

open SSZPaper SSZPaper.Analytic

theorem mstar_kleiner_m (p : Parameters) : mstar p < p.m := by
  have h : p.m ^ 2 - p.lam < p.m ^ 2 := (sub_lt_self_iff (p.m ^ 2)).mpr p.lamPos
  have hle : 0 ≤ p.m ^ 2 - p.lam := le_of_lt (sub_pos.mpr p.lamLt)
  exact (Real.sqrt_lt hle (le_of_lt p.mPos)).2 h

/-- Jeder Infimumswert des flachen Funktionals liegt mindestens bei
    `mstar p * Q` (Koerzivität aus `flat_functional_coercive`). -/
theorem minimizing_infimum_ge_mstarQ (p : Parameters) (Q e : ℝ)
    (seq : ℕ → FlatDomain p)
    (hm : MinimizingSequence (flatFunctional p Q) e seq) : mstar p * Q ≤ e := by
  obtain ⟨hi, _⟩ := hm
  by_contra hn
  have hlt : e < mstar p * Q := lt_of_not_ge hn
  have heps : 0 < mstar p * Q - e := by linarith
  obtain ⟨x, hx⟩ := hi.2 (mstar p * Q - e) heps
  have hco := flat_functional_coercive p Q x
  have hTge : 0 ≤ matterT ↑x := matterT_nonnegative ↑x
  have hEge : mstar p * Q ≤ flatFunctional p Q ↑x := by linarith
  linarith [hx, hEge]

/-- Der Infimumswert einer minimierenden Folge ist positiv. -/
theorem minimizing_infimum_positive (p : Parameters) (Q e : ℝ) (hQ : 0 < Q)
    (seq : ℕ → FlatDomain p)
    (hm : MinimizingSequence (flatFunctional p Q) e seq) : 0 < e :=
  lt_of_lt_of_le (mul_pos (mstar_positive p) hQ)
    (minimizing_infimum_ge_mstarQ p Q e seq hm)

/-- Beschränktheitsschicht: Auf jeder minimierenden Folge sind die
    L^2-Norm `normSq` und die Gradientenenergie `matterT` schließlich
    durch eine gemeinsame positive Konstante `C` beschränkt, und
    `normSq` bleibt gleichzeitig oberhalb von `Q^2/(4*C)`. -/
theorem minimizing_seq_bounded (p : Parameters) (Q e : ℝ) (hQ : 0 < Q)
    (seq : ℕ → FlatDomain p)
    (hm : MinimizingSequence (flatFunctional p Q) e seq) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N,
      normSq (seq n).1 ≤ C ∧ matterT (seq n).1 ≤ C ∧
        Q ^ 2 / (4 * C) ≤ normSq (seq n).1 := by
  have hlow := minimizing_infimum_ge_mstarQ p Q e seq hm
  obtain ⟨hi, hten⟩ := hm
  have hmq : 0 < mstar p * Q := mul_pos (mstar_positive p) hQ
  have he1 : 0 < e + 1 := by linarith
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hten 1 one_pos
  refine ⟨max (e + 1) ((e + 1) / (mstar p ^ 2)), ?_, N, ?_⟩
  · have hmsq : 0 < mstar p ^ 2 := pow_pos (mstar_positive p) 2
    have h2 : 0 < (e + 1) / (mstar p ^ 2) := div_pos he1 hmsq
    exact lt_of_lt_of_le h2 (le_max_right _ _)
  · intro n hn
    obtain ⟨_, hab2⟩ := abs_lt.mp (by
      have hab := hN n hn
      rwa [Real.dist_eq] at hab)
    -- Energie oben beschränkt
    have hEub : flatFunctional p Q (seq n) < e + 1 := by
      have hge : 0 ≤ flatFunctional p Q (seq n) - e := sub_nonneg.mpr (hi.1 (seq n))
      linarith
    -- Definitionsexpansion und Komponentenabschätzungen
    have hEexp : flatFunctional p Q (seq n)
        = Q ^ 2 / (4 * normSq (seq n).1) + matterT (seq n).1
          + matterV p (seq n).1 := rfl
    have hIpos : 0 < normSq (seq n).1 := (seq n).property.1
    have hTge : 0 ≤ matterT (seq n).1 := matterT_nonnegative (seq n).1
    have hmsq : 0 < mstar p ^ 2 := pow_pos (mstar_positive p) 2
    have hVI : mstar p ^ 2 * normSq (seq n).1 ≤ matterV p (seq n).1 :=
      flat_integrated_lower p (seq n).1 (seq n).property
    have hVIpos : 0 < mstar p ^ 2 * normSq (seq n).1 := mul_pos hmsq hIpos
    have hVge : 0 ≤ matterV p (seq n).1 := by linarith [hVI, hVIpos]
    have hq4I : 0 < 4 * normSq (seq n).1 := mul_pos zero_lt_four hIpos
    have hq4ge : 0 ≤ Q ^ 2 / (4 * normSq (seq n).1) :=
      div_nonneg (sq_nonneg Q) (le_of_lt hq4I)
    have hVleE : matterV p (seq n).1 ≤ flatFunctional p Q (seq n) := by
      linarith [hEexp, hq4ge, hTge]
    have hTleE : matterT (seq n).1 ≤ flatFunctional p Q (seq n) := by
      linarith [hEexp, hq4ge, hVge]
    -- (1) normSq ≤ C
    have hIup : normSq (seq n).1 * (mstar p ^ 2) < e + 1 := by
      have h1 : normSq (seq n).1 * (mstar p ^ 2)
          ≤ flatFunctional p Q (seq n) := by
        rw [mul_comm]; linarith [hVI, hVleE]
      linarith
    have hIltC : normSq (seq n).1 < (e + 1) / (mstar p ^ 2) :=
      (lt_div_iff₀ hmsq).mpr hIup
    -- (2) matterT ≤ C
    have hTltC : matterT (seq n).1 < e + 1 := by linarith [hTleE, hEub]
    -- (3) Q^2/(4*C) ≤ normSq
    have hqIleE : Q ^ 2 / (4 * normSq (seq n).1)
        ≤ flatFunctional p Q (seq n) := by linarith [hEexp, hTge, hVge]
    have hqIleC : Q ^ 2 / (4 * normSq (seq n).1)
        ≤ max (e + 1) ((e + 1) / (mstar p ^ 2)) := by
      have h1 : Q ^ 2 / (4 * normSq (seq n).1) ≤ e + 1 := by linarith
      exact le_trans h1 (le_max_left _ _)
    have hq2 : Q ^ 2 ≤ max (e + 1) ((e + 1) / (mstar p ^ 2)) *
        (4 * normSq (seq n).1) :=
      (div_le_iff₀ hq4I).mp hqIleC
    have hcomm : max (e + 1) ((e + 1) / (mstar p ^ 2)) * (4 * normSq (seq n).1)
        = normSq (seq n).1 * (4 * max (e + 1) ((e + 1) / (mstar p ^ 2))) := by ring
    have hq3 : Q ^ 2 ≤ normSq (seq n).1 *
        (4 * max (e + 1) ((e + 1) / (mstar p ^ 2))) := by linarith [hq2, hcomm]
    have hq4 : Q ^ 2 / (4 * max (e + 1) ((e + 1) / (mstar p ^ 2)))
        ≤ normSq (seq n).1 := by
      have h4C : 0 < 4 * max (e + 1) ((e + 1) / (mstar p ^ 2)) :=
        mul_pos zero_lt_four (lt_of_lt_of_le he1 (le_max_left _ _))
      exact (div_le_iff₀ h4C).mpr hq3
    refine ⟨?_, ?_, ?_⟩
    · exact le_trans (le_of_lt hIltC) (le_max_right _ _)
    · exact le_trans (le_of_lt hTltC) (le_max_left _ _)
    · exact hq4

end T04Beweisversuch

#print axioms T04Beweisversuch.mstar_kleiner_m
#print axioms T04Beweisversuch.minimizing_infimum_ge_mstarQ
#print axioms T04Beweisversuch.minimizing_infimum_positive
#print axioms T04Beweisversuch.minimizing_seq_bounded
