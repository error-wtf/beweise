import korrektur.M1StrafferSchwanz
import korrektur.M1SchwachVerschiebung
import korrektur.M1Felddifferenz

/-!
# Translation of Minimizing Sequences and Origin-Centered Tight Bounds (M1-T08)

Packages `M1StrafferSchwanz.minimizing_uniform_tight` together with the translation
invariance from `M1Verschiebung`, `M1SchwachVerschiebung`, and `M1Felddifferenz`:
1. `shiftReal`, `shiftMatter`, `shiftDomain` (with `M1Felddifferenz.shiftSegment`) preserve
   `QuarticAdmissible` and leave `quarticFunctional p Q` invariant (`quarticFunctional_shift`).
2. `minimizing_translated_tight_bounds` produces an **origin-centered** minimizing
   subsequence `u n = shiftDomain p (s (φ n)) (a n)` with:
   - uniformly positive local matter mass in `EuBall 0 2`,
   - `SafeField` (`1/4 ≤ exp(y_n) ≤ 4` a.e.),
   - uniform global `shellData` bound `≤ shellBudget p (p.m * Q)`,
   - uniform exterior tightness around `0` (`∫_{(EuBall 0 R)ᶜ} shellData (u n) < ε`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set SSZPaper.Korrektur.Analytic
open scoped Topology BigOperators

namespace SSZ.M1

/-- Translate a `RealProfile` by `+a`: `x ↦ r.f (x + a)`. -/
def shiftReal (r : RealProfile) (a : Space) : RealProfile where
  f := fun x => r.f (x + a)
  grad := fun i x => r.grad i (x + a)
  fL2 := memLp_comp_add_right a r.fL2
  gradL2 := fun i => memLp_comp_add_right a (r.gradL2 i)
  weak := weakGradient_comp_add_right a r.weak

/-- Translate a `MatterProfile` by `+a`. -/
def shiftMatter (f : MatterProfile) (a : Space) : MatterProfile where
  re := shiftReal f.re a
  im := shiftReal f.im a

theorem shift_density (f : MatterProfile) (a x : Space) :
    density (shiftMatter f a) x = density f (x + a) := rfl

theorem shift_matterGradientSq (f : MatterProfile) (a x : Space) :
    matterGradientSq (shiftMatter f a) x = matterGradientSq f (x + a) := rfl

theorem shift_fieldGradientSq (y : SegmentProfile) (a x : Space) :
    fieldGradientSq (shiftSegment y a) x = fieldGradientSq y (x + a) := rfl

theorem shift_normSq (f : MatterProfile) (a : Space) :
    normSq (shiftMatter f a) = normSq f := by
  unfold normSq
  simp_rw [shift_density]
  exact cv_add_right a

theorem shift_matterT (f : MatterProfile) (a : Space) :
    matterT (shiftMatter f a) = matterT f := by
  unfold matterT
  simp_rw [shift_matterGradientSq]
  exact cv_add_right a

theorem shift_weightedNorm (f : MatterProfile) (y : SegmentProfile) (a : Space) :
    weightedNorm (shiftMatter f a) (shiftSegment y a) = weightedNorm f y := by
  unfold weightedNorm
  simp_rw [shift_density]; dsimp [shiftSegment]
  exact cv_add_right (F := fun x => Real.exp (-4 * y.y x) * density f x) a

theorem shift_weightedV (p : Parameters) (f : MatterProfile) (y : SegmentProfile) (a : Space) :
    weightedV p (shiftMatter f a) (shiftSegment y a) = weightedV p f y := by
  unfold weightedV
  simp_rw [shift_density]; dsimp [shiftSegment]
  exact cv_add_right (F := fun x => Real.exp (-2 * y.y x) * potential p (density f x)) a

theorem shift_W2 (p : Parameters) (y : SegmentProfile) (a : Space) :
    W2 p (shiftSegment y a) = W2 p y := by
  unfold W2
  have h : (∫ x, fieldGradientSq (shiftSegment y a) x) = ∫ x, fieldGradientSq y x := by
    simp_rw [shift_fieldGradientSq]; exact cv_add_right a
  rw [h]

theorem shift_W4 (p : Parameters) (y : SegmentProfile) (a : Space) :
    W4 p (shiftSegment y a) = W4 p y := by
  unfold W4
  have h : (∫ x, Real.exp (2 * (shiftSegment y a).y x) * (fieldGradientSq (shiftSegment y a) x) ^ 2) =
      ∫ x, Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2 := by
    simp_rw [shift_fieldGradientSq]; dsimp [shiftSegment]
    exact cv_add_right (F := fun x => Real.exp (2 * y.y x) * fieldGradientSq y x ^ 2) a
  rw [h]

theorem shift_quarticAdmissible {p : Parameters} {f : MatterProfile} {y : SegmentProfile}
    (h : QuarticAdmissible p f y) (a : Space) :
    QuarticAdmissible p (shiftMatter f a) (shiftSegment y a) := by
  rcases h with ⟨⟨⟨hn, hd, ht, hv⟩, hw, hwd, hwv, hfg⟩, hw4⟩
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [shift_normSq]; exact hn
  · exact integrable_comp_add_right a hd
  · exact integrable_comp_add_right a ht
  · exact integrable_comp_add_right a hv
  · rw [shift_weightedNorm]; exact hw
  · exact integrable_comp_add_right a hwd
  · exact integrable_comp_add_right a hwv
  · exact integrable_comp_add_right a hfg
  · exact integrable_comp_add_right a hw4

/-- Translate a `QuarticDomain p` element by `+a`. -/
def shiftDomain (p : Parameters) (u : QuarticDomain p) (a : Space) : QuarticDomain p :=
  ⟨(shiftMatter u.1.1 a, shiftSegment u.1.2 a), shift_quarticAdmissible u.2 a⟩

theorem quarticFunctional_shift (p : Parameters) (Q : ℝ) (u : QuarticDomain p) (a : Space) :
    quarticFunctional p Q (shiftDomain p u a) = quarticFunctional p Q u := by
  unfold quarticFunctional quarticEnergy gravityEnergy
  dsimp [shiftDomain]
  rw [shift_weightedNorm, shift_matterT, shift_weightedV, shift_W2, shift_W4]

private theorem shift_safeField {y : SegmentProfile} (hy : SafeField y) (a : Space) :
    SafeField (shiftSegment y a) := by
  unfold SafeField at hy ⊢
  exact (measurePreserving_add_right volume a).quasiMeasurePreserving.ae hy

private theorem shift_shellData {p : Parameters} (u : QuarticDomain p) (a x : Space) :
    shellData (shiftDomain p u a) x = shellData u (x + a) := rfl

/-- Every minimizing sequence for `0 < Q < Q₀` admits an origin-centered translated
subsequence `u n = shiftDomain p (s (φ n)) (a n)` with uniform positive local matter mass,
`SafeField`, uniform global `shellData` bound, and uniform exterior tightness around `0`. -/
theorem minimizing_translated_tight_bounds (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∃ c : ℝ, 0 < c ∧
      ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∃ u : ℕ → QuarticDomain p,
        MinimizingSequence (quarticFunctional p Q) e u ∧
        (∀ n, c ≤ ∫ x in EuBall 0 2, density (u n).1.1 x) ∧
        (∀ n, SafeField (u n).1.2 ∧
          Integrable (fun x => (fieldGradientSq (u n).1.2 x)^2) ∧
          Integrable (shellData (u n)) ∧
          (∫ x, shellData (u n) x) ≤ shellBudget p (p.m*Q)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          ∀ n, (∫ x in (EuBall 0 R)ᶜ, shellData (u n) x) < ε := by
  obtain ⟨Q₀, hQ₀, H⟩ := minimizing_uniform_tight p
  refine ⟨Q₀, hQ₀, fun Q hQ hQq => ?_⟩
  obtain ⟨c, hc, Hc⟩ := H Q hQ hQq
  refine ⟨c, hc, fun e s hs => ?_⟩
  obtain ⟨φ, a, hφ, hmass, hsafe, htight⟩ := Hc e s hs
  let u : ℕ → QuarticDomain p := fun n => shiftDomain p (s (φ n)) (a n)
  refine ⟨u, ?_, ?_, ?_, ?_⟩
  · refine ⟨hs.1, ?_⟩
    have hfun : (fun n => quarticFunctional p Q (u n)) = (fun n => quarticFunctional p Q (s (φ n))) := by
      ext n; exact quarticFunctional_shift p Q (s (φ n)) (a n)
    rw [hfun]
    exact hs.2.comp hφ.tendsto_atTop
  · intro n
    have heq : (∫ x in EuBall 0 2, density (u n).1.1 x) = ∫ y in EuBall (a n) 2, density (s (φ n)).1.1 y := by
      have hind1 : (EuBall 0 2).indicator (fun x => density (u n).1.1 x) =
          fun x => (EuBall (a n) 2).indicator (fun y => density (s (φ n)).1.1 y) (x + a n) := by
        ext x
        simp [Set.indicator, EuBall, u, shiftDomain, shift_density]
      rw [← integral_indicator (measurableSet_EuBall 0 2),
        ← integral_indicator (measurableSet_EuBall (a n) 2), hind1, cv_add_right (a n)]
    rw [heq]
    exact hmass n
  · intro n
    obtain ⟨hsf, hfg4, hsh, hbud⟩ := hsafe n
    refine ⟨shift_safeField hsf (a n), integrable_comp_add_right (a n) hfg4,
      integrable_comp_add_right (a n) hsh, ?_⟩
    calc
      ∫ x, shellData (u n) x = ∫ x, shellData (s (φ n)) (x + a n) := by
        simp_rw [u, shift_shellData]
      _ = ∫ x, shellData (s (φ n)) x := cv_add_right (a n)
      _ ≤ shellBudget p (p.m * Q) := hbud
  · intro ε hε
    obtain ⟨R, hR, hRbd⟩ := htight ε hε
    refine ⟨R, hR, fun n => ?_⟩
    have heq : (∫ x in (EuBall 0 R)ᶜ, shellData (u n) x) =
        ∫ y in (EuBall (a n) R)ᶜ, shellData (s (φ n)) y := by
      have hind1 : ((EuBall 0 R)ᶜ).indicator (fun x => shellData (u n) x) =
          fun x => ((EuBall (a n) R)ᶜ).indicator (fun y => shellData (s (φ n)) y) (x + a n) := by
        ext x
        simp only [Set.indicator, Set.mem_compl_iff, EuBall, Set.mem_ofPred_eq, sub_zero,
          add_sub_cancel_right]
        split_ifs
        · rfl
        · exact shift_shellData (s (φ n)) (a n) x
      rw [← integral_indicator (measurableSet_EuBall 0 R).compl,
        ← integral_indicator (measurableSet_EuBall (a n) R).compl, hind1, cv_add_right (a n)]
    rw [heq]
    exact hRbd n

/-- Stärkere Fassung von `minimizing_translated_tight_bounds` (P1): erhält ausdrücklich die
streng monotone Teilfolge `φ : ℕ → ℕ`, die Translationsfolge `a : ℕ → Space` und die
punktweise Identität `∀ n, u n = shiftDomain p (s (φ n)) (a n)` im Zieltyp. -/
theorem minimizing_translated_tight_bounds_with_seq (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∃ c : ℝ, 0 < c ∧
      ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∃ (φ : ℕ → ℕ) (a : ℕ → Space) (u : ℕ → QuarticDomain p),
        StrictMono φ ∧
        (∀ n, u n = shiftDomain p (s (φ n)) (a n)) ∧
        MinimizingSequence (quarticFunctional p Q) e u ∧
        (∀ n, c ≤ ∫ x in EuBall 0 2, density (u n).1.1 x) ∧
        (∀ n, SafeField (u n).1.2 ∧
          Integrable (fun x => (fieldGradientSq (u n).1.2 x)^2) ∧
          Integrable (shellData (u n)) ∧
          (∫ x, shellData (u n) x) ≤ shellBudget p (p.m*Q)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          ∀ n, (∫ x in (EuBall 0 R)ᶜ, shellData (u n) x) < ε := by
  obtain ⟨Q₀, hQ₀, H⟩ := minimizing_uniform_tight p
  refine ⟨Q₀, hQ₀, fun Q hQ hQq => ?_⟩
  obtain ⟨c, hc, Hc⟩ := H Q hQ hQq
  refine ⟨c, hc, fun e s hs => ?_⟩
  obtain ⟨φ, a, hφ, hmass, hsafe, htight⟩ := Hc e s hs
  let u : ℕ → QuarticDomain p := fun n => shiftDomain p (s (φ n)) (a n)
  refine ⟨φ, a, u, hφ, fun _ => rfl, ?_, ?_, ?_, ?_⟩
  · refine ⟨hs.1, ?_⟩
    have hfun : (fun n => quarticFunctional p Q (u n)) = (fun n => quarticFunctional p Q (s (φ n))) := by
      ext n; exact quarticFunctional_shift p Q (s (φ n)) (a n)
    rw [hfun]
    exact hs.2.comp hφ.tendsto_atTop
  · intro n
    have heq : (∫ x in EuBall 0 2, density (u n).1.1 x) = ∫ y in EuBall (a n) 2, density (s (φ n)).1.1 y := by
      have hind1 : (EuBall 0 2).indicator (fun x => density (u n).1.1 x) =
          fun x => (EuBall (a n) 2).indicator (fun y => density (s (φ n)).1.1 y) (x + a n) := by
        ext x
        simp [Set.indicator, EuBall, u, shiftDomain, shift_density]
      rw [← integral_indicator (measurableSet_EuBall 0 2),
        ← integral_indicator (measurableSet_EuBall (a n) 2), hind1, cv_add_right (a n)]
    rw [heq]
    exact hmass n
  · intro n
    obtain ⟨hsf, hfg4, hsh, hbud⟩ := hsafe n
    refine ⟨shift_safeField hsf (a n), integrable_comp_add_right (a n) hfg4,
      integrable_comp_add_right (a n) hsh, ?_⟩
    calc
      ∫ x, shellData (u n) x = ∫ x, shellData (s (φ n)) (x + a n) := by
        simp_rw [u, shift_shellData]
      _ = ∫ x, shellData (s (φ n)) x := cv_add_right (a n)
      _ ≤ shellBudget p (p.m * Q) := hbud
  · intro ε hε
    obtain ⟨R, hR, hRbd⟩ := htight ε hε
    refine ⟨R, hR, fun n => ?_⟩
    have heq : (∫ x in (EuBall 0 R)ᶜ, shellData (u n) x) =
        ∫ y in (EuBall (a n) R)ᶜ, shellData (s (φ n)) y := by
      have hind1 : ((EuBall 0 R)ᶜ).indicator (fun x => shellData (u n) x) =
          fun x => ((EuBall (a n) R)ᶜ).indicator (fun y => shellData (s (φ n)) y) (x + a n) := by
        ext x
        simp only [Set.indicator, Set.mem_compl_iff, EuBall, Set.mem_ofPred_eq, sub_zero,
          add_sub_cancel_right]
        split_ifs
        · rfl
        · exact shift_shellData (s (φ n)) (a n) x
      rw [← integral_indicator (measurableSet_EuBall 0 R).compl,
        ← integral_indicator (measurableSet_EuBall (a n) R).compl, hind1, cv_add_right (a n)]
    rw [heq]
    exact hRbd n

end SSZ.M1

#print axioms SSZ.M1.shift_quarticAdmissible
#print axioms SSZ.M1.quarticFunctional_shift
#print axioms SSZ.M1.minimizing_translated_tight_bounds
#print axioms SSZ.M1.minimizing_translated_tight_bounds_with_seq
