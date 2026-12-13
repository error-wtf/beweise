import korrektur.M1GemeinsameTightness

/-!
# Gleichmäßige Straffheit eines gemeinsamen Folgenschwanzes

Es wird genau einmal zu einer Teilfolge übergegangen. Anschließend gilt
die Integralschranke für den Außenbereich zu jedem ε für alle Glieder,
mit demselben Radius für sämtliche fünf Terme.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

/-- Die Außenmasse eines einzelnen integrierbaren Profils verschwindet. -/
theorem exterior_tendsto_zero {f : Space → ℝ} (hi : Integrable f) (a : Space) :
    Tendsto (fun n : ℕ => ∫ x in (EuBall a n)ᶜ, f x) atTop (𝓝 0) := by
  let D (n : ℕ) := (EuBall a n)ᶜ
  have hh : Antitone D := fun _ _ h => compl_subset_compl.mpr
    (euBall_nested a (by positivity) (Nat.cast_le.mpr h))
  have hz : (⋂ n, D n) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    obtain ⟨n,hn⟩ := exists_nat_gt (Esq (x-a)+1)
    exact (mem_iInter.mp hx n) (show Esq (x-a) < (n:ℝ)^2 by
      nlinarith [Esq_nonneg (x-a)])
  have h := tendsto_setIntegral_of_antitone (s := D)
    (fun n => (measurableSet_EuBall a n).compl) hh ⟨0,hi.integrableOn⟩
  rw [hz, setIntegral_empty] at h
  exact h

theorem uniform_tight_of_joint {p : Parameters} (s : ℕ → QuarticDomain p)
    (a : ℕ → Space) (ht : JointTight s a) (hi : ∀ n, Integrable (shellData (s n))) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ n, (∫ x in (EuBall (a n) R)ᶜ, shellData (s n) x) < ε := by
  intro ε he
  obtain ⟨R,hR,h⟩ := ht ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hh : ∀ᶠ k : ℕ in atTop, ∀ n ∈ Finset.range N,
      (∫ x in (EuBall (a n) k)ᶜ, shellData (s n) x) < ε :=
    (eventually_all_finset _).mpr fun n _ =>
      (exterior_tendsto_zero (hi n) (a n)).eventually (gt_mem_nhds he)
  obtain ⟨k,hk⟩ := hh.exists
  refine ⟨max R k,hR.trans_le (le_max_left _ _),fun n => ?_⟩
  rcases lt_or_ge n N with hn | hn
  · exact lt_of_le_of_lt (outer_shell_antitone _ (hi n) _ (by positivity) (le_max_right _ _))
      (hk n (Finset.mem_range.mpr hn))
  · exact lt_of_le_of_lt (outer_shell_antitone _ (hi n) _ hR.le (le_max_left _ _)) (hN n hn)

/-- Alle Glieder einer gemeinsamen Teilfolge erfüllen dieselben Schranken. -/
theorem minimizing_uniform_tight (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∃ c : ℝ, 0 < c ∧
      ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∃ (φ : ℕ → ℕ) (a : ℕ → Space), StrictMono φ ∧
        (∀ n, c ≤ ∫ x in EuBall (a n) 2, density (s (φ n)).1.1 x) ∧
        (∀ n, SafeField (s (φ n)).1.2 ∧
          Integrable (fun x => (fieldGradientSq (s (φ n)).1.2 x)^2) ∧
          Integrable (shellData (s (φ n))) ∧
          (∫ x, shellData (s (φ n)) x) ≤ shellBudget p (p.m*Q)) ∧
        ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
          ∀ n, (∫ x in (EuBall (a n) R)ᶜ, shellData (s (φ n)) x) < ε := by
  obtain ⟨q,hq,H⟩ := minimizing_joint_tight p
  obtain ⟨r,hr,J⟩ := minimizing_uniform_shell p
  refine ⟨min q r,lt_min hq hr,?_⟩
  intro Q hQ hQq
  obtain ⟨c,hc,F⟩ := H Q hQ (lt_min_iff.mp hQq).1
  refine ⟨c,hc,?_⟩
  intro e s hs
  obtain ⟨a,hm,ht⟩ := F e s hs
  obtain ⟨φ,hφ,h⟩ := extraction_of_eventually_atTop
    (hm.and (J Q hQ (lt_min_iff.mp hQq).2 e s hs))
  refine ⟨φ,a ∘ φ,hφ,fun n => (h n).1,fun n => (h n).2,
    uniform_tight_of_joint (s ∘ φ) (a ∘ φ) ?_ (fun n => (h n).2.2.2.1)⟩
  intro ε he
  obtain ⟨R,hR,h'⟩ := ht ε he
  exact ⟨R,hR,hφ.tendsto_atTop.eventually h'⟩

end SSZ.M1
#print axioms SSZ.M1.exterior_tendsto_zero
#print axioms SSZ.M1.uniform_tight_of_joint
#print axioms SSZ.M1.minimizing_uniform_tight
