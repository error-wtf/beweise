import korrektur.M1Aussenmasse

/-!
# Gemeinsame Tightness für die Materie und das Segmentfeld

Die Zentren werden allein durch die Materie bestimmt. Wäre die gesamte
Schalenmasse um diese Zentren nicht straff, ließe sich eine schlechte
Teilfolge mit einem positiven Außenrest bis zu exponentiell wachsenden
Radien wählen. Auf dieser Teilfolge liefert `select_annuli` günstige
Ringe. Die äußere Restmasse müsste auf einer weiteren Teilfolge gegen
null gehen und zugleich positiv von null getrennt bleiben.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

/-- Die gemeinsame Dichte enthält ρ, |Df|², |Dy|², |Dy|⁴ und |y|⁶. -/
def JointTight {p : Parameters} (s : ℕ → QuarticDomain p) (a : ℕ → Space) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
    ∀ᶠ n in atTop, (∫ x in (EuBall (a n) R)ᶜ, shellData (s n) x) < ε

theorem outer_shell_antitone {p : Parameters} (s : QuarticDomain p)
    (hi : Integrable (shellData s)) (a : Space) {R T : ℝ}
    (hR : 0 ≤ R) (hle : R ≤ T) :
    (∫ x in (EuBall a T)ᶜ, shellData s x) ≤ ∫ x in (EuBall a R)ᶜ, shellData s x :=
  setIntegral_mono_set hi.integrableOn (ae_of_all _ fun x => (shell_positive s x).1)
    (ae_of_all _ fun _ => mt (fun hx => euBall_nested a hR hle hx))

theorem tight_of_material_centers (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∀ a : ℕ → Space, ∀ c : ℝ, 0 < c →
      (∀ᶠ n in atTop, c ≤ ∫ x in EuBall (a n) 2, density (s n).1.1 x) →
      JointTight s a := by
  obtain ⟨q,hq,H⟩ := minimizing_uniform_shell p
  obtain ⟨q₁,hq₁,F⟩ := outer_shell_subsequence p
  refine ⟨min q q₁,lt_min hq hq₁,?_⟩
  intro Q hQ hQq e s hs a c hc hm ε he
  obtain ⟨hQq,hQ₁⟩ := lt_min_iff.mp hQq
  have hh := H Q hQ hQq e s hs
  by_contra h
  have bad (T : ℝ) (hT : 0 < T) :
      ∃ᶠ k in atTop, ε ≤ ∫ x in (EuBall (a k) T)ᶜ, shellData (s k) x := by
    exact (not_eventually.mp (fun h' => h ⟨T,hT,h'⟩)).mono fun _ hk => le_of_not_gt hk
  let R (n : ℕ) := (n : ℝ)+1
  have hp (n : ℕ) : 0 < R n := by unfold R; positivity
  have ht : Tendsto R atTop atTop := tendsto_atTop_mono
    (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  obtain ⟨φ,hφ,hbad⟩ := extraction_forall_of_frequently fun n =>
    (bad (2^(n+1)*R n) (by have := hp n; positivity)).and_eventually hh
  have hi (n : ℕ) : Integrable (shellData (s (φ n))) := (hbad n).2.2.2.1
  have hk (n : ℕ) : (∫ x, shellData (s (φ n)) x) ≤ shellBudget p (p.m*Q) :=
    (hbad n).2.2.2.2
  obtain ⟨r,hr,hgap,hd⟩ := select_annuli (a ∘ φ) (fun n => shellData (s (φ n))) hi
    (fun n x => (shell_positive _ x).1) hk R hp ht
  have hrp (n : ℕ) : 0 < r n := (hp n).trans_le (hgap n).1
  have hm' : MinimizingSequence (quarticFunctional p Q) e (s ∘ φ) :=
    ⟨hs.1, hs.2.comp hφ.tendsto_atTop⟩
  obtain ⟨ψ,_,hzero⟩ := F Q hQ hQ₁ e _ hm' (a ∘ φ) r hrp hr c hc
    (hφ.tendsto_atTop.eventually hm) hd
  obtain ⟨n,hn⟩ := (hzero.eventually (gt_mem_nhds he)).exists
  have hle : r (ψ n) ≤ 2^(ψ n+1)*R (ψ n) := by
    linarith only [(hgap (ψ n)).2,hrp (ψ n)]
  have he' := (hbad (ψ n)).1.trans (outer_shell_antitone _ (hi (ψ n)) _ (hrp (ψ n)).le hle)
  exact he'.not_gt hn

/-- S1 bis S3 zusammen. Keine Kompaktheits-, Konvergenz- oder
Tightnessannahme an die minimierende Folge. -/
theorem minimizing_joint_tight (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∃ c : ℝ, 0 < c ∧
      ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∃ a : ℕ → Space,
        (∀ᶠ n in atTop, c ≤ ∫ x in EuBall (a n) 2, density (s n).1.1 x) ∧
        JointTight s a := by
  obtain ⟨q,hq,H⟩ := minimizing_local_mass p
  obtain ⟨q₁,hq₁,F⟩ := tight_of_material_centers p
  refine ⟨min q q₁,lt_min hq hq₁,?_⟩
  intro Q hQ hQq
  obtain ⟨c,hc,K⟩ := H Q hQ (lt_min_iff.mp hQq).1
  refine ⟨c,hc,?_⟩
  intro e s hs
  obtain ⟨a,ha⟩ := K e s hs
  exact ⟨a,ha,F Q hQ (lt_min_iff.mp hQq).2 e s hs a c hc ha⟩

end SSZ.M1
#print axioms SSZ.M1.outer_shell_antitone
#print axioms SSZ.M1.tight_of_material_centers
#print axioms SSZ.M1.minimizing_joint_tight
