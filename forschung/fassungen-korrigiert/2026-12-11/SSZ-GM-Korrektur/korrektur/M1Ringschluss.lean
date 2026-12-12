import korrektur.M1Ring
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal
noncomputable section
namespace SSZ.M1

def SameSite {p : Parameters} (s u : QuarticDomain p) (x : Space) :=
  density u.1.1 x = density s.1.1 x ∧ u.1.2.y x = s.1.2.y x ∧
  matterGradientSq u.1.1 x = matterGradientSq s.1.1 x ∧
  fieldGradientSq u.1.2 x = fieldGradientSq s.1.2 x

def EmptySite {p : Parameters} (v : QuarticDomain p) (x : Space) :=
  density v.1.1 x = 0 ∧ matterGradientSq v.1.1 x = 0 ∧ fieldGradientSq v.1.2 x = 0

def ShellCut (p : Parameters) (s u v : QuarticDomain p) (S : Set Space) (r : ℝ) :=
  ∀ᵐ x ∂volume,
    (x ∈ S → CutAt p s u x r ∧ CutAt p s v x r) ∧
    (x ∉ S → (SameSite s u x ∧ EmptySite v x) ∨ (SameSite s v x ∧ EmptySite u x))

theorem outside_shell {p : Parameters} {s u v : QuarticDomain p} {x : Space}
    (hu : SameSite s u x) (hv : EmptySite v x) :
    site p u x + site p v x = site p s x ∧ jSite u x + jSite v x = jSite s x := by
  obtain ⟨a,b,c,d⟩ := hu
  obtain ⟨e,f,g⟩ := hv
  simp [site,jSite,a,b,c,d,e,f,g,potential,SSZPaper.saturatingPotential]

theorem shell_transition {p : Parameters} {s u v : QuarticDomain p} {S : Set Space} {r : ℝ}
    (hc : ShellCut p s u v S r) :
    ∀ᵐ x ∂volume, 0 ≤ shellError s S r x ∧ Transition p s u v x r (shellError s S r x) := by
  filter_upwards [hc] with x hx
  refine ⟨indicator_nonneg (fun z _ => add_nonneg (shell_positive s z).1 (by positivity)) x,?_⟩
  by_cases h : x ∈ S
  · refine Or.inr ⟨(hx.1 h).1,(hx.1 h).2,?_⟩
    rw [shellError,indicator_of_mem h]
    unfold shellData transitionCost
    linarith only [Even.pow_nonneg (by decide : Even 6) (s.1.2.y x)]
  · left
    rcases hx.2 h with ⟨a,b⟩|⟨a,b⟩
    · exact outside_shell a b
    · rw [add_comm,add_comm (jSite u x)]
      exact outside_shell a b

theorem no_thin_shell_split (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∀ e : ℝ, ∀ s u v : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e s →
    ∀ a b : ℝ, 0 < a → 0 < b →
    Tendsto (fun n => massJ (u n)) atTop (𝓝 a) →
    Tendsto (fun n => massJ (v n)) atTop (𝓝 b) →
    ∀ (S : ℕ → Set Space) (r : ℕ → ℝ) (B : ℝ), 0 < B →
    Tendsto (fun n => ∫ x in S n, shellData (s n) x) atTop (𝓝 0) →
    (∀ᶠ n in atTop, MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧ 0 ≤ r n ∧ r n ≤ 1 ∧
      volume.real (S n)*(r n)^3 ≤ B ∧ ShellCut p (s n) (u n) (v n) (S n) (r n)) → False := by
  obtain ⟨q,hq,k⟩ := small_charge_fourth p
  refine ⟨q,hq,?_⟩
  intro Q hQ hQq e s u v hs a b ha hb hu hv S r B hB hd hc
  obtain ⟨N,hN⟩ := k Q hQ hQq e s hs
  have hh : ∀ᶠ n in atTop, MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧
      IntegrableOn (shellData (s n)) (S n) ∧ 0 ≤ r n ∧ r n ≤ 1 ∧ volume.real (S n)*(r n)^3 ≤ B := by
    filter_upwards [hc,eventually_ge_atTop N] with n hn hnN
    obtain ⟨hm,hf,hr,hr1,hvol,_⟩ := hn
    refine ⟨hm,hf,Integrable.integrableOn ?_,hr,hr1,hvol⟩
    have H := (s n).2.1
    exact ((((H.1.2.2.1.add H.1.2.1).add H.2.2.2.2).add (hN n hnN).2.1).add
      (integrable_pow_six_of_memLp_six (s n).1.2.yL6))
  apply no_transition_split p hQ ha hb s u v hs hu hv r _ (shell_vanishes s S r hB hd hh)
  filter_upwards [hc,hh,eventually_ge_atTop N] with n hn hk hnN
  obtain ⟨hm,hf,hr,hr1,_,hcut⟩ := hn
  exact ⟨hr1,(shell_control _ hm hf hk.2.2.1 hr hr1 one_pos).1,
    (hN n hnN).1.mono fun _ hx => ⟨hx.1,hx.2.trans (by norm_num)⟩,shell_transition hcut⟩

end SSZ.M1
#print axioms SSZ.M1.outside_shell
#print axioms SSZ.M1.shell_transition
#print axioms SSZ.M1.no_thin_shell_split
