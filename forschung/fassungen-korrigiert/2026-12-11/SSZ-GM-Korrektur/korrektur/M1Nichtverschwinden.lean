import korrektur.M1Kugelmittel

/-!
# Lokale Materiekonzentration für minimierende Folgen in M1

Die positive Quartiklücke folgt aus der strikten Bindung und den
gewichteten Energieabschätzungen. Das Kugelmittelargument liefert für
jedes ausreichend große Folgenglied ein Zentrum. Die untere Schranke
hängt nur von den Parametern und der Ladung ab.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

/-- Die gemeinsame Konzentrationsdichte hat eine von der Folge unabhängige
Gesamtschranke auf dem Folgenschwanz. -/
theorem minimizing_uniform_shell (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∀ᶠ n in atTop, SafeField (s n).1.2 ∧
        Integrable (fun x => (fieldGradientSq (s n).1.2 x)^2) ∧
        Integrable (shellData (s n)) ∧ (∫ x, shellData (s n) x) ≤ shellBudget p (p.m*Q) := by
  obtain ⟨q,hq,k⟩ := small_charge_fourth p
  refine ⟨q,hq,?_⟩
  intro Q hQ hQq e s hs
  obtain ⟨b,hb,_,hbind⟩ := quartic_strict_binding p hQ
  obtain ⟨N,hN⟩ := k Q hQ hQq e s hs
  rw [SSZPaper.infimum_witness_unique _ b e hb hs.1] at hbind
  filter_upwards [eventually_ge_atTop N,hs.2.eventually (gt_mem_nhds hbind)] with n hn h
  have hy : SafeField (s n).1.2 :=
    (hN n hn).1.mono fun _ hx => ⟨hx.1,hx.2.trans (by norm_num)⟩
  exact ⟨hy,(hN n hn).2.1,low_shell_mass p Q _ (le_of_lt h) hy (hN n hn).2.1⟩

/-- Nichtverschwinden mit festem euklidischem Radius 2. Die Integrale
betreffen die Summe der Quadrate beider reeller Materiekomponenten. -/
theorem minimizing_local_mass (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∃ c : ℝ, 0 < c ∧
      ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e s →
      ∃ a : ℕ → Space, ∀ᶠ n in atTop, c ≤ ∫ x in EuBall (a n) 2, density (s n).1.1 x := by
  classical
  obtain ⟨q,hq,H⟩ := minimizing_uniform_shell p
  obtain ⟨r,hr,J⟩ := minimizing_rho2_gap p
  refine ⟨min q r,lt_min hq hr,?_⟩
  intro Q hQ hQq
  obtain ⟨δ,hδ,K⟩ := J Q hQ (lt_min_iff.mp hQq).2
  obtain ⟨c,hc,L⟩ := local_mass_of_density_gap p (shellBudget p (p.m*Q)) hδ
  refine ⟨c,hc,?_⟩
  intro e s hs
  let P (n : ℕ) (u : Space) := c ≤ ∫ x in EuBall u 2, density (s n).1.1 x
  let a (n : ℕ) := if h : ∃ u, P n u then Classical.choose h else (0 : Space)
  refine ⟨a,?_⟩
  filter_upwards [H Q hQ (lt_min_iff.mp hQq).1 e s hs,K e s hs] with n hn hk
  have h : ∃ u, P n u := L _ hn.2.2.1 hn.2.2.2 hk.1 hk.2
  change P n (a n)
  simp only [a, dite_eq_left h]
  exact Classical.choose_spec h

end SSZ.M1
#print axioms SSZ.M1.minimizing_uniform_shell
#print axioms SSZ.M1.minimizing_local_mass
