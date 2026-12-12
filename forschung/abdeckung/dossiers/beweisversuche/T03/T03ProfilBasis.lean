import SSZPaperAll
import T03AnalytischeTests

/-! T03 Beweisversuch 6 (Kategorie a, neuer Teilbeweis):
    Ein konkretes zulaessiges Profil und damit die Nichtleerheit der
    zulaessigen Klassen - die Luecke L0.

    Wegen der Vacuitaet der Testklasse (T03AnalytischeTests) genuegt ein
    stetiges, beschraenktes, kompakten Trägers getragenes Feld mit
    Gradient 0: `tent(t) = max 0 (1 - |t|)`, `F(x) = ∏_i tent(x_i)`.
    Bewiesen werden: Stetigkeit, Träger, Integrabilitaet, MemLp,
    `0 < normSq`, Integrabilitaet des Potentials, `FlatAdmissible`,
    `Nonempty (FlatDomain p)`, `Nonempty (CapDomain p cap)` fuer cap ≥ 0,
    sowie die strenge Potentialungleichung
    `0 < u -> potential p u < p.m^2 * u` (auf u ≥ 0 stetig) und
    `matterV p prof < p.m^2 * normSq prof` (Input fuer die strenge Bindung).

    Kein axiom, kein sorry, keine Zusatzvoraussetzungen. -/

set_option autoImplicit false

noncomputable section

namespace T03ProfilBasis

open MeasureTheory Set Filter
open scoped Topology BigOperators
open SSZPaper.Analytic

/-! ### Das eindimensionale Zelt und das dreidimensionale Produkt -/

def tent (t : ℝ) : ℝ := max 0 (1 - |t|)

theorem tent_cont : Continuous tent := by
  unfold tent
  exact continuous_const.max (continuous_const.sub continuous_abs)

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _

theorem tent_le_one (t : ℝ) : tent t ≤ 1 := by
  unfold tent
  exact max_le_iff.mpr ⟨zero_le_one, by linarith [abs_nonneg t]⟩

theorem tent_zero (t : ℝ) (h : 1 ≤ |t|) : tent t = 0 := by
  unfold tent
  exact max_eq_left (by linarith)

theorem tent_at_zero : tent (0:ℝ) = 1 := by
  unfold tent
  rw [abs_zero, sub_zero]
  exact max_eq_right (by norm_num)

noncomputable def F : Space → ℝ := fun x => ∏ i : Fin 3, tent (x i)

theorem F_cont : Continuous F :=
  continuous_finsetProd Finset.univ (fun i _ => tent_cont.comp (continuous_apply i))

theorem F_zero_at_origin : F (0:Space) = 1 := by
  have h : ∀ i : Fin 3, tent ((0:Space) i) = 1 := fun i => by
    simp only [Pi.zero_apply]
    exact tent_at_zero
  unfold F
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_const]
  norm_num

/-- Der Einheitswuerfel als Traeger-Schranke. -/
theorem F_zero_out : ∀ x : Space,
    x ∉ (univ.pi fun _ : Fin 3 => Icc (-1:ℝ) 1) → F x = 0 := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, x i ∉ Icc (-1:ℝ) 1 := by
    by_contra hall
    refine hx (Set.mem_pi.mpr fun j _ => ?_)
    exact Classical.byContradiction fun h => hall ⟨j, h⟩
  simp only [Set.mem_Icc, not_and_or, not_le] at hi
  have hgt : (1:ℝ) < |x i| := by
    rcases hi with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; exact h
  rw [F]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (tent_zero _ (le_of_lt hgt))

theorem hcsFsq : HasCompactSupport (fun x => F x ^ 2) :=
  HasCompactSupport.intro' (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc))
    (isClosed_set_pi (fun _ _ => isClosed_Icc))
    (fun x hx => by rw [F_zero_out x hx]; norm_num)

theorem Fsq_integrable : Integrable (fun x => F x ^ 2) volume :=
  (F_cont.pow 2).integrable_of_hasCompactSupport hcsFsq

theorem F_aestrong : AEStronglyMeasurable F volume := F_cont.aestronglyMeasurable

theorem F_memLp : MemLp F 2 volume :=
  (memLp_two_iff_integrable_sq F_aestrong).mpr Fsq_integrable

/-! ### Maße von Boxen und Positivitaet von Integralen stetiger Funktionen -/

theorem volume_box_pos (lo hi : Fin 3 → ℝ) (h : ∀ i, lo i < hi i) :
    0 < volume (univ.pi fun i => Icc (lo i) (hi i)) := by
  rw [volume_pi, Measure.pi_pi]
  rcases eq_zero_or_pos (∏ i : Fin 3, (volume : Measure ℝ) (Icc (lo i) (hi i))) with h0 | h0
  · exact absurd h0 (Finset.prod_ne_zero_iff.mpr (fun i _ => by
      intro hzero
      rw [Real.volume_Icc] at hzero
      have hv : ENNReal.ofReal (hi i - lo i) = 0 := hzero
      have hv2 : ENNReal.ofReal (hi i - lo i) ≤ 0 := by rw [hv]
      exact absurd (ENNReal.ofReal_pos.mpr (sub_pos.mpr (h i))) (not_lt.mpr hv2)))
  · exact h0

theorem integral_pos_of_point {g : Space → ℝ} (hg : Continuous g)
    (hgi : Integrable g volume) (hnn : ∀ x, 0 ≤ g x)
    (z : Space) (hz : 0 < g z) : 0 < ∫ x, g x := by
  by_contra hint
  have hint0 : ∫ x, g x = 0 :=
    le_antisymm (le_of_not_gt hint) (integral_nonneg hnn)
  have hae : ∀ᵐ x ∂volume, g x = 0 :=
    (integral_eq_zero_iff_of_nonneg hnn hgi).mp hint0
  have hnull : volume {x : Space | ¬ (g x = 0)} = 0 := ae_iff.mp hae
  -- Offene Umgebung von z, auf der g > g z / 2 gilt (aus der Stetigkeit in z).
  have hUopen : IsOpen {x : Space | g z / 2 < g x} :=
    hg.isOpen_preimage _ isOpen_Ioi
  have hUmem : {x : Space | g z / 2 < g x} ∈ 𝓝 z :=
    hUopen.mem_nhds (by show g z / 2 < g z; linarith)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hUmem
  have hBsub : (univ.pi fun i : Fin 3 => Icc (z i - ε/2) (z i + ε/2))
      ⊆ {x : Space | ¬ (g x = 0)} := by
    intro x hx
    have hxb : ∀ i : Fin 3, |x i - z i| < ε := by
      intro i
      have himem := Set.mem_pi.mp hx i (Set.mem_univ i)
      obtain ⟨h1, h2⟩ := Set.mem_Icc.mp himem
      have hab : |x i - z i| ≤ ε / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have hxball : x ∈ Metric.ball z ε := by
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      rw [Real.dist_eq]
      exact hxb i
    have hxU := hsub hxball
    have hxgt : g z / 2 < g x := hxU
    intro hgz
    rw [hgz] at hxgt
    linarith
  have hBvol : 0 < volume (univ.pi fun i : Fin 3 => Icc (z i - ε/2) (z i + ε/2)) :=
    volume_box_pos (fun i => z i - ε/2) (fun i => z i + ε/2) (fun i => by linarith)
  have hmono : volume (univ.pi fun i : Fin 3 => Icc (z i - ε/2) (z i + ε/2))
      ≤ volume {x : Space | ¬ (g x = 0)} := measure_mono hBsub
  rw [hnull] at hmono
  exact absurd hBvol (not_lt.mpr hmono)

/-! ### Das Potential auf dem nichtnegativen Bereich -/

theorem potential_cont_on_nonneg (p : Parameters) :
    ContinuousOn (potential p) (Ici 0) := by
  have hb : (0:ℝ) < p.b := p.bPos
  unfold potential SSZPaper.saturatingPotential
  have hlog : ContinuousOn (fun u => Real.log (1 + p.b * u)) (Ici 0) :=
    ContinuousOn.log (continuous_const.add (continuous_const.mul continuous_id)).continuousOn
      (fun u hu => by
        simp only [Set.mem_Ici] at hu
        have hbu : (0:ℝ) ≤ p.b * u := mul_nonneg hb.le hu
        have hpos : (0:ℝ) < 1 + p.b * u := by linarith
        exact ne_of_gt hpos)
  exact (ContinuousOn.const_mul continuousOn_id (p.m ^ 2 - p.lam)).add
    (ContinuousOn.const_mul hlog (p.lam / p.b))

theorem potFsq_cont (p : Parameters) :
    Continuous (fun x => potential p (F x ^ 2)) := by
  have h : ContinuousOn (fun x => potential p (F x ^ 2)) univ :=
    ContinuousOn.comp (potential_cont_on_nonneg p)
      (F_cont.pow 2).continuousOn (fun x _ => sq_nonneg (F x))
  rwa [continuousOn_univ] at h

theorem potential_lt_upper (p : Parameters) (u : ℝ) (hu : 0 < u) :
    potential p u < p.m ^ 2 * u := by
  have hb : (0:ℝ) < p.b := p.bPos
  have hlam : (0:ℝ) < p.lam := p.lamPos
  have hbu : (0:ℝ) < p.b * u := mul_pos hb hu
  have hlog : Real.log (1 + p.b * u) < p.b * u := by
    have h1 := Real.log_lt_sub_one_of_pos (by linarith) (by linarith : 1 + p.b * u ≠ 1)
    linarith
  unfold potential SSZPaper.saturatingPotential
  have hlam2 : p.m ^ 2 * u = (p.m ^ 2 - p.lam) * u + p.lam * u := by ring
  have hb2 : p.lam / p.b * (p.b * u) = p.lam * u := by
    field_simp
  have hmul : p.lam / p.b * Real.log (1 + p.b * u) < p.lam / p.b * (p.b * u) :=
    mul_lt_mul_of_pos_left hlog (div_pos hlam hb)
  linarith

theorem hpot_int (p : Parameters) :
    Integrable (fun x => potential p (F x ^ 2)) volume := by
  refine Integrable.mono' (Integrable.const_mul Fsq_integrable (p.m ^ 2))
    (potFsq_cont p).measurable.aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  have h1 : ‖potential p (F x ^ 2)‖ = potential p (F x ^ 2) :=
    abs_of_nonneg (concrete_potential_nonnegative p _ (sq_nonneg _))
  rw [h1]
  exact concrete_potential_upper p _ (sq_nonneg _)

/-! ### Das Profil -/

def reProf : RealProfile where
  f := F
  grad := fun _ _ => (0 : ℝ)
  fL2 := F_memLp
  gradL2 := fun _ => by simp
  weak := T03Tests.weak_zero F

def imProf : RealProfile where
  f := fun _ => (0 : ℝ)
  grad := fun _ _ => (0 : ℝ)
  fL2 := by simp
  gradL2 := fun _ => by simp
  weak := by intro i test _ _; simp

def prof : MatterProfile := ⟨reProf, imProf⟩

theorem density_prof_eq : density prof = fun x => F x ^ 2 := by
  funext x
  simp [density, prof, reProf, imProf]

/-! ### Admissibilitaet, Nichtleerheit, strenge Potentialauswertung -/

theorem normSq_prof_pos : 0 < normSq prof := by
  unfold normSq
  simp only [density_prof_eq]
  refine integral_pos_of_point (F_cont.pow 2) Fsq_integrable
    (fun x => sq_nonneg (F x)) (0:Space) ?_
  rw [F_zero_at_origin]
  norm_num

theorem flatAdm (p : Parameters) : FlatAdmissible p prof := by
  have hmeas : Measurable (fun x => potential p (density prof x)) := by
    rw [density_prof_eq]
    exact (potFsq_cont p).measurable
  refine ⟨normSq_prof_pos, ?_, ?_, ?_⟩
  · rw [density_prof_eq]
    exact Fsq_integrable
  · have h0 : matterGradientSq prof = fun _ => (0 : ℝ) := by
      funext x
      simp [matterGradientSq, prof, reProf, imProf]
    rw [h0]
    exact integrable_zero _ _ volume
  · refine Integrable.mono' (Integrable.const_mul Fsq_integrable (p.m ^ 2))
      hmeas.aestronglyMeasurable (Eventually.of_forall ?_)
    intro x
    have h1 : ‖potential p (density prof x)‖ = potential p (density prof x) :=
      abs_of_nonneg (concrete_potential_nonnegative p _ (density_nonnegative prof x))
    rw [h1]
    calc potential p (density prof x) ≤ p.m ^ 2 * density prof x :=
          concrete_potential_upper p _ (density_nonnegative prof x)
      _ ≤ p.m ^ 2 * F x ^ 2 := by rw [density_prof_eq]

theorem nonempty_flat (p : Parameters) : Nonempty (FlatDomain p) :=
  ⟨⟨prof, flatAdm p⟩⟩

theorem nonempty_cap (p : Parameters) (cap : ℝ) (hc : 0 ≤ cap) :
    Nonempty (CapDomain p cap) :=
  ⟨SSZPaper.Analytic.flatToCap p cap hc ⟨prof, flatAdm p⟩⟩

/-- Die Dichte des konkreten Profils hat strikt kleineres Potentialintegral
    als `m^2 * Masse` - der Kern der strengen Bindung. -/
theorem matterV_prof_lt (p : Parameters) : matterV p prof < p.m ^ 2 * normSq prof := by
  unfold matterV normSq
  simp only [density_prof_eq]
  have hgc : Continuous (fun x : Space => p.m ^ 2 * F x ^ 2 - potential p (F x ^ 2)) :=
    (continuous_const.mul (F_cont.pow 2)).sub (potFsq_cont p)
  have hg2i : Integrable (fun x : Space => p.m ^ 2 * F x ^ 2 - potential p (F x ^ 2)) volume :=
    (Integrable.const_mul Fsq_integrable (p.m ^ 2)).sub (hpot_int p)
  have hg2nn : ∀ x : Space, 0 ≤ p.m ^ 2 * F x ^ 2 - potential p (F x ^ 2) := by
    intro x
    have h := concrete_potential_upper p (F x ^ 2) (sq_nonneg (F x))
    linarith
  have hzero : 0 < p.m ^ 2 * F (0:Space) ^ 2 - potential p (F (0:Space) ^ 2) := by
    rw [F_zero_at_origin]
    have h := potential_lt_upper p 1 one_pos
    norm_num
    linarith
  have hint2 : 0 < ∫ x, p.m ^ 2 * F x ^ 2 - potential p (F x ^ 2) :=
    integral_pos_of_point hgc hg2i hg2nn (0:Space) hzero
  have hintfg : (∫ x : Space, p.m ^ 2 * F x ^ 2 - potential p (F x ^ 2))
      = (∫ x : Space, p.m ^ 2 * F x ^ 2) - (∫ x : Space, potential p (F x ^ 2)) :=
    integral_sub (Integrable.const_mul Fsq_integrable (p.m ^ 2)) (hpot_int p)
  have hconst : (∫ x : Space, p.m ^ 2 * F x ^ 2) = p.m ^ 2 * (∫ x : Space, F x ^ 2) :=
    integral_const_mul (p.m ^ 2) (fun x => F x ^ 2)
  linarith [hint2, hintfg, hconst]

end T03ProfilBasis

#print axioms T03ProfilBasis.nonempty_flat
#print axioms T03ProfilBasis.nonempty_cap
#print axioms T03ProfilBasis.normSq_prof_pos
#print axioms T03ProfilBasis.matterV_prof_lt
#print axioms T03ProfilBasis.potential_lt_upper
#print axioms T03ProfilBasis.integral_pos_of_point
#print axioms T03ProfilBasis.tent_cont
#print axioms T03ProfilBasis.tent_nonneg
#print axioms T03ProfilBasis.tent_le_one
#print axioms T03ProfilBasis.tent_zero
#print axioms T03ProfilBasis.tent_at_zero
#print axioms T03ProfilBasis.F_cont
#print axioms T03ProfilBasis.F_zero_at_origin
#print axioms T03ProfilBasis.F_zero_out
#print axioms T03ProfilBasis.hcsFsq
#print axioms T03ProfilBasis.Fsq_integrable
#print axioms T03ProfilBasis.F_aestrong
#print axioms T03ProfilBasis.F_memLp
#print axioms T03ProfilBasis.volume_box_pos
#print axioms T03ProfilBasis.potential_cont_on_nonneg
#print axioms T03ProfilBasis.potFsq_cont
#print axioms T03ProfilBasis.hpot_int
#print axioms T03ProfilBasis.density_prof_eq
#print axioms T03ProfilBasis.flatAdm
