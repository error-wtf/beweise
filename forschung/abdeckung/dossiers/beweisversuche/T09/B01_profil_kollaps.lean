import SSZPaperAll

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter
open scoped Topology BigOperators
open SSZPaper.Analytic

/-! B01 – Kollapsfolge im formalen QuarticDomain-Modell (Kategorie a).

    Wahrheitspruefung, als Beweisversuch ausgefuehrt: Im formalen Modell
    sind `y.y` und `y.grad` entkoppelt (Vacuitaet der Testklasse, nachgewiesen
    in T03, § 2.4 des T03-Dossiers): `WeakGradient` testet gegen
    reell-analytische Funktionen mit kompaktem Traeger, und solche sind
    identisch 0. Ein SegmentTraeger mit tiefem Feld `y = -t * Theta`
    (Plateau-Zelt,Theta = 1 auf dem Materietraeger) und `grad = 0` zahlt
    weder W2 noch W4, waehrend der Ladungsterm `Q^2/(4*weightedNorm)` durch
    `weightedNorm = e^{4t} * normSq` mit der Tiefe t beliebig klein gemacht
    wird und das gewichtete Potential `e^{2t}*V(rho)` mit der Amplitude
    `normSq = e^{-3t}` gegen 0 faellt. Ergebnis: das Infimum des
    quartischen Funktionals ist 0 fuer jedes Q, und damit ist das Ziel
    `QuarticPositiveInfimumTarget p` formal falsch (Widerlegung in B02).

    Die Profilinfrastruktur (Zelt, Vacuitaet, Skalierung) ist aus den
    T03-Beweisversuchen `T03AnalytischeTests.lean` und `T03ProfilBasis.lean`
    bzw. `T03Bindung.lean` uebernommen und an die Tiefe t angepasst.

    Kein axiom, kein sorry, keine Zusatzvoraussetzungen. -/

/-! ### Vacuitaet der Testklasse (aus T03AnalytischeTests uebernommen) -/

/-- Jede reell-analytische Funktion auf R^3 mit kompaktem Traeger ist
    identisch 0 (Identitaetssatz). -/
theorem test_eq_zero {test : Space → ℝ} (hc : ContDiff ℝ ⊤ test)
    (hs : HasCompactSupport test) : ∀ x, test x = 0 := by
  have han : AnalyticOnNhd ℝ test univ := contDiff_omega_iff_analyticOnNhd.mp hc
  obtain ⟨M, hM⟩ := (hs.isCompact.image (continuous_apply (0 : Fin 3))).bddAbove
  set z : Space := fun _ => M + 1 with hzdef
  have hz2 : z ∉ tsupport test := by
    intro hmem
    have h0 : (M:ℝ) + 1 ≤ M := hM (Set.mem_image_of_mem _ hmem)
    linarith
  have h0 : test =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
    have hopen : (tsupport test)ᶜ ∈ 𝓝 z :=
      (isOpen_compl_iff.mpr (isClosed_tsupport test)).mem_nhds hz2
    filter_upwards [hopen] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact fun x =>
    (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero han
      isPreconnected_univ (Set.mem_univ z) h0)
      (Set.mem_univ x)

/-- Das Nullfeld ist schwache Ableitung eines beliebigen Feldes. -/
theorem weak_zero_gen (F : Space → ℝ) : WeakGradient F (fun _ _ => (0 : ℝ)) := by
  intro i test hc hs
  have hz : ∀ x, test x = (0 : ℝ) := test_eq_zero hc hs
  have hfd : fderiv ℝ test = (0 : Space → Space →L[ℝ] ℝ) := by
    rw [← fderiv_const (0:ℝ)]
    exact congrArg (fderiv ℝ) (funext hz)
  rw [hfd, funext hz]
  simp

/-! ### Das eindimensionale Zelt und das dreidimensionale Produkt
    (aus T03ProfilBasis uebernommen) -/

def tent (t : ℝ) : ℝ := max 0 (1 - |t|)

theorem tent_cont : Continuous tent := by
  unfold tent
  exact continuous_const.max (continuous_const.sub continuous_abs)

theorem tent_zero (t : ℝ) (h : 1 ≤ |t|) : tent t = 0 := by
  unfold tent
  exact max_eq_left (by linarith)

theorem tent_at_zero : tent (0:ℝ) = 1 := by
  unfold tent
  rw [abs_zero, sub_zero]
  exact max_eq_right (by norm_num)

def F : Space → ℝ := fun x => ∏ i : Fin 3, tent (x i)

theorem F_cont : Continuous F :=
  continuous_finsetProd Finset.univ (fun i _ => tent_cont.comp (continuous_apply i))

theorem F_zero_at_origin : F (0:Space) = 1 := by
  have h : ∀ i : Fin 3, tent ((0:Space) i) = 1 := fun i => by
    simp only [Pi.zero_apply]
    exact tent_at_zero
  unfold F
  rw [Finset.prod_congr rfl (fun i _ => h i), Finset.prod_const]
  norm_num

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

/-! ### Das Plateau-Zelt: 1 auf der Einheitsbox, Traeger in der Box [-2,2]^3 -/

def plateau (u : ℝ) : ℝ := max 0 (min 1 (2 - |u|))

theorem plateau_cont : Continuous plateau := by
  unfold plateau
  exact continuous_const.max
    (continuous_const.min (continuous_const.sub continuous_abs))

theorem plateau_nonneg (u : ℝ) : 0 ≤ plateau u := le_max_left _ _

theorem plateau_one (u : ℝ) (h : |u| ≤ 1) : plateau u = 1 := by
  unfold plateau
  rw [min_eq_left (by linarith [abs_nonneg u] : (1:ℝ) ≤ 2 - |u|)]
  exact max_eq_right (by norm_num)

theorem plateau_zero (u : ℝ) (h : 2 ≤ |u|) : plateau u = 0 := by
  unfold plateau
  exact max_eq_left (by
    have hmin : min 1 (2 - |u|) ≤ 2 - |u| := min_le_right _ _
    linarith)

def Theta : Space → ℝ := fun x => ∏ i : Fin 3, plateau (x i)

theorem Theta_cont : Continuous Theta :=
  continuous_finsetProd Finset.univ (fun i _ => plateau_cont.comp (continuous_apply i))

theorem Theta_one (x : Space) (h : ∀ i : Fin 3, |x i| ≤ 1) : Theta x = 1 := by
  rw [Theta, Finset.prod_congr rfl (fun i _ => plateau_one _ (h i)), Finset.prod_const]
  norm_num

theorem Theta_zero_out : ∀ x : Space,
    x ∉ (univ.pi fun _ : Fin 3 => Icc (-2:ℝ) 2) → Theta x = 0 := by
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, x i ∉ Icc (-2:ℝ) 2 := by
    by_contra hall
    refine hx (Set.mem_pi.mpr fun j _ => ?_)
    exact Classical.byContradiction fun h => hall ⟨j, h⟩
  simp only [Set.mem_Icc, not_and_or, not_le] at hi
  have hgt : (2:ℝ) ≤ |x i| := by
    rcases hi with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [Theta]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (plateau_zero _ hgt)

theorem hcsTheta : HasCompactSupport Theta :=
  HasCompactSupport.intro' (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc))
    (isClosed_set_pi (fun _ _ => isClosed_Icc)) Theta_zero_out

/-- Auf dem Traeger des Zeltprofils ist das Plateau identisch 1. -/
theorem Theta_one_of_F_ne (x : Space) (hF : F x ≠ 0) : Theta x = 1 := by
  have h1 : ∀ i : Fin 3, |x i| ≤ 1 := by
    intro i
    by_contra hn
    have hge : (1:ℝ) ≤ |x i| := le_of_not_ge hn
    have h0 : tent (x i) = 0 := tent_zero _ hge
    exact hF (by rw [F]; exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
  exact Theta_one x h1

/-! ### Grundmasse und amplitudenskaliertes Profil
    (Muster aus T03ProfilBasis/T03Bindung, mit Tiefe t als Parameter) -/

def IF : ℝ := ∫ x, F x ^ 2

theorem IF_pos : 0 < IF := by
  unfold IF
  refine integral_pos_of_point (F_cont.pow 2) Fsq_integrable
    (fun x => sq_nonneg (F x)) (0:Space) ?_
  rw [F_zero_at_origin]
  norm_num

theorem IF_ne_zero : IF ≠ 0 := ne_of_gt IF_pos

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

theorem potential_zero (p : Parameters) : potential p 0 = 0 := by
  unfold potential SSZPaper.saturatingPotential
  simp

/-- Amplitude: normSq des skalierten Profils soll e^{-3t} sein. -/
def amp (t : ℝ) : ℝ := Real.sqrt (Real.exp (-(3:ℝ)*t) / IF)

theorem amp_pos (t : ℝ) : 0 < amp t :=
  Real.sqrt_pos.mpr (div_pos (Real.exp_pos _) IF_pos)

theorem amp_sq (t : ℝ) : amp t ^ 2 = Real.exp (-(3:ℝ)*t) / IF :=
  Real.sq_sqrt (div_nonneg (Real.exp_pos _).le IF_pos.le)

def cF (t : ℝ) : Space → ℝ := fun x => amp t * F x

theorem cF_cont (t : ℝ) : Continuous (cF t) :=
  Continuous.const_mul F_cont (amp t)

theorem cFsq_integrable (t : ℝ) :
    Integrable (fun x => amp t ^ 2 * F x ^ 2) volume :=
  Integrable.const_mul Fsq_integrable (amp t ^ 2)

theorem cF_memLp (t : ℝ) : MemLp (cF t) 2 volume := by
  have h : (fun x => cF t x ^ 2) = fun x => amp t ^ 2 * F x ^ 2 := by
    funext x
    simp only [cF]
    ring
  have hint : Integrable (fun x => cF t x ^ 2) volume := by
    rw [h]
    exact cFsq_integrable t
  exact (memLp_two_iff_integrable_sq (cF_cont t).aestronglyMeasurable).mpr hint

def zeroRealProfile : RealProfile where
  f := fun _ => (0 : ℝ)
  grad := fun _ _ => (0 : ℝ)
  fL2 := by simp
  gradL2 := fun _ => by simp
  weak := by intro i test _ _; simp

def scaledProf (t : ℝ) : MatterProfile :=
  ⟨⟨cF t, fun _ _ => (0 : ℝ), cF_memLp t, fun _ => by simp, weak_zero_gen (cF t)⟩,
    zeroRealProfile⟩

theorem density_scaled_eq (t : ℝ) :
    density (scaledProf t) = fun x => amp t ^ 2 * F x ^ 2 := by
  funext x
  simp [density, scaledProf, cF, zeroRealProfile]
  ring

theorem normSq_scaled_eq (t : ℝ) :
    normSq (scaledProf t) = Real.exp (-(3:ℝ)*t) := by
  have hIF : (∫ x, F x ^ 2) = IF := rfl
  unfold normSq
  rw [density_scaled_eq t, integral_const_mul, amp_sq t, hIF]
  field_simp [IF_ne_zero]

theorem normSq_scaled_pos (t : ℝ) : 0 < normSq (scaledProf t) := by
  rw [normSq_scaled_eq t]
  exact Real.exp_pos _

theorem matterGradientSq_scaled (t : ℝ) :
    matterGradientSq (scaledProf t) = fun _ => (0 : ℝ) := by
  funext x
  simp [matterGradientSq, scaledProf, zeroRealProfile]

theorem matterT_scaled_zero (t : ℝ) : matterT (scaledProf t) = 0 := by
  unfold matterT
  rw [matterGradientSq_scaled]
  simp

theorem potamp_cont (p : Parameters) (t : ℝ) :
    Continuous (fun x => potential p (amp t ^ 2 * F x ^ 2)) := by
  have h : ContinuousOn (fun x => potential p (amp t ^ 2 * F x ^ 2)) univ :=
    ContinuousOn.comp (potential_cont_on_nonneg p)
      (continuous_const.mul (F_cont.pow 2)).continuousOn
      (fun x _ => mul_nonneg (sq_nonneg (amp t)) (sq_nonneg (F x)))
  rwa [continuousOn_univ] at h

theorem potamp_int (p : Parameters) (t : ℝ) :
    Integrable (fun x => potential p (amp t ^ 2 * F x ^ 2)) volume := by
  refine Integrable.mono'
    (Integrable.const_mul (cFsq_integrable t) (p.m ^ 2))
    (potamp_cont p t).measurable.aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  have h1 : ‖potential p (amp t ^ 2 * F x ^ 2)‖
      = potential p (amp t ^ 2 * F x ^ 2) :=
    abs_of_nonneg (concrete_potential_nonnegative p _ (by positivity))
  rw [h1]
  exact concrete_potential_upper p _ (by positivity)

theorem density_scaled_integrable (t : ℝ) :
    Integrable (density (scaledProf t)) volume := by
  rw [density_scaled_eq t]
  exact cFsq_integrable t

theorem scaled_flatAdm (p : Parameters) (t : ℝ) :
    FlatAdmissible p (scaledProf t) := by
  have hmeas : Measurable (fun x => potential p (density (scaledProf t) x)) := by
    rw [density_scaled_eq t]
    exact (potamp_cont p t).measurable
  refine ⟨normSq_scaled_pos t, density_scaled_integrable t, ?_, ?_⟩
  · rw [matterGradientSq_scaled]
    exact integrable_zero _ _ volume
  · refine Integrable.mono' (Integrable.const_mul (cFsq_integrable t) (p.m ^ 2))
      hmeas.aestronglyMeasurable (Eventually.of_forall ?_)
    intro x
    have h1 : ‖potential p (density (scaledProf t) x)‖
        = potential p (density (scaledProf t) x) :=
      abs_of_nonneg (concrete_potential_nonnegative p _ (density_nonnegative _ x))
    rw [h1]
    calc potential p (density (scaledProf t) x)
        ≤ p.m ^ 2 * density (scaledProf t) x :=
          concrete_potential_upper p _ (density_nonnegative _ x)
      _ = p.m ^ 2 * (amp t ^ 2 * F x ^ 2) := by simp only [density_scaled_eq t]

/-! ### Das Tieftemperaturfeld: y = -t * Theta, Gradient 0 -/

def well (t : ℝ) : SegmentProfile where
  y := fun x => -t * Theta x
  grad := fun _ _ => (0 : ℝ)
  yL6 := (Continuous.const_mul Theta_cont (-t)).memLp_of_hasCompactSupport
    (HasCompactSupport.intro' (isCompact_univ_pi (fun _ : Fin 3 => isCompact_Icc))
      (isClosed_set_pi (fun _ _ => isClosed_Icc)) (fun x hx => by
        rw [Theta_zero_out x hx]
        simp))
  gradL2 := fun _ => by simp
  weak := weak_zero_gen (fun x => -t * Theta x)

theorem fieldGradientSq_well (t : ℝ) :
    fieldGradientSq (well t) = fun _ => (0 : ℝ) := by
  funext x
  simp [fieldGradientSq, well]

theorem well_y_eq (t : ℝ) (x : Space) (hF : F x ≠ 0) :
    (well t).y x = -t := by
  have hθ := Theta_one_of_F_ne x hF
  simp [well, hθ]

/-- Kopplungslemma: auf dem Traeger von F gilt e^{k*(well t).y} = e^{k*(-t)},
    weil dort Theta = 1; auuserhalb zaehlt nur g = 0. -/
theorem well_exp_mul (t k : ℝ) (g : Space → ℝ)
    (h0 : ∀ x : Space, F x = 0 → g x = 0) :
    (fun x => Real.exp (k * (well t).y x) * g x)
      = (fun x => Real.exp (k * -t) * g x) := by
  funext x
  by_cases hF : F x = 0
  · rw [h0 x hF]
    simp
  · rw [well_y_eq t x hF]

/-! ### Gewichte und Energie am Brunnenpaar -/

theorem weightedNorm_well (t : ℝ) :
    weightedNorm (scaledProf t) (well t) = Real.exp t := by
  have hfun := well_exp_mul t (-4) (density (scaledProf t))
    (fun x hF => by
      simp only [density_scaled_eq t]
      simp [hF])
  have hk : Real.exp ((-4:ℝ) * -t) = Real.exp (4*t) := by
    rw [show (-4:ℝ) * -t = 4 * t by ring]
  have hmass : ∫ x, density (scaledProf t) x = Real.exp (-(3:ℝ)*t) := by
    rw [← normSq_scaled_eq t]
    rfl
  have hexp : Real.exp (4*t) * Real.exp (-(3:ℝ)*t) = Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold weightedNorm
  rw [hfun, hk, integral_const_mul, hmass, hexp]

theorem weightedV_well_le (p : Parameters) (t : ℝ) :
    weightedV p (scaledProf t) (well t) ≤ p.m ^ 2 * Real.exp (-t) := by
  have hfun := well_exp_mul t (-2)
    (fun x => potential p (density (scaledProf t) x))
    (fun x hF => by
      simp only [density_scaled_eq t]
      simp [hF, potential_zero])
  have hk : Real.exp ((-2:ℝ) * -t) = Real.exp (2*t) := by
    rw [show (-2:ℝ) * -t = 2 * t by ring]
  have hmass : ∫ x, density (scaledProf t) x = Real.exp (-(3:ℝ)*t) := by
    rw [← normSq_scaled_eq t]
    rfl
  have hexp : Real.exp (2*t) * Real.exp (-(3:ℝ)*t) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hpotint : Integrable (fun x => potential p (density (scaledProf t) x)) volume := by
    simp only [density_scaled_eq t]
    exact potamp_int p t
  have hpot : ∫ x, potential p (density (scaledProf t) x)
      ≤ p.m ^ 2 * ∫ x, density (scaledProf t) x := by
    have h1 := integral_mono_ae hpotint
      (Integrable.const_mul (density_scaled_integrable t) (p.m ^ 2))
      (Eventually.of_forall (fun x =>
        concrete_potential_upper p _ (density_nonnegative _ x)))
    rw [integral_const_mul] at h1
    exact h1
  unfold weightedV
  rw [hfun, hk, integral_const_mul]
  calc Real.exp (2*t) * ∫ x, potential p (density (scaledProf t) x)
      ≤ Real.exp (2*t) * (p.m ^ 2 * ∫ x, density (scaledProf t) x) :=
        mul_le_mul_of_nonneg_left hpot (Real.exp_pos _).le
    _ = p.m ^ 2 * (Real.exp (2*t) * Real.exp (-(3:ℝ)*t)) := by
        rw [hmass]
        ring
    _ = p.m ^ 2 * Real.exp (-t) := by rw [hexp]

theorem W2_well_zero (p : Parameters) (t : ℝ) : W2 p (well t) = 0 := by
  unfold W2
  rw [fieldGradientSq_well]
  simp

theorem W4_well_zero (p : Parameters) (t : ℝ) : W4 p (well t) = 0 := by
  unfold W4
  rw [fieldGradientSq_well]
  simp

theorem quarticAdmissible_well (p : Parameters) (t : ℝ) :
    QuarticAdmissible p (scaledProf t) (well t) := by
  refine ⟨⟨scaled_flatAdm p t, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [weightedNorm_well]
    exact Real.exp_pos _
  · have hfun := well_exp_mul t (-4) (density (scaledProf t))
      (fun x hF => by
        simp only [density_scaled_eq t]
        simp [hF])
    have hk : Real.exp ((-4:ℝ) * -t) = Real.exp (4*t) := by
      rw [show (-4:ℝ) * -t = 4 * t by ring]
    rw [hfun, hk]
    exact Integrable.const_mul (density_scaled_integrable t) (Real.exp (4*t))
  · have hfun := well_exp_mul t (-2)
      (fun x => potential p (density (scaledProf t) x))
      (fun x hF => by
        simp only [density_scaled_eq t]
        simp [hF, potential_zero])
    have hk : Real.exp ((-2:ℝ) * -t) = Real.exp (2*t) := by
      rw [show (-2:ℝ) * -t = 2 * t by ring]
    rw [hfun, hk]
    have hpi : Integrable (fun x => potential p (density (scaledProf t) x)) volume := by
      simp only [density_scaled_eq t]
      exact potamp_int p t
    exact Integrable.const_mul hpi (Real.exp (2*t))
  · rw [fieldGradientSq_well]
    exact integrable_zero _ _ volume
  · rw [fieldGradientSq_well]
    simp

/-- Das Kollapspaar der Tiefe t als Element der QuarticDomain. -/
def collapse (p : Parameters) (t : ℝ) : QuarticDomain p :=
  ⟨(scaledProf t, well t), quarticAdmissible_well p t⟩

/-- Energieabschaetzung am Kollapspaar: durch (Q^2/4 + m^2) * e^{-t}. -/
theorem energy_collapse_le (p : Parameters) (Q t : ℝ) :
    quarticFunctional p Q (collapse p t)
      ≤ (Q ^ 2 / 4 + p.m ^ 2) * Real.exp (-t) := by
  have hw2 := W2_well_zero p t
  have hw4 := W4_well_zero p t
  have hmt := matterT_scaled_zero t
  have hwn := weightedNorm_well t
  have hwv := weightedV_well_le p t
  have hch : Q ^ 2 / (4 * weightedNorm (scaledProf t) (well t))
      = Q ^ 2 / 4 * Real.exp (-t) := by
    rw [hwn, Real.exp_neg t]
    field_simp
  unfold quarticFunctional quarticEnergy gravityEnergy
  simp only [collapse]
  rw [hch, hmt, hw2, hw4]
  linarith

theorem quartic_functional_nonnegative (p : Parameters) (Q : ℝ)
    (u : QuarticDomain p) : 0 ≤ quarticFunctional p Q u := by
  have hwn : 0 < weightedNorm u.1.1 u.1.2 := u.2.1.2.1
  have hq : 0 ≤ Q ^ 2 / (4 * weightedNorm u.1.1 u.1.2) :=
    div_nonneg (sq_nonneg Q)
      (le_of_lt (mul_pos (by norm_num : (0:ℝ) < 4) hwn))
  unfold quarticFunctional quarticEnergy gravityEnergy
  linarith [hq, matterT_nonnegative u.1.1, weightedV_nonnegative p u.1.1 u.1.2,
    W2_nonnegative p u.1.2, W4_nonnegative p u.1.2]

/-- Fuer jedes eps > 0 gibt es eine zulaessige Konfiguration mit Energie
    unter eps: das formale Infimum ist 0. -/
theorem quartic_functional_arbitrarily_small (p : Parameters) (Q eps : ℝ)
    (heps : 0 < eps) : ∃ u : QuarticDomain p, quarticFunctional p Q u < eps := by
  have hm : (0:ℝ) < p.m ^ 2 := pow_pos p.mPos 2
  have hC : 0 < Q ^ 2 / 4 + p.m ^ 2 :=
    lt_of_lt_of_le hm (le_add_of_nonneg_left (div_nonneg (sq_nonneg Q) (by norm_num)))
  have hu' : 0 < (Q ^ 2 / 4 + p.m ^ 2) / eps := div_pos hC heps
  refine ⟨collapse p (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / eps) + 1), ?_⟩
  have hbound := energy_collapse_le p Q (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / eps) + 1)
  have hsplit : Real.exp (-(Real.log ((Q ^ 2 / 4 + p.m ^ 2) / eps) + 1))
      = ((Q ^ 2 / 4 + p.m ^ 2) / eps)⁻¹ * Real.exp (-1) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / eps)),
      Real.exp_log hu']
  calc quarticFunctional p Q (collapse p (Real.log ((Q ^ 2 / 4 + p.m ^ 2) / eps) + 1))
      ≤ (Q ^ 2 / 4 + p.m ^ 2) * Real.exp (-(Real.log ((Q ^ 2 / 4 + p.m ^ 2) / eps) + 1)) :=
        hbound
    _ = (Q ^ 2 / 4 + p.m ^ 2) * (((Q ^ 2 / 4 + p.m ^ 2) / eps)⁻¹ * Real.exp (-1)) := by
        rw [hsplit]
    _ = eps * Real.exp (-1) := by field_simp
    _ < eps := by
      have h1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      have h2 := mul_lt_mul_of_pos_left h1 heps
      rwa [mul_one] at h2

theorem nonempty_quarticDomain (p : Parameters) : Nonempty (QuarticDomain p) :=
  ⟨collapse p 0⟩

#print axioms test_eq_zero
#print axioms weak_zero_gen
#print axioms tent_cont
#print axioms tent_zero
#print axioms tent_at_zero
#print axioms F_cont
#print axioms F_zero_at_origin
#print axioms F_zero_out
#print axioms hcsFsq
#print axioms Fsq_integrable
#print axioms volume_box_pos
#print axioms integral_pos_of_point
#print axioms plateau_cont
#print axioms plateau_nonneg
#print axioms plateau_one
#print axioms plateau_zero
#print axioms Theta_cont
#print axioms Theta_one
#print axioms Theta_zero_out
#print axioms hcsTheta
#print axioms Theta_one_of_F_ne
#print axioms IF_pos
#print axioms IF_ne_zero
#print axioms potential_cont_on_nonneg
#print axioms potential_zero
#print axioms amp_pos
#print axioms amp_sq
#print axioms cF_cont
#print axioms cFsq_integrable
#print axioms cF_memLp
#print axioms density_scaled_eq
#print axioms normSq_scaled_eq
#print axioms normSq_scaled_pos
#print axioms matterGradientSq_scaled
#print axioms matterT_scaled_zero
#print axioms potamp_cont
#print axioms potamp_int
#print axioms density_scaled_integrable
#print axioms scaled_flatAdm
#print axioms fieldGradientSq_well
#print axioms well_y_eq
#print axioms well_exp_mul
#print axioms weightedNorm_well
#print axioms weightedV_well_le
#print axioms W2_well_zero
#print axioms W4_well_zero
#print axioms quarticAdmissible_well
#print axioms energy_collapse_le
#print axioms quartic_functional_nonnegative
#print axioms quartic_functional_arbitrarily_small
#print axioms nonempty_quarticDomain
