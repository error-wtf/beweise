import SSZPaperAll
import T03ProfilBasis

/-! T03 Beweisversuch 7 (Kategorie a, neuer Teilbeweis):
    Strenge Bindung im flachen und im Cap-Modell.

    Das Basiprofil aus T03ProfilBasis wird amplitudenskaliert
    (c = sqrt(Q / (2 m I_F))), so dass `normSq = Q / (2 m)` gilt. Wegen der
    Vacuitaet der Testklasse ist der Gradient 0, also `matterT = 0`, und die
    strenge Potentialungleichung (`matterV < m^2 * normSq`) liefert

      E_Q(f) = Q^2/(4I) + matterV < m*Q/2 + m^2*(Q/(2m)) = m*Q.

    Bewiesen: `flat_binding` (fuer jede Ladung ein flaches Profil mit Energie
    echt unter m*Q) und `cap_binding` (fuer jede Kappe cap >= 0 und jede
    Ladung ein Cap-Profil mit Energie echt unter m*Q). Das ist genau die
    zweite Hypothese von `cap_existence_from_compactness`.

    Kein axiom, kein sorry, keine Zusatzvoraussetzungen in den Aussagen. -/

set_option autoImplicit false

noncomputable section

namespace T03Bindung

open MeasureTheory Set Filter
open scoped Topology BigOperators
open SSZPaper.Analytic

/-- Masse des Basiprofils aus T03ProfilBasis. -/
noncomputable def IF : ℝ := normSq T03ProfilBasis.prof

theorem IF_pos : 0 < IF := T03ProfilBasis.normSq_prof_pos

/-- Amplitude der Skalierung: c = sqrt(Q / (2 m I_F)). -/
noncomputable def amp (p : Parameters) (Q : ℝ) : ℝ :=
  Real.sqrt (Q / (2 * p.m * IF))

theorem amp_pos (p : Parameters) (Q : ℝ) (hQ : 0 < Q) : 0 < amp p Q := by
  have hm := p.mPos
  exact Real.sqrt_pos.mpr (div_pos hQ (mul_pos (by linarith : (0:ℝ) < 2 * p.m) IF_pos))

theorem amp_sq (p : Parameters) (Q : ℝ) (hQ : 0 < Q) :
    amp p Q ^ 2 = Q / (2 * p.m * IF) := by
  exact Real.sq_sqrt (div_nonneg hQ.le (mul_nonneg (by linarith [p.mPos] : (0:ℝ) ≤ 2 * p.m) IF_pos.le))

/-- Das amplitudenskalierte Feld. -/
noncomputable def cF (p : Parameters) (Q : ℝ) : Space → ℝ :=
  fun x => amp p Q * T03ProfilBasis.F x

theorem cF_cont (p : Parameters) (Q : ℝ) : Continuous (cF p Q) :=
  Continuous.const_mul T03ProfilBasis.F_cont (amp p Q)

theorem cFsq_integrable (p : Parameters) (Q : ℝ) :
    Integrable (fun x => amp p Q ^ 2 * T03ProfilBasis.F x ^ 2) volume :=
  Integrable.const_mul T03ProfilBasis.Fsq_integrable (amp p Q ^ 2)

theorem cF_memLp (p : Parameters) (Q : ℝ) : MemLp (cF p Q) 2 volume := by
  have h : (fun x => cF p Q x ^ 2)
      = fun x => amp p Q ^ 2 * T03ProfilBasis.F x ^ 2 := by
    funext x
    simp only [cF]
    ring
  have hint : Integrable (fun x => cF p Q x ^ 2) volume := by
    rw [h]
    exact cFsq_integrable p Q
  exact (memLp_two_iff_integrable_sq (cF_cont p Q).aestronglyMeasurable).mpr hint

/-- Das skalierte Profil. -/
noncomputable def scaledProf (p : Parameters) (Q : ℝ) : MatterProfile :=
  ⟨⟨cF p Q, fun _ _ => (0 : ℝ), cF_memLp p Q, fun _ => by simp,
      T03Tests.weak_zero (cF p Q)⟩,
    T03ProfilBasis.imProf⟩

theorem density_scaled_eq (p : Parameters) (Q : ℝ) :
    density (scaledProf p Q) = fun x => amp p Q ^ 2 * T03ProfilBasis.F x ^ 2 := by
  funext x
  simp [density, scaledProf, cF, T03ProfilBasis.imProf]
  ring

theorem normSq_scaled_pos (p : Parameters) (Q : ℝ) (hQ : 0 < Q) :
    0 < normSq (scaledProf p Q) := by
  have hIFint : 0 < ∫ x : Space, T03ProfilBasis.F x ^ 2 := by
    have h := T03ProfilBasis.normSq_prof_pos
    unfold normSq at h
    rw [T03ProfilBasis.density_prof_eq] at h
    exact h
  unfold normSq
  simp only [density_scaled_eq]
  rw [integral_const_mul (amp p Q ^ 2) (fun x => T03ProfilBasis.F x ^ 2)]
  exact mul_pos (pow_pos (amp_pos p Q hQ) 2) hIFint

theorem normSq_scaled_eq (p : Parameters) (Q : ℝ) (hQ : 0 < Q) :
    normSq (scaledProf p Q) = Q / (2 * p.m) := by
  unfold normSq
  simp only [density_scaled_eq]
  rw [integral_const_mul (amp p Q ^ 2) (fun x => T03ProfilBasis.F x ^ 2)]
  have hIF : (∫ x : Space, T03ProfilBasis.F x ^ 2) = IF := by
    unfold IF normSq
    rw [T03ProfilBasis.density_prof_eq]
  rw [hIF, amp_sq p Q hQ]
  have hne : IF ≠ 0 := ne_of_gt IF_pos
  field_simp

theorem potamp_cont (p : Parameters) (Q : ℝ) :
    Continuous (fun x => potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)) := by
  have h : ContinuousOn (fun x => potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)) univ :=
    ContinuousOn.comp (T03ProfilBasis.potential_cont_on_nonneg p)
      (continuous_const.mul (T03ProfilBasis.F_cont.pow 2)).continuousOn
      (fun x _ => mul_nonneg (sq_nonneg (amp p Q)) (sq_nonneg (T03ProfilBasis.F x)))
  rwa [continuousOn_univ] at h

theorem hpotamp_int (p : Parameters) (Q : ℝ) :
    Integrable (fun x => potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)) volume := by
  refine Integrable.mono'
    (Integrable.const_mul
      (Integrable.const_mul T03ProfilBasis.Fsq_integrable (amp p Q ^ 2)) (p.m ^ 2))
    (potamp_cont p Q).measurable.aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  have h1 : ‖potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)‖
      = potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2) :=
    abs_of_nonneg (concrete_potential_nonnegative p _ (by positivity))
  rw [h1]
  exact concrete_potential_upper p _ (by positivity)

theorem scaled_flatAdm (p : Parameters) (Q : ℝ) (hQ : 0 < Q) :
    FlatAdmissible p (scaledProf p Q) := by
  have hmeas : Measurable (fun x => potential p (density (scaledProf p Q) x)) := by
    simp only [density_scaled_eq]
    exact (potamp_cont p Q).measurable
  refine ⟨normSq_scaled_pos p Q hQ, ?_, ?_, ?_⟩
  · simp only [density_scaled_eq]
    exact cFsq_integrable p Q
  · have h0 : matterGradientSq (scaledProf p Q) = fun _ => (0 : ℝ) := by
      funext x
      simp [matterGradientSq, scaledProf, T03ProfilBasis.imProf]
    rw [h0]
    exact integrable_zero _ _ volume
  · refine Integrable.mono'
      (Integrable.const_mul
        (Integrable.const_mul T03ProfilBasis.Fsq_integrable (amp p Q ^ 2)) (p.m ^ 2))
      hmeas.aestronglyMeasurable (Eventually.of_forall ?_)
    intro x
    have h1 : ‖potential p (density (scaledProf p Q) x)‖
        = potential p (density (scaledProf p Q) x) :=
      abs_of_nonneg (concrete_potential_nonnegative p _ (density_nonnegative _ x))
    rw [h1]
    calc potential p (density (scaledProf p Q) x)
        ≤ p.m ^ 2 * density (scaledProf p Q) x :=
          concrete_potential_upper p _ (density_nonnegative _ x)
      _ = p.m ^ 2 * (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2) := by
          simp only [density_scaled_eq]

/-- Strenge Potentialabschaetzung am skalierten Profil. -/
theorem matterV_scaled_lt (p : Parameters) (Q : ℝ) (hQ : 0 < Q) :
    matterV p (scaledProf p Q) < p.m ^ 2 * normSq (scaledProf p Q) := by
  unfold matterV normSq
  simp only [density_scaled_eq]
  have hgc : Continuous (fun x : Space =>
      p.m ^ 2 * (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)
        - potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)) :=
    (continuous_const.mul (continuous_const.mul (T03ProfilBasis.F_cont.pow 2))).sub
      (potamp_cont p Q)
  have hg2i : Integrable (fun x : Space =>
      p.m ^ 2 * (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)
        - potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)) volume :=
    (Integrable.const_mul
      (Integrable.const_mul T03ProfilBasis.Fsq_integrable (amp p Q ^ 2)) (p.m ^ 2)).sub
      (hpotamp_int p Q)
  have hg2nn : ∀ x : Space, 0 ≤
      p.m ^ 2 * (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)
        - potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2) := by
    intro x
    have h := concrete_potential_upper p
      (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2) (by positivity)
    linarith
  have hzero : 0 < p.m ^ 2 * (amp p Q ^ 2 * T03ProfilBasis.F (0:Space) ^ 2)
      - potential p (amp p Q ^ 2 * T03ProfilBasis.F (0:Space) ^ 2) := by
    rw [T03ProfilBasis.F_zero_at_origin]
    have h := T03ProfilBasis.potential_lt_upper p (amp p Q ^ 2) (pow_pos (amp_pos p Q hQ) 2)
    norm_num
    linarith
  have hint2 : 0 < ∫ x : Space,
      p.m ^ 2 * (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)
        - potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2) :=
    T03ProfilBasis.integral_pos_of_point hgc hg2i hg2nn (0:Space) hzero
  have hintfg : (∫ x : Space,
      p.m ^ 2 * (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)
        - potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2))
      = (∫ x : Space, p.m ^ 2 * (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2))
        - (∫ x : Space, potential p (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)) :=
    integral_sub
      (Integrable.const_mul
        (Integrable.const_mul T03ProfilBasis.Fsq_integrable (amp p Q ^ 2)) (p.m ^ 2))
      (hpotamp_int p Q)
  have hconst : (∫ x : Space, p.m ^ 2 * (amp p Q ^ 2 * T03ProfilBasis.F x ^ 2))
      = p.m ^ 2 * (∫ x : Space, amp p Q ^ 2 * T03ProfilBasis.F x ^ 2) :=
    integral_const_mul (p.m ^ 2) (fun x => amp p Q ^ 2 * T03ProfilBasis.F x ^ 2)
  linarith [hint2, hintfg, hconst]

/-- Strenge Bindung im flachen Modell: fuer jede positive Ladung existiert
    ein zulaessiges Profil mit Energie echt unter m*Q. -/
theorem flat_binding (p : Parameters) (Q : ℝ) (hQ : 0 < Q) :
    ∃ f : FlatDomain p, flatFunctional p Q f < p.m * Q :=
  ⟨⟨scaledProf p Q, scaled_flatAdm p Q hQ⟩, by
    have hQ0 : Q ≠ 0 := hQ.ne'
    have hm0 : p.m ≠ 0 := ne_of_gt p.mPos
    have hT0 : matterT (scaledProf p Q) = 0 := by
      unfold matterT
      have h0 : matterGradientSq (scaledProf p Q) = fun _ => (0 : ℝ) := by
        funext x
        simp [matterGradientSq, scaledProf, T03ProfilBasis.imProf]
      rw [h0]
      simp
    have hnorm : p.m ^ 2 * (Q / (2 * p.m)) = p.m * Q / 2 := by
      field_simp
    have hcharge : Q ^ 2 / (4 * (Q / (2 * p.m))) = p.m * Q / 2 := by
      field_simp
      ring
    have hv := matterV_scaled_lt p Q hQ
    rw [normSq_scaled_eq p Q hQ] at hv
    unfold flatFunctional flatEnergy
    rw [normSq_scaled_eq p Q hQ, hT0, hcharge]
    linarith⟩

/-- Strenge Bindung im Cap-Modell: fuer jede Kappe cap ≥ 0 und jede positive
    Ladung existiert ein zulaessiges Cap-Profil mit Energie echt unter m*Q.
    (Zweite Hypothese von `cap_existence_from_compactness`.) -/
theorem cap_binding (p : Parameters) (cap Q : ℝ) (hc : 0 ≤ cap) (hQ : 0 < Q) :
    ∃ u : CapDomain p cap, capFunctional p cap Q u < p.m * Q := by
  obtain ⟨f, hf⟩ := flat_binding p Q hQ
  exact ⟨SSZPaper.Analytic.flatToCap p cap hc f,
    by rw [SSZPaper.Analytic.flatToCap_energy]; exact hf⟩

end T03Bindung

#print axioms T03Bindung.flat_binding
#print axioms T03Bindung.cap_binding
#print axioms T03Bindung.IF_pos
#print axioms T03Bindung.amp_pos
#print axioms T03Bindung.amp_sq
#print axioms T03Bindung.cF_cont
#print axioms T03Bindung.cFsq_integrable
#print axioms T03Bindung.cF_memLp
#print axioms T03Bindung.density_scaled_eq
#print axioms T03Bindung.normSq_scaled_pos
#print axioms T03Bindung.normSq_scaled_eq
#print axioms T03Bindung.potamp_cont
#print axioms T03Bindung.hpotamp_int
#print axioms T03Bindung.scaled_flatAdm
#print axioms T03Bindung.matterV_scaled_lt
