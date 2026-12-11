import korrektur.M1Skalierung

/-! T02 in der korrigierten Implementierung (beabsichtigtes Modell M1):
    UnboundedGravityCollapseTarget p für alle Parameter p – mit echten Gradienten.

    Herleitung (Ebene A, vollständiger Beweis): M1/HERLEITUNGEN/M1_T02_Kollaps.md.
    Familie (Analytik: Codex, Morrey_und_Zielanalyse.md; Formalisierung neu):
      R = e^{-t},  h_t(x) = h(x/R),  y_t(x) = -t · Θ(x/R),
    mit glattem kompakt getragenem h (h(0) = 1) und glattem kompakt getragenem Θ mit Θ = 1 auf dem
    Träger von h. Gradienten sind die klassischen (= schwachen) Gradienten. Es gilt exakt
      J = weightedNorm = R³ e^{4t} A = e^{t} A,   T = R T_h = e^{-t} T_h,
      V = R³ e^{2t} V_h = e^{-t} V_h,              W₂ = t² R T_Θ/(8πG) = t² e^{-t} T_Θ/(8πG),
    also gravityEnergy = Q²/(4 e^{t} A) + e^{-t}(T_h + V_h) + t² e^{-t} T_Θ/(8πG) → 0 (t → ∞).
    Jedes Glied ist echt (keine totalisierten Integrale: alle Integranden stetig kompakt getragen),
    die Energie ist für Q > 0 strikt positiv (Brücke gravity_energy_strict_positive), das Infimum
    also 0 und wird nicht angenommen. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology BigOperators

namespace SSZ.M1

/-- Glatte kompakt getragene Lapse-Funktion mit ihrem klassischen Gradienten als Segmentprofil. -/
def smoothSegmentProfile (y : Space → ℝ) (hy : ContDiff ℝ ∞ y) (hs : HasCompactSupport y) :
    SegmentProfile where
  y := y
  grad := partialD y
  yL6 := continuous_memLp_of_compact hy.continuous hs 6
  gradL2 i := continuous_memLp_of_compact (partial_cont hy i) (partial_hasCompactSupport hs i) 2
  weak := classical_weak hy

/-- Daten der Kollapsfamilie: Materiehüllfunktion h und Lapse-Hülle Θ. -/
structure KollapsDaten where
  /-- glatte kompakt getragene Hüllfunktion des Materieprofils -/
  h : Space → ℝ
  /-- glatte kompakt getragene Hülle der Lapse-Funktion -/
  Θ : Space → ℝ
  hSmooth : ContDiff ℝ ∞ h
  hSupp : HasCompactSupport h
  hEins : h 0 = 1
  ΘSmooth : ContDiff ℝ ∞ Θ
  ΘSupp : HasCompactSupport Θ
  /-- Θ ist gleich 1 überall, wo h nicht verschwindet -/
  ΘEins : ∀ z, h z ≠ 0 → Θ z = 1

section Hilfen

theorem hasCompactSupport_const_mul {u : Space → ℝ} (hs : HasCompactSupport u) (a : ℝ) :
    HasCompactSupport (fun x => a * u x) := by
  refine HasCompactSupport.intro' (K := tsupport u) hs.isCompact (isClosed_tsupport u) ?_
  intro x hx
  rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]

/-- Das Potential verschwindet in 0 (aus den punktuellen Schranken 0 ≤ V ≤ m²·u). -/
theorem potential_zero (p : Parameters) : potential p 0 = 0 := by
  have h1 := concrete_potential_lower p 0 (le_refl 0)
  have h2 := concrete_potential_upper p 0 (le_refl 0)
  simp only [mul_zero] at h1 h2
  exact le_antisymm h2 h1

/-- Stetigkeit von x ↦ potential p (g x)² für stetiges g. -/
theorem continuous_potential_sq (p : Parameters) {g : Space → ℝ} (hg : Continuous g) :
    Continuous (fun x => potential p (g x ^ 2)) := by
  have h : ContinuousOn (fun x => potential p (g x ^ 2)) univ :=
    (potential_cont_on_nonneg p).comp (hg.pow 2).continuousOn
      (fun x _ => Set.mem_Ici.mpr (sq_nonneg _))
  exact continuousOn_univ.mp h

end Hilfen

/-- Gestrecktes Materieprofil h(x/R) mit seinem echten (klassischen = schwachen) Gradienten. -/
noncomputable def kollapsMatter (D : KollapsDaten) (R : ℝ) (hR : 0 < R) : MatterProfile :=
  bumpMatter (fun x => D.h (R⁻¹ • x)) (contDiff_comp_smul D.hSmooth R⁻¹)
    (hasCompactSupport_comp_smul D.hSupp (inv_ne_zero hR.ne'))

/-- Segmentprofil y(x) = a · Θ(x/R) mit seinem echten (klassischen = schwachen) Gradienten. -/
noncomputable def kollapsSegment (D : KollapsDaten) (R : ℝ) (hR : 0 < R) (a : ℝ) : SegmentProfile :=
  smoothSegmentProfile (fun x => a * D.Θ (R⁻¹ • x))
    (contDiff_const.mul (contDiff_comp_smul D.ΘSmooth R⁻¹))
    (hasCompactSupport_const_mul (hasCompactSupport_comp_smul D.ΘSupp (inv_ne_zero hR.ne')) a)

/-! ### Exakte Energieidentitäten der Familie -/

theorem kollapsMatter_density (D : KollapsDaten) {R : ℝ} (hR : 0 < R) :
    density (kollapsMatter D R hR) = fun x => D.h (R⁻¹ • x) ^ 2 :=
  bumpMatter_density _ _ _

theorem kollapsMatter_gradientSq (D : KollapsDaten) {R : ℝ} (hR : 0 < R) :
    matterGradientSq (kollapsMatter D R hR) = gradSq (fun x => D.h (R⁻¹ • x)) :=
  bumpMatter_gradientSq _ _ _

theorem kollapsSegment_y (D : KollapsDaten) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    (kollapsSegment D R hR a).y = fun x => a * D.Θ (R⁻¹ • x) := rfl

theorem kollapsSegment_fieldGradientSq (D : KollapsDaten) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    fieldGradientSq (kollapsSegment D R hR a) = gradSq (fun x => a * D.Θ (R⁻¹ • x)) := rfl

/-- Norm: ∫ |h(x/R)|² dx = R³ ∫ |h|² dx. -/
theorem kollapsMatter_normSq (D : KollapsDaten) {R : ℝ} (hR : 0 < R) :
    normSq (kollapsMatter D R hR) = R^3 * ∫ x, D.h x ^ 2 := by
  rw [normSq, kollapsMatter_density, integral_sq_comp_smul hR]

/-- Kinetische Energie: ∫ |D h(x/R)|² dx = R ∫ |Dh|² dx. -/
theorem kollapsMatter_matterT (D : KollapsDaten) {R : ℝ} (hR : 0 < R) :
    matterT (kollapsMatter D R hR) = R * ∫ x, gradSq D.h x := by
  rw [matterT, kollapsMatter_gradientSq]
  exact integral_gradSq_comp_smul D.hSmooth hR

/-- Die Lapse-Hülle Θ ist auf dem Träger von h gleich 1; deshalb ist die gewichtete Norm exakt
    R³ e^{-4a} ∫|h|². -/
theorem kollaps_weightedNorm (D : KollapsDaten) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    weightedNorm (kollapsMatter D R hR) (kollapsSegment D R hR a)
      = R^3 * Real.exp (-4*a) * ∫ x, D.h x ^ 2 := by
  rw [weightedNorm, kollapsSegment_y, kollapsMatter_density]
  show ∫ x, Real.exp (-4 * (a * D.Θ (R⁻¹ • x))) * D.h (R⁻¹ • x) ^ 2 = _
  have e : ∀ x, Real.exp (-4 * (a * D.Θ (R⁻¹ • x))) * D.h (R⁻¹ • x) ^ 2
      = Real.exp (-4*a) * (D.h (R⁻¹ • x)) ^ 2 := by
    intro x
    by_cases hz : D.h (R⁻¹ • x) = 0
    · simp [hz]
    · rw [D.ΘEins _ hz]
      ring
  rw [funext e, integral_const_mul, integral_sq_comp_smul hR]
  ring

/-- Gewichtete potentielle Energie: R³ e^{-2a} ∫ V(h²). -/
theorem kollaps_weightedV (p : Parameters) (D : KollapsDaten) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    weightedV p (kollapsMatter D R hR) (kollapsSegment D R hR a)
      = R^3 * Real.exp (-2*a) * ∫ x, potential p (D.h x ^ 2) := by
  rw [weightedV, kollapsSegment_y, kollapsMatter_density]
  show ∫ x, Real.exp (-2 * (a * D.Θ (R⁻¹ • x))) * potential p (D.h (R⁻¹ • x) ^ 2) = _
  have e : ∀ x, Real.exp (-2 * (a * D.Θ (R⁻¹ • x))) * potential p (D.h (R⁻¹ • x) ^ 2)
      = Real.exp (-2*a) * potential p (D.h (R⁻¹ • x) ^ 2) := by
    intro x
    by_cases hz : D.h (R⁻¹ • x) = 0
    · simp [hz, potential_zero p]
    · rw [D.ΘEins _ hz]
      ring
  rw [funext e, integral_const_mul, show ∫ x, potential p (D.h (R⁻¹ • x) ^ 2)
      = R^3 * ∫ x, potential p (D.h x ^ 2) from integral_scale hR (fun x => potential p (D.h x ^ 2))]
  ring

theorem kollaps_W2 (p : Parameters) (D : KollapsDaten) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    W2 p (kollapsSegment D R hR a) = (a^2 * R * ∫ x, gradSq D.Θ x) / (8*Real.pi*p.G) := by
  rw [W2, kollapsSegment_fieldGradientSq]
  simp only [gradSq_const_mul (contDiff_comp_smul D.ΘSmooth R⁻¹) a]
  rw [integral_const_mul, integral_gradSq_comp_smul D.ΘSmooth hR]
  ring

/-- Zulässigkeit: jedes Paar der Familie liegt in der Gravitationsdomäne. -/
theorem kollaps_admissible (p : Parameters) (D : KollapsDaten) {R : ℝ} (hR : 0 < R) (a : ℝ) :
    GravityAdmissible p (kollapsMatter D R hR) (kollapsSegment D R hR a) := by
  have hb : ContDiff ℝ ∞ (fun x => D.h (R⁻¹ • x)) := contDiff_comp_smul D.hSmooth R⁻¹
  have hsH : HasCompactSupport (fun x => D.h (R⁻¹ • x)) :=
    hasCompactSupport_comp_smul D.hSupp (inv_ne_zero hR.ne')
  have hΘb : ContDiff ℝ ∞ (fun x => a * D.Θ (R⁻¹ • x)) :=
    contDiff_const.mul (contDiff_comp_smul D.ΘSmooth R⁻¹)
  have hsY : HasCompactSupport (fun x => a * D.Θ (R⁻¹ • x)) :=
    hasCompactSupport_const_mul (hasCompactSupport_comp_smul D.ΘSupp (inv_ne_zero hR.ne')) a
  have hpos : 0 < ∫ x, (fun x => D.h (R⁻¹ • x)) x ^ 2 := by
    show 0 < ∫ x, (D.h (R⁻¹ • x))^2
    rw [integral_sq_comp_smul hR]
    have := integral_square_pos D.hSmooth.continuous D.hSupp D.hEins
    positivity
  refine ⟨flatAdmissible_bump p _ hb hsH hpos, ?_, ?_, ?_, ?_⟩
  · rw [kollaps_weightedNorm D hR]
    have := integral_square_pos D.hSmooth.continuous D.hSupp D.hEins
    positivity
  · rw [kollapsSegment_y, kollapsMatter_density]
    show Integrable (fun x => Real.exp (-4 * (a * D.Θ (R⁻¹ • x))) * (D.h (R⁻¹ • x)) ^ 2)
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul hΘb.continuous)).mul (hb.continuous.pow 2))
    · have hsHH : HasCompactSupport
          ((fun x => D.h (R⁻¹ • x)) * (fun x => D.h (R⁻¹ • x))) :=
        hsH.mul_right (f' := (fun x => D.h (R⁻¹ • x)))
      simp only [pow_two]
      exact hsHH.mul_left
  · rw [kollapsSegment_y, kollapsMatter_density]
    show Integrable (fun x => Real.exp (-2 * (a * D.Θ (R⁻¹ • x)))
        * potential p (D.h (R⁻¹ • x) ^ 2))
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_const.mul hΘb.continuous)).mul
        (continuous_potential_sq p hb.continuous))
    · have hsP : HasCompactSupport (fun x => potential p (D.h (R⁻¹ • x) * D.h (R⁻¹ • x))) := by
        refine HasCompactSupport.intro' (K := tsupport (fun x => D.h (R⁻¹ • x))) hsH.isCompact
          (isClosed_tsupport _) ?_
        intro x hx
        rw [image_eq_zero_of_notMem_tsupport hx]
        simp [potential_zero p]
      simp only [pow_two]
      exact hsP.mul_left
  · rw [kollapsSegment_fieldGradientSq]
    exact gradSq_integrable hΘb hsY

/-- Exakte Energie der Familie (für R > 0, Amplitude a, Ladung Q). -/
theorem kollaps_energy (p : Parameters) (D : KollapsDaten) {R : ℝ} (hR : 0 < R) (a Q : ℝ) :
    gravityEnergy p Q (kollapsMatter D R hR) (kollapsSegment D R hR a)
      = Q^2/(4 * (R^3 * Real.exp (-4*a) * (∫ x, D.h x ^ 2)))
        + R * (∫ x, gradSq D.h x)
        + R^3 * Real.exp (-2*a) * (∫ x, potential p (D.h x ^ 2))
        + (a^2 * R * (∫ x, gradSq D.Θ x)) / (8*Real.pi*p.G) := by
  unfold gravityEnergy
  rw [kollaps_weightedNorm D hR, kollapsMatter_matterT D hR, kollaps_weightedV p D hR,
    kollaps_W2 p D hR]

/-- Energie der Familie für R = e^{-t}, a = -t (Skalierung von Codex). -/
theorem kollaps_energy_exp (p : Parameters) (D : KollapsDaten) (Q t : ℝ) :
    gravityEnergy p Q (kollapsMatter D (Real.exp (-t)) (Real.exp_pos _))
        (kollapsSegment D (Real.exp (-t)) (Real.exp_pos _) (-t))
      = Q^2/(4*(Real.exp t * (∫ x, D.h x ^ 2)))
        + Real.exp (-t) * (∫ x, gradSq D.h x)
        + Real.exp (-t) * (∫ x, potential p (D.h x ^ 2))
        + t^2 * Real.exp (-t) * (∫ x, gradSq D.Θ x) / (8*Real.pi*p.G) := by
  rw [kollaps_energy]
  have h3 : Real.exp (-t)^3 = Real.exp (-(3*t)) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have h34 : Real.exp (-(3*t)) * Real.exp (4*t) = Real.exp t := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h32 : Real.exp (-(3*t)) * Real.exp (2*t) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hsq : (-t)^2 = t^2 := by ring
  rw [h3, hsq]
  simp only [neg_mul, mul_neg, neg_neg]
  rw [h34, h32]

/-- GEGENPROBE (Konsistenz mit den ungewichteten Termen): Für Skala R = 1 und Amplitude a = 0
    (Vakuum-Segment) ist die Gravitationsenergie des Paares exakt die flache Energie des Profils,
    direkt aus den Definitionen von flatEnergy und den exakten Identitäten der Familie. -/
theorem kollaps_energy_flat (p : Parameters) (D : KollapsDaten) (Q : ℝ) :
    gravityEnergy p Q (kollapsMatter D 1 one_pos) (kollapsSegment D 1 one_pos 0)
      = flatEnergy p Q (kollapsMatter D 1 one_pos) := by
  rw [kollaps_energy p D one_pos 0 Q]
  have e1 : normSq (kollapsMatter D 1 one_pos) = ∫ x, D.h x ^ 2 := by
    rw [kollapsMatter_normSq D one_pos]
    ring
  have e2 : matterT (kollapsMatter D 1 one_pos) = ∫ x, gradSq D.h x := by
    rw [kollapsMatter_matterT D one_pos]
    ring
  have e3 : matterV p (kollapsMatter D 1 one_pos) = ∫ x, potential p (D.h x ^ 2) := by
    rw [matterV, kollapsMatter_density D one_pos]
    have hf : (fun x => potential p ((fun x => D.h ((1:ℝ)⁻¹ • x)) x ^ 2))
        = (fun x => potential p (D.h x ^ 2)) := by
      funext x
      have h1 : (1:ℝ)⁻¹ • x = x := by simp
      show potential p (D.h ((1:ℝ)⁻¹ • x) ^ 2) = potential p (D.h x ^ 2)
      rw [h1]
    rw [hf]
  unfold flatEnergy
  rw [e1, e2, e3]
  simp

/-- Konkrete Daten: h = Bump mit Radien 1/2 < 1 um 0; Θ = Bump mit Radien 1 < 2 um 0
    (Θ = 1 auf der abgeschlossenen Kugel mit Radius 1, also auf dem Träger von h). -/
noncomputable def hBump : ContDiffBump (0 : Space) := ⟨1/2, 1, by norm_num, by norm_num⟩

noncomputable def ΘBump : ContDiffBump (0 : Space) := ⟨1, 2, by norm_num, by norm_num⟩

noncomputable def kollapsDaten : KollapsDaten where
  h := hBump
  Θ := ΘBump
  hSmooth := hBump.contDiff (n := ⊤)
  hSupp := hBump.hasCompactSupport
  hEins := hBump.one_of_mem_closedBall (by simp [hBump])
  ΘSmooth := ΘBump.contDiff (n := ⊤)
  ΘSupp := ΘBump.hasCompactSupport
  ΘEins := by
    intro z hz
    refine ContDiffBump.one_of_mem_closedBall (f := ΘBump) (c := (0 : Space)) ?_
    have hmem : z ∈ Function.support (hBump : Space → ℝ) := Function.mem_support.mpr hz
    rw [hBump.support_eq] at hmem
    show z ∈ Metric.closedBall (0 : Space) 1
    have hm : z ∈ Metric.ball (0 : Space) 1 := hmem
    exact Metric.mem_closedBall.mpr (Metric.mem_ball.mp hm).le

/-- T02 (M1): Unbeschränkter Gravitationskollaps mit echten Gradienten. -/
theorem unbounded_gravity_collapse (p : Parameters) : UnboundedGravityCollapseTarget p := by
  obtain ⟨D⟩ : Nonempty KollapsDaten := ⟨kollapsDaten⟩
  have hApos : 0 < ∫ x, D.h x ^ 2 := integral_square_pos D.hSmooth.continuous D.hSupp D.hEins
  apply collapse_target_from_sequence p (fun Q n =>
    ⟨(kollapsMatter D (Real.exp (-(n:ℝ))) (Real.exp_pos _),
      kollapsSegment D (Real.exp (-(n:ℝ))) (Real.exp_pos _) (-(n:ℝ))),
      kollaps_admissible p D (Real.exp_pos _) _⟩)
  intro Q hQ
  set A := ∫ x, D.h x ^ 2 with hAdef
  set Th := ∫ x, gradSq D.h x with hThdef
  set Vh := ∫ x, potential p (D.h x ^ 2) with hVhdef
  set TΘ := ∫ x, gradSq D.Θ x with hTΘdef
  have e1 : ∀ t : ℝ, Q^2/(4*(Real.exp t * A)) = (Q^2/(4*A)) * Real.exp (-t) := by
    intro t
    rw [Real.exp_neg]
    have hA0 : A ≠ 0 := ne_of_gt hApos
    have hE0 : Real.exp t ≠ 0 := Real.exp_ne_zero t
    field_simp
  have hz : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 (0:ℝ)) :=
    Real.tendsto_exp_neg_atTop_nhds_zero
  have h2 : Tendsto (fun t : ℝ => t^2 * Real.exp (-t)) atTop (𝓝 (0:ℝ)) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hlim0 : Tendsto (fun t : ℝ => (Q^2/(4*A)) * Real.exp (-t)
      + (Th * Real.exp (-t) + (Vh * Real.exp (-t) + (TΘ/(8*Real.pi*p.G)) * (t^2 * Real.exp (-t)))))
      atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero, add_zero, zero_add] using
      ((tendsto_const_nhds (x := Q^2/(4*A))).mul hz).add
        (((tendsto_const_nhds (x := Th)).mul hz).add
          (((tendsto_const_nhds (x := Vh)).mul hz).add
            ((tendsto_const_nhds (x := TΘ/(8*Real.pi*p.G))).mul h2)))
  refine (hlim0.comp tendsto_natCast_atTop_atTop).congr' (Filter.Eventually.of_forall fun n => ?_)
  show (Q^2/(4*A)) * Real.exp (-(n:ℝ))
      + (Th * Real.exp (-(n:ℝ))
        + (Vh * Real.exp (-(n:ℝ))
          + (TΘ/(8*Real.pi*p.G)) * (((n:ℝ))^2 * Real.exp (-(n:ℝ)))))
      = gravityEnergy p Q (kollapsMatter D (Real.exp (-(n:ℝ))) (Real.exp_pos _))
          (kollapsSegment D (Real.exp (-(n:ℝ))) (Real.exp_pos _) (-(n:ℝ)))
  rw [kollaps_energy_exp]
  rw [← hAdef, ← hThdef, ← hVhdef, ← hTΘdef, e1]
  ring

end SSZ.M1

#print axioms SSZ.M1.hasCompactSupport_const_mul
#print axioms SSZ.M1.potential_zero
#print axioms SSZ.M1.continuous_potential_sq
#print axioms SSZ.M1.kollapsMatter_density
#print axioms SSZ.M1.kollapsMatter_gradientSq
#print axioms SSZ.M1.kollapsSegment_y
#print axioms SSZ.M1.kollapsSegment_fieldGradientSq
#print axioms SSZ.M1.kollapsMatter_normSq
#print axioms SSZ.M1.kollapsMatter_matterT
#print axioms SSZ.M1.kollaps_weightedNorm
#print axioms SSZ.M1.kollaps_weightedV
#print axioms SSZ.M1.kollaps_W2
#print axioms SSZ.M1.kollaps_admissible
#print axioms SSZ.M1.kollaps_energy
#print axioms SSZ.M1.kollaps_energy_exp
#print axioms SSZ.M1.kollaps_energy_flat
#print axioms SSZ.M1.unbounded_gravity_collapse
