import korrektur.M1Maskenvergleich

/-!
# Geometrie des doppelten Kugelrings

Die Konstante für das Produkt von Übergangsvolumen und dritter Potenz
der Ableitungsschranke ist unabhängig vom Radius. Alle benötigten
Schnitte verwenden dieselbe euklidische Geometrie.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

theorem euBall_nested (a : Space) {r R : ℝ} (hr : 0 ≤ r) (hle : r ≤ R) :
    EuBall a r ⊆ EuBall a R := fun _ hx =>
  lt_of_lt_of_le hx (pow_le_pow_left₀ hr hle 2)

theorem annulus_measurable (a : Space) (R : ℝ) : MeasurableSet (annulus a R) :=
  (measurableSet_EuBall _ _).diff (measurableSet_EuBall _ _)

theorem annulus_finite (a : Space) {R : ℝ} (hR : 0 < R) : volume (annulus a R) ≠ ⊤ :=
  (lt_of_le_of_lt (measure_mono (show annulus a R ⊆ EuBall a (2*R) from fun _ hx => hx.1))
    (volume_EuBall_lt_top a (by positivity))).ne

theorem annulus_volume_cost (a : Space) {R C : ℝ} (hR : 0 < R) (hC : 0 < C) :
    volume.real (annulus a R) * (C/R)^3 ≤ 32*Real.pi*C^3/3 := by
  have h := integral_one_EuBall a (show 0 < 2*R by positivity)
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  have hm := measureReal_mono (show annulus a R ⊆ EuBall a (2*R) from fun _ hx => hx.1)
    (volume_EuBall_lt_top a (by positivity)).ne
  refine (mul_le_mul_of_nonneg_right (hm.trans_eq h) (by positivity : 0 ≤ (C/R)^3)).trans_eq ?_
  field_simp
  ring

theorem radial_erase {C : ℝ} (hC : ∀ i x, |partialD radialWindow i x| ≤ C)
    (a : Space) {R : ℝ} (hR : 0 < R) :
    Erase (radialMask a R hR) (EuBall a R)ᶜ (annulus a R) (C/R) ∧
    (∀ᵐ x ∂volume,
      (x ∉ (EuBall a R)ᶜ → FlatMask (complementMask (radialMask a R hR)) x 0) ∧
      (x ∈ (EuBall a R)ᶜ → x ∉ annulus a R →
        FlatMask (complementMask (radialMask a R hR)) x 1) ∧
      (x ∈ annulus a R → ∀ i, |partialD (complementMask (radialMask a R hR)).a i x| ≤ C/R)) := by
  have hm : Erase (radialMask a R hR) (EuBall a R)ᶜ (annulus a R) (C/R) := by
    refine Eventually.of_forall fun x => ⟨fun h => radialMask_inside hR (not_not.mp h),
      fun hd hs => radialMask_outside hR (fun he => hs ⟨he,hd⟩),
      fun _ i => radialMask_deriv hC _ hR i x⟩
  refine ⟨hm,?_⟩
  filter_upwards [hm, radialMask_pair hC a hR] with x hx hp
  exact ⟨fun hd => by simpa using flat_complement (hx.1 hd),
    fun hd hs => by simpa using flat_complement (hx.2.1 hd hs), fun hs => (hp.1 hs).2⟩

/-- Der Vergleich ist für die Innen- und Außenseite desselben Rings gültig. -/
theorem radial_maskJ_compare {p : Parameters} (s : QuarticDomain p)
    (hy : SafeField s.1.2) (hi : Integrable (shellData s))
    (a : Space) {R : ℝ} (hR : 0 < R) :
    |maskJ (radialMask a R hR) s - (∫ x in EuBall a R, jSite s x)| ≤
      256 * (∫ x in annulus a R, shellData s x) ∧
    |maskJ (complementMask (radialMask a R hR)) s - (∫ x in (EuBall a R)ᶜ, jSite s x)| ≤
      256 * ∫ x in annulus a R, shellData s x := by
  constructor
  · exact maskJ_compare _ _ hy hi (measurableSet_EuBall _ _) (annulus_measurable _ _)
      fun _ hs => ⟨fun hi => (radialMask_inside hR hi).1,
        fun hi => (radialMask_outside hR (fun ho => hs ⟨ho,hi⟩)).1⟩
  · refine maskJ_compare _ _ hy hi (measurableSet_EuBall _ _).compl
      (annulus_measurable _ _) fun x hs => ⟨fun hd => ?_, fun hd => ?_⟩
    · have h := radialMask_outside hR (show x ∉ EuBall a (2*R) from fun ho => hs ⟨ho,hd⟩)
      simpa using (flat_complement h).1
    · have h := radialMask_inside hR (show x ∈ EuBall a R from not_not.mp hd)
      simpa using (flat_complement h).1

end SSZ.M1
#print axioms SSZ.M1.euBall_nested
#print axioms SSZ.M1.annulus_measurable
#print axioms SSZ.M1.annulus_finite
#print axioms SSZ.M1.annulus_volume_cost
#print axioms SSZ.M1.radial_erase
#print axioms SSZ.M1.radial_maskJ_compare
