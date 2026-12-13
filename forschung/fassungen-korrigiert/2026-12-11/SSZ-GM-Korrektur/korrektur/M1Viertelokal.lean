import korrektur.M1Nichtdiffusion
import korrektur.M1Materieskalierung

/-!
# Homogene Sobolev- und Interpolationsabschätzung

Für reelle schwach differenzierbare Profile normieren wir die H¹-Schranken
vor der Anwendung von `realProfile_six`. Die rechte Seite der lokalen
L⁴-Abschätzung ist dadurch linear im lokalen H¹-Budget. Dies erlaubt es,
über alle verschobenen Fenster zu integrieren.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

/-- Die sechste Potenz der Sobolev-Schranke für das Budget Eins. -/
def unitSobolev : ℝ := (sobBound 1 ^ 6).toReal

theorem unitSobolev_nonneg : 0 ≤ unitSobolev := ENNReal.toReal_nonneg

theorem sixth_scale_bound (f : RealProfile) {B : ℝ} (hb : 0 < B)
    (hf : (∫ x, (f.f x)^2) ≤ B) (hg : ∀ i, (∫ x, (f.grad i x)^2) ≤ B) :
    (∫ x, (f.f x)^6) ≤ B^3 * unitSobolev := by
  let v := scaleReal (Real.sqrt B)⁻¹ f
  have hf' : (∫ x, (v.f x)^2) ≤ 1 := by
    simp only [v, scaleReal, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hb.le,
      inv_mul_le_iff₀ hb, mul_one]
    exact hf
  have hg' (i : Fin 3) : (∫ x, (v.grad i x)^2) ≤ 1 := by
    simp only [v, scaleReal, mul_pow, integral_const_mul, inv_pow, Real.sq_sqrt hb.le,
      inv_mul_le_iff₀ hb, mul_one]
    exact hg i
  have ho := (realProfile_six v zero_le_one hf' hg').2
  have hs : ((Real.sqrt B)⁻¹)^6 = (B^3)⁻¹ := by
    rw [inv_pow, show (6 : ℕ) = 2*3 by decide, pow_mul, Real.sq_sqrt hb.le]
  simp only [v, scaleReal, mul_pow, integral_const_mul, hs,
    inv_mul_le_iff₀ (pow_pos hb 3)] at ho
  exact ho

theorem profile_fourth_integrable (f : RealProfile) {B : ℝ} (hb : 0 ≤ B)
    (hf : (∫ x, (f.f x)^2) ≤ B) (hg : ∀ i, (∫ x, (f.grad i x)^2) ≤ B) :
    Integrable (fun x => (f.f x)^4) := by
  have hi := (realProfile_six f hb hf hg).1
  refine (f.fL2.integrable_sq.add hi).mono_nonneg (f.fL2.aestronglyMeasurable.pow 4)
    (Eventually.of_forall fun x => by positivity) ?_
  refine Eventually.of_forall fun x => ?_
  change (f.f x)^4 ≤ (f.f x)^2 + (f.f x)^6
  nlinarith only [sq_nonneg ((f.f x)^3 - f.f x), sq_nonneg ((f.f x)^2)]

/-- Interpolation bei kleiner Masse. Beim Budget Null verschwindet das
Profil fast überall. -/
theorem profile_fourth_small (f : RealProfile) {B K ε : ℝ} (hb : 0 ≤ B) (hk : B ≤ K)
    (he : 0 < ε) (hf : (∫ x, (f.f x)^2) ≤ B) (hg : ∀ i, (∫ x, (f.grad i x)^2) ≤ B)
    (hm : (∫ x, (f.f x)^2) ≤ ε^2) :
    (∫ x, (f.f x)^4) ≤ ε * (1 + unitSobolev * K) * B := by
  rcases hb.eq_or_lt with h | hp
  · have hh := hf.trans_eq h.symm
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      f.fL2.integrable_sq).mp (le_antisymm hh (integral_nonneg fun _ => sq_nonneg _))
    have hz' : (fun x => (f.f x)^4) =ᵐ[volume] (0 : Space → ℝ) := by
      filter_upwards [hz] with x hx
      change (f.f x)^2 = 0 at hx
      change (f.f x)^4 = 0
      rw [show (4 : ℕ) = 2*2 by decide, pow_mul, hx, zero_pow (by decide : 2 ≠ 0)]
    rw [integral_congr_ae hz', ← h, mul_zero]
    simp
  have i2 := f.fL2.integrable_sq.const_mul (B^2)
  have i4 := (profile_fourth_integrable f hb hf hg).const_mul (ε*B)
  have i6 := (realProfile_six f hb hf hg).1.const_mul (ε^2)
  have hu := integral_mono i4 (i2.add i6) (fun x => by
    change ε*B*(f.f x)^4 ≤ B^2*(f.f x)^2 + ε^2*(f.f x)^6
    nlinarith only [sq_nonneg (B * f.f x - ε * (f.f x)^3),
      mul_nonneg (mul_nonneg he.le hb) (show 0 ≤ (f.f x)^4 by positivity)])
  simp only [Pi.add_apply, integral_add i2 i6] at hu
  simp only [integral_const_mul] at hu
  apply le_of_mul_le_mul_left _ (mul_pos he hp)
  calc
    _ ≤ _ := hu
    _ ≤ B^2 * ε^2 + ε^2 * (B^3 * unitSobolev) := add_le_add
      (mul_le_mul_of_nonneg_left hm (sq_nonneg _))
      (mul_le_mul_of_nonneg_left (sixth_scale_bound f hp hf hg) (sq_nonneg _))
    _ = ε*B*(ε*(1+unitSobolev*B)*B) := by ring
    _ ≤ _ := by
      have := unitSobolev_nonneg
      gcongr

end SSZ.M1
#print axioms SSZ.M1.unitSobolev_nonneg
#print axioms SSZ.M1.sixth_scale_bound
#print axioms SSZ.M1.profile_fourth_integrable
#print axioms SSZ.M1.profile_fourth_small
