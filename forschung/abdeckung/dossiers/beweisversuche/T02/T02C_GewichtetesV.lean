import SSZAnalyticTargets
import SSZEnergyBridges

/-! T02 Versuch C: Zwei neue quantitative Bausteine fuer die noch fehlende
    Nullenergiefolge (Kandidat (iii) im Dossier):
    1. Obere Schranke fuer den gewichteten Potentialterm mittels punktweiser
       AM-GM-Ungleichung exp(-2y) <= t*exp(-4y) + 1/t: er wird klein, sobald
       normSq f * weightedNorm f y klein ist.
    2. Untere Schranke fuer die gewichtete Norm, wenn der Lapse exp(-y)
       punktweise (f.ue.) gross ist: sie waechst dann wie D^4 * normSq f.
    Klassifikation: (a) neuer Teilbeweis; beide Aussagen sind in den
    Typlisten nicht vorhanden. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace T02C
open SSZPaper.Analytic

/-- Punktweise: (w*t - 1)^2 >= 0 und t, w > 0 liefern w <= t*w^2 + 1/t. -/
theorem amgm_pointwise (t w : ℝ) (ht : 0 < t) (hw : 0 < w) : w ≤ t*w^2 + 1/t := by
  have h1 : 0 ≤ w*t := mul_nonneg hw.le ht.le
  have hsq : (w*t - 1)^2 = t*t*w^2 - 2*w*t + 1 := by ring
  have h4 : 0 ≤ t*t*w^2 - 2*w*t + 1 := by rw [← hsq]; exact sq_nonneg _
  have h5 : w*t ≤ t*t*w^2 + 1 := by linarith
  have h9 : w ≤ (t*t*w^2 + 1)/t := by
    apply (le_div_iff₀ ht).2
    exact h5
  have h10 : (t*t*w^2 + 1)/t = t*w^2 + 1/t := by
    field_simp [ht.ne']
  rw [h10] at h9
  exact h9

/-- Obere Schranke fuer den gewichteten Potentialterm: fuer jedes t > 0 gilt
    weightedV <= m^2 * (t*weightedNorm + normSq/t). Die noch fehlende
    Folgekonstruktion waehlt t so, dass beide Summanden gegen 0 gehen. -/
theorem weightedV_upper_amgm (p : Parameters) (f : MatterProfile) (y : SegmentProfile)
    (t : ℝ) (ht : 0 < t) (h : GravityAdmissible p f y) :
    weightedV p f y ≤ p.m^2*(t*weightedNorm f y + normSq f/t) := by
  rcases h with ⟨hf, _, h4, hV, _⟩
  rcases hf with ⟨_, hrho, _, _⟩
  have hpt : ∀ x : Space,
      Real.exp (-2*y.y x)*potential p (density f x) ≤
        p.m^2*(t*(Real.exp (-4*y.y x)*density f x) + (1/t)*density f x) := by
    intro x
    have hrho0 : 0 ≤ density f x := density_nonnegative f x
    have hw : 0 < Real.exp (-2*y.y x) := Real.exp_pos _
    have hwe : Real.exp (-4*y.y x) = (Real.exp (-2*y.y x))^2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have hup := concrete_potential_upper p (density f x) hrho0
    have hamgm := amgm_pointwise t (Real.exp (-2*y.y x)) ht hw
    have hsplit : (t*(Real.exp (-2*y.y x))^2 + 1/t)*density f x =
        t*(Real.exp (-2*y.y x))^2*density f x + (1/t)*density f x := by ring
    have h7 : Real.exp (-2*y.y x)*density f x ≤
        t*(Real.exp (-2*y.y x))^2*density f x + (1/t)*density f x := by
      have h8 := mul_le_mul_of_nonneg_right hamgm hrho0
      rw [hsplit] at h8
      exact h8
    calc Real.exp (-2*y.y x)*potential p (density f x)
        ≤ Real.exp (-2*y.y x)*(p.m^2*density f x) :=
          mul_le_mul_of_nonneg_left hup hw.le
      _ = p.m^2*(Real.exp (-2*y.y x)*density f x) := by ring
      _ ≤ p.m^2*(t*(Real.exp (-2*y.y x))^2*density f x + (1/t)*density f x) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ = p.m^2*(t*(Real.exp (-4*y.y x)*density f x) + (1/t)*density f x) := by
          rw [hwe]; ring
  have ha : Integrable (fun x => t*(Real.exp (-4*y.y x)*density f x)) volume :=
    h4.const_mul t
  have hb : Integrable (fun x => (1/t)*density f x) volume := hrho.const_mul (1/t)
  have hgint : Integrable (fun x =>
      p.m^2*(t*(Real.exp (-4*y.y x)*density f x) + (1/t)*density f x)) volume :=
    (ha.add hb).const_mul (p.m^2)
  have hmono := integral_mono_ae hV hgint (Filter.Eventually.of_forall hpt)
  have hstep1 : ∫ x, p.m^2*(t*(Real.exp (-4*y.y x)*density f x) + (1/t)*density f x)
      = p.m^2*(t*weightedNorm f y + normSq f/t) := by
    rw [integral_const_mul, integral_add ha hb, integral_const_mul, integral_const_mul,
      weightedNorm, normSq]
    ring
  have hwv : weightedV p f y = ∫ x, Real.exp (-2*y.y x)*potential p (density f x) := rfl
  rw [hwv]
  exact le_trans hmono (le_of_eq hstep1)

/-- Untere Schranke fuer die gewichtete Norm: ist der Lapse exp(-y) f.ue.
    mindestens D > 0, so gilt weightedNorm >= D^4 * normSq. Fuer die noch
    fehlende Folgekonstruktion mit y_A = -A*zeta(x/R) ist D = e^A. -/
theorem weightedNorm_lower_of_lapse (p : Parameters) (f : MatterProfile)
    (y : SegmentProfile) (D : ℝ) (hD : 0 < D) (h : GravityAdmissible p f y)
    (hl : ∀ᵐ x ∂volume, D ≤ Real.exp (-y.y x)) :
    D^4*normSq f ≤ weightedNorm f y := by
  rcases h with ⟨hf, _, h4, _, _⟩
  rcases hf with ⟨_, hrho, _, _⟩
  have hae : ∀ᵐ x ∂volume, D^4*density f x ≤ Real.exp (-4*y.y x)*density f x := by
    filter_upwards [hl] with x hx
    have e1 : Real.exp (-2*y.y x) = (Real.exp (-y.y x))^2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-4*y.y x) = (Real.exp (-2*y.y x))^2 := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    have p1 : D^2 ≤ (Real.exp (-y.y x))^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hx)
        (show 0 ≤ Real.exp (-y.y x) + D by linarith [Real.exp_pos (-y.y x)])]
    rw [← e1] at p1
    have p2 : D^4 ≤ (Real.exp (-2*y.y x))^2 := by
      have hp : 0 ≤ D^2 := sq_nonneg D
      nlinarith [mul_nonneg (sub_nonneg.mpr p1)
        (show 0 ≤ Real.exp (-2*y.y x) + D^2 by linarith [Real.exp_pos (-2*y.y x)])]
    rw [← e2] at p2
    exact (mul_le_mul_of_nonneg_right p2 (density_nonnegative f x))
  have hmono := integral_mono_ae (hrho.const_mul (D^4)) h4 hae
  have h0 : D^4*normSq f = ∫ x, D^4*density f x := by
    rw [integral_const_mul]
    rfl
  have h2 : weightedNorm f y = ∫ x, Real.exp (-4*y.y x)*density f x := rfl
  rw [h0, h2]
  exact hmono

end T02C

#print axioms T02C.amgm_pointwise
#print axioms T02C.weightedV_upper_amgm
#print axioms T02C.weightedNorm_lower_of_lapse
