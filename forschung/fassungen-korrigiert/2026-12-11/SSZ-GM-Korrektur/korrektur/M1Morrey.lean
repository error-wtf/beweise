import korrektur.M1T06

/-! T06, Stufe S (Majorant) und Zusammensetzung: die beiden offenen analytischen Verpflichtungen als Aussagen
    und der Nachweis, dass aus ihnen T06 folgt.

    Die Lapse-Funktion v = (1 − e^{y/2})₊ wird durch die glatte Funktion
        w(t) = (1 − e^{t/2}) · 2/(1+e^t)
    majorisiert (|w| ≥ v). Für y < 0 ist w(t) = v(t)·2/(1+e^t) ≥ v(t); für y ≥ 0 ist v = 0. w ist für y → +∞
    wie 2e^{−t/2} abfallend und nahe t = 0 durch 2|t| beschränkt, also liegt w∘y für y ∈ L⁶ wieder in L⁶.
    Die Ableitung w′(t) = e^{t/2}(e^t − 2e^{t/2} − 1)/(1+e^t)² genügt |w′| ≤ 1 und |w′|⁴ ≤ (256/81)·e^{2t}.
    Damit sind die Gradienten von w durch die Feldenergien W₂ und W₄ kontrolliert.

    Offene Verpflichtungen (Aussagen, keine Beweise):
      (O1) `MorreyMixed v g`   – gemischte Morrey-Abschätzung, fast überall (Herleitung, Stufen N und H);
      (O2) Kettenregel für w ∘ y (Herleitung, Stufe S) – BEWIESEN in korrektur.M1Kette:
          SSZ.M1.majorantChainRule : MajorantChainRule. Nur (O1) ist offen.

    Semantische Reparatur vom 11.12.2026 (P0 der Nachprüfung): `MorreyMixed` verlangt ausdrücklich die
    Messbarkeit (AEStronglyMeasurable) von v und aller Komponenten g i. Ohne sie wäre die Aussage falsch
    (nicht messbare Vorzeichenfunktion auf einem Würfel: |v|⁶ integrierbar, g = 0, beide Integrale der
    Gradientenrelation totalisierte Nullen, aber |v|³ ≤ 0 verletzt). Für die SSZ-Profile folgt die
    Messbarkeit aus den vorhandenen MemLp-Bedingungen (segmentProfile_aestronglyMeasurable,
    morreyProfile_aestronglyMeasurable); an der Aufrufstelle wird sie nachgewiesen.
    Aus (O1) und (O2) für alle Profile folgt hier T06 mit C = 36·√3·G/ℓ (nicht scharf; der
    Wert 81√3/32·G/ℓ bräuchte die Kettenregel für die Trunkierung statt des glatten Majoranten).

    Herleitung: HERLEITUNGEN/M1_T06_Morrey.md. Kein sorry, kein Axiom. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology

namespace SSZ.M1

/-! ### 1. Offene Verpflichtungen (Aussagen) -/

/-- Quadrat der euklidischen Norm eines Gradientenfeldes (in Koordinaten; der Raum trägt die Supremumsnorm). -/
def gnormSq (g : Fin 3 → Space → ℝ) (z : Space) : ℝ := ∑ i, (g i z)^2

/-- Konstante der gemischten Morrey-Abschätzung (Herleitung, Abschnitt 6). -/
noncomputable def morreyK : ℝ := 81*Real.sqrt 3/(16*Real.pi)

/-- **(O1)** Gemischte Morrey-Abschätzung, fast überall: Für eine messbare Funktion v ∈ L⁶ mit schwachem
    Gradienten g, dessen Komponenten messbar sind und dessen euklidische Norm in L² ∩ L⁴ liegt, ist
    |v|³ ≤ K·‖g‖₂‖g‖₄² fast überall mit K = 81√3/(16π).

    Semantische Reparatur (Nachprüfung vom 11.12.2026, P0): Die Messbarkeit von v und der g i ist
    Voraussetzung. Ohne sie wäre die Aussage falsch: Für eine nicht messbare Vorzeichenfunktion auf einem
    Einheitswürfel W ist |v|⁶ = 1_W integrierbar, und mit g = 0 stehen in der Gradientenrelation links wie
    rechts totalisierte Nullen, während die Ungleichung |v|³ ≤ 0 auf W verletzt wäre. Für die SSZ-Profile
    folgt die Messbarkeit aus den MemLp-Bedingungen (`segmentProfile_aestronglyMeasurable`,
    `morreyProfile_aestronglyMeasurable`). -/
def MorreyMixed (v : Space → ℝ) (g : Fin 3 → Space → ℝ) : Prop :=
  AEStronglyMeasurable v volume → (∀ i, AEStronglyMeasurable (g i) volume) →
    Integrable (fun x => |v x|^6) → Integrable (fun z => gnormSq g z) →
      Integrable (fun z => (gnormSq g z)^2) → WeakGradient v g → ∀ᵐ x ∂volume,
        |v x|^3 ≤ morreyK * Real.sqrt (∫ z, gnormSq g z) * Real.sqrt (∫ z, (gnormSq g z)^2)

/-- Konstante der Lapse-Würfelschranke (Abschnitt 4). -/
noncomputable def morreyC (p : Parameters) : ℝ := 36*Real.sqrt 3*p.G/p.ell

/-! ### 2. Der Majorant der Lapse-Funktion -/

/-- Glatter Majorant der Lapse-Funktion (1 − e^{t/2})₊. -/
noncomputable def lapseMajorant (t : ℝ) : ℝ := (1-Real.exp (t/2))*(2/(Real.exp t+1))

/-- Seine Ableitung (in der Gestalt der Produktregel). -/
noncomputable def lapseMajorantDeriv (t : ℝ) : ℝ :=
  -(Real.exp (t/2)/2)*(2/(Real.exp t+1)) + (1-Real.exp (t/2))*(-2*Real.exp t/(Real.exp t+1)^2)

/-- Gradient des Majoranten `w ∘ y` nach der Kettenregel (Stufe S). -/
def morreyGrad (y : SegmentProfile) : Fin 3 → Space → ℝ :=
  fun i x => lapseMajorantDeriv (y.y x) * y.grad i x

/-- **(O2)** Kettenregel des Majoranten für Segmentprofile. -/
def MajorantChainRule : Prop :=
  ∀ y : SegmentProfile, WeakGradient (fun x => lapseMajorant (y.y x)) (morreyGrad y)

theorem exp_half_sq (t : ℝ) : Real.exp t = (Real.exp (t/2))^2 := by
  rw [pow_two, ← Real.exp_add]; congr 1; ring

theorem exp_double (t : ℝ) : Real.exp (2*t) = (Real.exp t)^2 := by
  rw [pow_two, ← Real.exp_add]; congr 1; ring

theorem exp_quarter (t : ℝ) : Real.exp (2*t) = (Real.exp (t/2))^4 := by
  rw [exp_double t, exp_half_sq t, ← pow_mul]

theorem hasDerivAt_lapseMajorant (t : ℝ) : HasDerivAt lapseMajorant (lapseMajorantDeriv t) t := by
  have hd2 : HasDerivAt (fun x => x/2) (1/2) t := (hasDerivAt_id t).div_const (2:ℝ)
  have hg : HasDerivAt Real.exp (Real.exp (t/2)) (t/2) := Real.hasDerivAt_exp (t/2)
  have h1 : HasDerivAt (Real.exp ∘ fun x => x/2) (Real.exp (t/2)*(1/2)) t := HasDerivAt.comp t hg hd2
  have hcomp : HasDerivAt (fun x => Real.exp (x/2)) (Real.exp (t/2)*(1/2)) t := h1
  have hexp : HasDerivAt (fun x => Real.exp (x/2)) (Real.exp (t/2)/2) t :=
    hcomp.congr_deriv (by ring)
  have h1 : HasDerivAt (fun x => 1-Real.exp (x/2)) (-(Real.exp (t/2)/2)) t :=
    ((hasDerivAt_const t (1:ℝ)).sub hexp).congr_deriv (by ring)
  have hne : Real.exp t+1 ≠ 0 := by positivity
  have hb : HasDerivAt (fun x => Real.exp x+1) (Real.exp t) t :=
    ((Real.hasDerivAt_exp t).add_const 1).congr_deriv (by ring)
  have hm : HasDerivAt (fun y => 2*((Real.exp y+1)⁻¹:ℝ)) (2*(-Real.exp t/(Real.exp t+1)^2)) t :=
    (hb.inv hne).const_mul 2
  have heqf : (fun y => 2*((Real.exp y+1)⁻¹:ℝ)) = fun x => 2/(Real.exp x+1) := by
    funext x; simp [div_eq_mul_inv]
  rw [heqf] at hm
  have heqd : 2*(-Real.exp t/(Real.exp t+1)^2) = 2*(-(Real.exp t+1)⁻¹^2*Real.exp t) := by
    have hne' : (Real.exp t+1 : ℝ) ≠ 0 := by positivity
    field_simp
  rw [heqd] at hm
  have hmul := h1.mul hm
  have hfun : (fun x => 1-Real.exp (x/2)) * (fun x => 2/(Real.exp x+1)) =
      fun x => (1-Real.exp (x/2))*(2/(Real.exp x+1)) := by funext x; rfl
  rw [hfun] at hmul
  unfold lapseMajorant lapseMajorantDeriv
  refine hmul.congr_deriv ?_
  have hne' : (Real.exp t+1 : ℝ) ≠ 0 := by positivity
  field_simp

/-- Geschlossene Gestalt der Ableitung (mit e^t = (e^{t/2})²). -/
theorem lapseMajorantDeriv_closed (t : ℝ) : lapseMajorantDeriv t =
    Real.exp (t/2)*((Real.exp (t/2))^2-2*Real.exp (t/2)-1)/(Real.exp t+1)^2 := by
  have hne : (1+Real.exp t : ℝ) ≠ 0 := by positivity
  unfold lapseMajorantDeriv
  field_simp
  have hs : Real.exp t = (Real.exp (t/2))^2 := exp_half_sq t
  rw [hs]
  ring

theorem lapse_le_majorant (t : ℝ) : max 0 (1-Real.exp (t/2)) ≤ |lapseMajorant t| := by
  rcases le_total (1-Real.exp (t/2)) 0 with h | h
  · rw [max_eq_left h]; exact abs_nonneg _
  · rw [max_eq_right h]
    have hs : 0 < Real.exp (t/2) := Real.exp_pos _
    have hs1 : Real.exp (t/2) ≤ 1 := by linarith
    have hl : 1 ≤ 2/(Real.exp t+1) := by
      rw [le_div_iff₀ (by positivity), exp_half_sq t]
      nlinarith [mul_le_of_le_one_right hs.le hs1]
    rw [lapseMajorant, abs_of_nonneg (mul_nonneg h (zero_le_one.trans hl))]
    calc (1-Real.exp (t/2))*(2/(Real.exp t+1))
        ≥ (1-Real.exp (t/2))*1 := mul_le_mul_of_nonneg_left hl h
      _ = 1-Real.exp (t/2) := mul_one _

/-- Zählerschranke der Ableitung für kleine e^{t/2}. -/
theorem deriv_bound_small (s : ℝ) (hs : 0 < s) (h : s ≤ 1) : |s^2-2*s-1| ≤ 3*(1+s^2)^2 := by
  have hsq : s*s ≤ s := mul_le_of_le_one_right hs.le h
  have hb : |s^2-2*s-1| ≤ 3 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (s-1)]
  have hpos : 0 ≤ s^2*(2+s^2) := mul_nonneg (sq_nonneg s) (by positivity)
  exact hb.trans (by nlinarith)

/-- Zählerschranke der Ableitung für alle `s ≥ 0`: `3·|s² − 2s − 1| ≤ 4·(1+s²)²`. -/
theorem deriv_abs_three_le_four (s : ℝ) (hs : 0 ≤ s) : 3*|s^2-2*s-1| ≤ 4*(1+s^2)^2 := by
  calc 3*|s^2-2*s-1| = abs (3*(s^2-2*s-1)) := by
        rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 3 by norm_num)]
    _ ≤ 4*(1+s^2)^2 := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (11*s-3), pow_nonneg hs 4]
      · nlinarith [sq_nonneg s, pow_nonneg hs 4]

/-- Zählerschranke der Ableitung für alle `s > 0`: `s·|s² − 2s − 1| ≤ (1+s²)²`, also `|w'| ≤ 1`. -/
theorem deriv_bound_all (s : ℝ) (hs : 0 < s) : s*|s^2-2*s-1| ≤ (1+s^2)^2 := by
  have hs2 : 0 ≤ s^2 := sq_nonneg s
  have hs3 : 0 ≤ s^3 := pow_nonneg hs.le 3
  calc s*(abs (s^2-2*s-1)) = (abs s)*(abs (s^2-2*s-1)) := by rw [abs_of_nonneg hs.le]
    _ = abs (s*(s^2-2*s-1)) := (abs_mul _ _).symm
    _ ≤ (1+s^2)^2 := by
      rw [abs_le]
      constructor
      · rcases le_total 1 s with h | h
        · have h1 : s^3*(s-1) ≥ 0 := mul_nonneg hs3 (sub_nonneg.mpr h)
          have h2 : s*(s-1) ≥ 0 := mul_nonneg hs.le (sub_nonneg.mpr h)
          have h3 : s^2*(s-1) ≥ 0 := mul_nonneg hs2 (sub_nonneg.mpr h)
          nlinarith
        · have h1 : s*s ≤ s := mul_le_of_le_one_right hs.le h
          nlinarith
      · rcases le_total 1 s with h | h
        · have h1 : s^3*(s-1) ≥ 0 := mul_nonneg hs3 (sub_nonneg.mpr h)
          nlinarith
        · have h1 : s*s ≤ s := mul_le_of_le_one_right hs.le h
          nlinarith

/-- Die Ableitung des Majoranten ist durch 1 beschränkt. -/
theorem lapseMajorantDeriv_abs_le_one (t : ℝ) : |lapseMajorantDeriv t| ≤ 1 := by
  have hs : 0 < Real.exp (t/2) := Real.exp_pos _
  have hd : 0 < (Real.exp t+1)^2 := by positivity
  rw [lapseMajorantDeriv_closed, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hd, div_le_iff₀ hd,
    exp_half_sq t]
  refine (deriv_bound_all _ hs).trans_eq ?_
  ring

/-- Vierte Potenz der Ableitung des Majoranten: `(w')⁴ ≤ (256/81)·e^{2t}`. -/
theorem lapseMajorantDeriv_pow4_le_exp (t : ℝ) : (lapseMajorantDeriv t)^4 ≤ (256/81)*Real.exp (2*t) := by
  have hS : 0 < Real.exp (t/2) := Real.exp_pos _
  have hD : 0 < (Real.exp t+1)^2 := by positivity
  have hN : 3*|Real.exp (t/2)^2-2*Real.exp (t/2)-1| ≤ 4*((Real.exp t+1)^2) := by
    calc 3*|Real.exp (t/2)^2-2*Real.exp (t/2)-1|
        ≤ 4*(1+Real.exp (t/2)^2)^2 := deriv_abs_three_le_four _ hS.le
      _ = 4*((Real.exp t+1)^2) := by rw [exp_half_sq t]; ring
  have hN4 : 81*|Real.exp (t/2)^2-2*Real.exp (t/2)-1|^4 ≤
      256*(((Real.exp t+1)^2)^4) := by
    calc 81*|Real.exp (t/2)^2-2*Real.exp (t/2)-1|^4
        = (3*|Real.exp (t/2)^2-2*Real.exp (t/2)-1|)^4 := by ring
      _ ≤ (4*((Real.exp t+1)^2))^4 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (abs_nonneg _)) hN 4
      _ = 256*(((Real.exp t+1)^2)^4) := by ring
  have habs : |lapseMajorantDeriv t| =
      Real.exp (t/2)*(abs (Real.exp (t/2)^2-2*Real.exp (t/2)-1))/(Real.exp t+1)^2 := by
    rw [lapseMajorantDeriv_closed, abs_div, abs_mul, abs_of_pos hS, abs_of_pos hD]
  have key : (abs (Real.exp (t/2)^2-2*Real.exp (t/2)-1))^4/(((Real.exp t+1)^2)^4) ≤ (256/81) := by
    rw [div_le_iff₀ (pow_pos hD 4),
      show ((256/81)*(((Real.exp t+1)^2)^4)) = (256*(((Real.exp t+1)^2)^4))/81 by ring,
      le_div_iff₀ (by norm_num : (0:ℝ) < 81)]
    linarith
  have h4 : (lapseMajorantDeriv t)^4 = |lapseMajorantDeriv t|^4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [h4, habs, exp_quarter t]
  calc (Real.exp (t/2)*(abs (Real.exp (t/2)^2-2*Real.exp (t/2)-1))/(Real.exp t+1)^2)^4
      = (Real.exp (t/2))^4 *
          ((abs (Real.exp (t/2)^2-2*Real.exp (t/2)-1))^4/(((Real.exp t+1)^2)^4)) := by
        field_simp
    _ ≤ (Real.exp (t/2))^4 * (256/81) :=
        mul_le_mul_of_nonneg_left key (pow_nonneg hS.le 4)
    _ = (256/81)*((Real.exp (t/2))^4) := by ring

/-- Zählerschranke der Ableitung für große e^{t/2}. -/
theorem deriv_bound_large (s : ℝ) (hs : 0 < s) (h : 1 ≤ s) : s*|s^2-2*s-1| ≤ 4*(1+s^2)^2 := by
  have hprod : 0 ≤ s*(5*s-2) := mul_nonneg hs.le (by linarith)
  have hb : |s^2-2*s-1| ≤ 4*s^2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hcube : s^3*(s-1) ≥ 0 := mul_nonneg (pow_nonneg hs.le 3) (sub_nonneg.mpr h)
  calc s*|s^2-2*s-1| ≤ s*(4*s^2) := mul_le_mul_of_nonneg_left hb hs.le
    _ = 4*s^3 := by ring
    _ ≤ 4*(1+s^2)^2 := by nlinarith [sq_nonneg (1+s^2)]

theorem lapseMajorantDeriv_abs_le_of_le (t : ℝ) (h : Real.exp (t/2) ≤ 1) :
    |lapseMajorantDeriv t| ≤ 3*Real.exp (t/2) := by
  have hs : 0 < Real.exp (t/2) := Real.exp_pos _
  have hd : 0 < (Real.exp t+1)^2 := by positivity
  rw [lapseMajorantDeriv_closed, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hd, div_le_iff₀ hd,
    exp_half_sq t]
  refine (mul_le_mul_of_nonneg_left (deriv_bound_small _ hs h) hs.le).trans_eq ?_
  ring

theorem lapseMajorantDeriv_abs_le_of_ge (t : ℝ) (h : 1 ≤ Real.exp (t/2)) :
    |lapseMajorantDeriv t| ≤ 4 := by
  have hs : 0 < Real.exp (t/2) := Real.exp_pos _
  have hd : 0 < (Real.exp t+1)^2 := by positivity
  rw [lapseMajorantDeriv_closed, abs_div, abs_mul, abs_of_pos hs, abs_of_pos hd, div_le_iff₀ hd,
    exp_half_sq t]
  have hb := deriv_bound_large _ hs h
  rw [show (4:ℝ)*(1+Real.exp (t/2)^2)^2 = 4*(Real.exp (t/2)^2+1)^2 by ring] at hb
  exact hb

theorem lapseMajorantDeriv_abs_le (t : ℝ) : |lapseMajorantDeriv t| ≤ 4 := by
  rcases le_total (Real.exp (t/2)) 1 with h | h
  · exact (lapseMajorantDeriv_abs_le_of_le t h).trans (by nlinarith [Real.exp_pos (t/2)])
  · exact lapseMajorantDeriv_abs_le_of_ge t h

theorem lapseMajorantDeriv_pow4_le (t : ℝ) : (lapseMajorantDeriv t)^4 ≤ 256*Real.exp (2*t) := by
  have hs : 0 < Real.exp (t/2) := Real.exp_pos _
  have he : Real.exp (2*t) = (Real.exp (t/2))^4 := exp_quarter t
  have hpow : (lapseMajorantDeriv t)^4 = |lapseMajorantDeriv t|^4 := by
    have hnn : 0 ≤ (lapseMajorantDeriv t)^4 := by nlinarith [sq_nonneg ((lapseMajorantDeriv t)^2)]
    rw [← abs_pow, abs_of_nonneg hnn]
  rw [he, hpow]
  rcases le_total (Real.exp (t/2)) 1 with h | h
  · have h3 := lapseMajorantDeriv_abs_le_of_le t h
    calc |lapseMajorantDeriv t|^4 ≤ (3*Real.exp (t/2))^4 := pow_le_pow_left₀ (abs_nonneg _) h3 4
      _ = 81*(Real.exp (t/2))^4 := by ring
      _ ≤ 256*(Real.exp (t/2))^4 :=
          mul_le_mul_of_nonneg_right (by norm_num : (81:ℝ) ≤ 256) (pow_nonneg hs.le 4)
  · have h4 := lapseMajorantDeriv_abs_le_of_ge t h
    have h44 : 1 ≤ (Real.exp (t/2))^4 := by have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 4; simpa
    calc |lapseMajorantDeriv t|^4 ≤ (4:ℝ)^4 := pow_le_pow_left₀ (abs_nonneg _) h4 4
      _ = 256 := by norm_num
      _ ≤ 256*(Real.exp (t/2))^4 := by
        simpa using mul_le_mul_of_nonneg_left h44 (by norm_num : (0:ℝ) ≤ 256)

theorem lapseMajorant_abs_le_two (t : ℝ) : |lapseMajorant t| ≤ 2 := by
  have hs : 0 < Real.exp (t/2) := Real.exp_pos _
  have hl : 0 ≤ 2/(Real.exp t+1) := by positivity
  have hl2 : 2/(Real.exp t+1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.exp_pos t]
  unfold lapseMajorant
  rw [abs_mul, abs_of_nonneg hl]
  rcases le_total (Real.exp (t/2)) 1 with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ 1-Real.exp (t/2))]
    calc (1-Real.exp (t/2))*(2/(Real.exp t+1)) ≤ 1*2 :=
          mul_le_mul (by linarith) hl2 (by positivity) (by norm_num)
      _ = 2 := one_mul _
  · rw [abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ Real.exp (t/2)-1)]
    have h1 : (Real.exp (t/2)-1)*(2/(Real.exp t+1)) ≤ Real.exp (t/2)*(2/(Real.exp t+1)) :=
      mul_le_mul_of_nonneg_right (by linarith) hl
    have h2 : Real.exp (t/2)*(2/(Real.exp t+1)) ≤ 2 := by
      have heq : Real.exp (t/2)*(2/(Real.exp t+1)) = (Real.exp (t/2)*2)/(Real.exp t+1) := by
        field_simp
      rw [heq, div_le_iff₀ (by positivity), exp_half_sq t]
      nlinarith [sq_nonneg (Real.exp (t/2)-1)]
    exact h1.trans h2

theorem exp_half_sub_one_le (t : ℝ) (h0 : 0 ≤ t) (ht : t ≤ 1) : Real.exp (t/2)-1 ≤ t := by
  have h : -(t/2)+1 ≤ Real.exp (-(t/2)) := Real.add_one_le_exp (-(t/2))
  have hmul : Real.exp (t/2)*(1-t/2) ≤ 1 := by
    have hprod : Real.exp (-(t/2))*Real.exp (t/2) = 1 := by
      rw [← Real.exp_add]; simp
    have h' := mul_le_mul_of_nonneg_right h (Real.exp_pos (t/2)).le
    rw [hprod] at h'
    nlinarith
  have hprod := mul_nonneg h0 (sub_nonneg.mpr ht)
  have hge : 1 ≤ (1+t)*(1-t/2) := by nlinarith
  have key : Real.exp (t/2)*(1-t/2) ≤ (1+t)*(1-t/2) := hmul.trans hge
  have hfin := le_of_mul_le_mul_right key (by linarith : 0 < 1-t/2)
  linarith

theorem one_sub_exp_half_le (t : ℝ) (ht : t ≤ 0) : 1-Real.exp (t/2) ≤ -t := by
  have h := Real.add_one_le_exp (t/2)
  linarith

theorem lapseMajorant_abs_le_of_abs_le (t : ℝ) (ht : |t| ≤ 1) : |lapseMajorant t| ≤ 2*|t| := by
  have hbound : |1-Real.exp (t/2)| ≤ |t| := by
    rw [abs_le]
    constructor
    · rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
        have hup := exp_half_sub_one_le t h (abs_le.mp ht).2
        linarith
      · rw [abs_of_nonpos h]
        have hlo : Real.exp (t/2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith : t/2 ≤ 0)
        linarith
    · rcases le_total 0 t with h | h
      · rw [abs_of_nonneg h]
        have hlo := Real.add_one_le_exp (t/2)
        linarith
      · rw [abs_of_nonpos h]
        have hlo := one_sub_exp_half_le t h
        linarith
  have hl : 0 ≤ 2/(Real.exp t+1) := by positivity
  have hl2 : 2/(Real.exp t+1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.exp_pos t]
  unfold lapseMajorant
  rw [abs_mul, abs_of_nonneg hl]
  calc |1-Real.exp (t/2)| * (2/(Real.exp t+1)) ≤ |t| * 2 :=
        mul_le_mul hbound hl2 hl (abs_nonneg _)
    _ = 2*|t| := by ring

theorem lapseMajorant_pow6_le (t : ℝ) : |lapseMajorant t|^6 ≤ 64*t^6 := by
  have h6 : |t|^6 = t^6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [← h6]
  rcases le_total 1 |t| with h | h
  · have h1 := lapseMajorant_abs_le_two t
    have hp : 1 ≤ |t|^6 := by have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) h 6; simpa
    have h2 : (2:ℝ)^6 ≤ 64*|t|^6 := by nlinarith [mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 64)]
    calc |lapseMajorant t|^6 ≤ (2:ℝ)^6 := pow_le_pow_left₀ (abs_nonneg _) h1 6
      _ ≤ 64*|t|^6 := h2
  · have h1 := lapseMajorant_abs_le_of_abs_le t (by linarith)
    calc |lapseMajorant t|^6 ≤ (2*|t|)^6 := pow_le_pow_left₀ (abs_nonneg _) h1 6
      _ = 64*|t|^6 := by ring

/-! ### 2b. Ableitung zweiter Ordnung und Lipschitz-Eigenschaften (Baustein S7) -/

theorem hasDerivAt_exp_half (t : ℝ) : HasDerivAt (fun x => Real.exp (x/2)) (Real.exp (t/2)/2) t := by
  have hd2 : HasDerivAt (fun x => x/2) (1/2) t := (hasDerivAt_id t).div_const (2:ℝ)
  have hg : HasDerivAt Real.exp (Real.exp (t/2)) (t/2) := Real.hasDerivAt_exp (t/2)
  have h1 : HasDerivAt (Real.exp ∘ fun x => x/2) (Real.exp (t/2)*(1/2)) t := HasDerivAt.comp t hg hd2
  have hcomp : HasDerivAt (fun x => Real.exp (x/2)) (Real.exp (t/2)*(1/2)) t := h1
  exact hcomp.congr_deriv (by ring)

/-- Zweite Ableitung des Majoranten (mit s = e^{t/2}: s·(−s⁴ + 4s³ + 6s² − 4s − 1)/(2(1+e^t)³)). -/
noncomputable def lapseMajorantSecondDeriv (t : ℝ) : ℝ :=
  Real.exp (t/2)*(-(Real.exp (t/2))^4 + 4*(Real.exp (t/2))^3 + 6*(Real.exp (t/2))^2 - 4*Real.exp (t/2) - 1)/
    (2*(Real.exp t+1)^3)

theorem hasDerivAt_lapseMajorantDeriv (t : ℝ) :
    HasDerivAt lapseMajorantDeriv (lapseMajorantSecondDeriv t) t := by
  have hs := hasDerivAt_exp_half t
  have hE : HasDerivAt (fun x => Real.exp x) (Real.exp t) t := Real.hasDerivAt_exp t
  have hN : HasDerivAt (fun x => (Real.exp (x/2))^2 - 2*Real.exp (x/2) - 1)
      ((Real.exp (t/2))^2 - Real.exp (t/2)) t := by
    have h1 : HasDerivAt (fun x => (Real.exp (x/2))^2) ((Real.exp (t/2))^2) t :=
      (hs.pow 2).congr_deriv (by simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one]; ring)
    exact ((h1.sub (hs.const_mul 2)).sub (hasDerivAt_const t (1:ℝ))).congr_deriv (by ring)
  have hD : HasDerivAt (fun x => (Real.exp x+1)^2) (2*(Real.exp t+1)*Real.exp t) t :=
    ((hE.add_const 1).pow 2).congr_deriv (by simp only [Nat.reduceSub, Nat.cast_ofNat, pow_one])
  have hsN : HasDerivAt (fun x => Real.exp (x/2)*((Real.exp (x/2))^2-2*Real.exp (x/2)-1))
      (Real.exp (t/2)/2*((Real.exp (t/2))^2-2*Real.exp (t/2)-1) +
        Real.exp (t/2)*((Real.exp (t/2))^2-Real.exp (t/2))) t := hs.mul hN
  have hq := hsN.div hD (show (Real.exp t+1)^2 ≠ 0 by positivity)
  rw [funext lapseMajorantDeriv_closed]
  refine hq.congr_deriv ?_
  unfold lapseMajorantSecondDeriv
  rw [exp_half_sq t]
  field_simp
  ring

/-- Betragsschranke für das Zählerpolynom. -/
theorem abs_poly_le (s : ℝ) (hs : 0 ≤ s) :
    |-s^4 + 4*s^3 + 6*s^2 - 4*s - 1| ≤ s^4 + 4*s^3 + 6*s^2 + 4*s + 1 := by
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg s, pow_nonneg hs 3, pow_nonneg hs 4]

/-- Summenschranke: s⁵ + 4s⁴ + 6s³ + 4s² + s ≤ 8(1 + s²)³ für s ≥ 0. -/
theorem sum_pow_le (s : ℝ) (hs : 0 ≤ s) : s^5 + 4*s^4 + 6*s^3 + 4*s^2 + s ≤ 8*(1+s^2)^3 := by
  have h5 : 0 ≤ s^4*(s^2 - s + 1) := mul_nonneg (pow_nonneg hs 4) (by nlinarith [sq_nonneg (s - 1/2)])
  have h3 : 0 ≤ (s*(s-1))^2 := sq_nonneg (s*(s-1))
  have h1 : 0 ≤ (s-1)^2 := sq_nonneg (s-1)
  have h2 : 0 ≤ s^2 := sq_nonneg s
  have h4 : 0 ≤ s^4 := pow_nonneg hs 4
  have h6 : 0 ≤ s^6 := pow_nonneg hs 6
  nlinarith

/-- Die zweite Ableitung des Majoranten ist durch 4 beschränkt. -/
theorem lapseMajorantSecondDeriv_abs_le (t : ℝ) : |lapseMajorantSecondDeriv t| ≤ 4 := by
  have hs : 0 ≤ Real.exp (t/2) := (Real.exp_pos _).le
  have hd : 0 < 2*(Real.exp t+1)^3 := by positivity
  unfold lapseMajorantSecondDeriv
  rw [abs_div, abs_mul, abs_of_nonneg hs, abs_of_pos hd, div_le_iff₀ hd]
  calc Real.exp (t/2) * |-(Real.exp (t/2))^4 + 4*(Real.exp (t/2))^3 + 6*(Real.exp (t/2))^2 -
          4*Real.exp (t/2) - 1|
      ≤ Real.exp (t/2) * ((Real.exp (t/2))^4 + 4*(Real.exp (t/2))^3 + 6*(Real.exp (t/2))^2 +
          4*Real.exp (t/2) + 1) :=
        mul_le_mul_of_nonneg_left (abs_poly_le _ hs) hs
    _ = (Real.exp (t/2))^5 + 4*(Real.exp (t/2))^4 + 6*(Real.exp (t/2))^3 + 4*(Real.exp (t/2))^2 +
          Real.exp (t/2) := by ring
    _ ≤ 8*(1+(Real.exp (t/2))^2)^3 := sum_pow_le _ hs
    _ = 4*(2*(Real.exp t+1)^3) := by rw [← exp_half_sq t]; ring

/-- Der Majorant ist 1-Lipschitz (Mittelwertsatz aus |w'| ≤ 1). -/
theorem lipschitzWith_lapseMajorant : LipschitzWith 1 lapseMajorant :=
  lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_lapseMajorant x).differentiableAt)
    (fun x => by
      rw [(hasDerivAt_lapseMajorant x).deriv]
      exact_mod_cast lapseMajorantDeriv_abs_le_one x)

/-- Die Ableitung des Majoranten ist 4-Lipschitz (Mittelwertsatz aus |w″| ≤ 4). -/
theorem lipschitzWith_lapseMajorantDeriv : LipschitzWith 4 lapseMajorantDeriv :=
  lipschitzWith_of_nnnorm_deriv_le (fun x => (hasDerivAt_lapseMajorantDeriv x).differentiableAt)
    (fun x => by
      rw [(hasDerivAt_lapseMajorantDeriv x).deriv]
      exact_mod_cast lapseMajorantSecondDeriv_abs_le x)

/-! ### 3. Zusammensetzung: Stetigkeit, Integrierbarkeit, Integralabschätzungen -/

theorem abs_pow_six (t : ℝ) : |t|^6 = t^6 := by
  rw [← abs_pow, abs_of_nonneg (by positivity)]

theorem gnormSq_nonneg (g : Fin 3 → Space → ℝ) (z : Space) : 0 ≤ gnormSq g z :=
  Finset.sum_nonneg fun i _ => sq_nonneg (g i z)

/-- Skaliert man ein Feld punktweise, so skaliert sich seine Quadratsumme mit dem Quadrat. -/
theorem gnormSq_scale (a : Space → ℝ) (g : Fin 3 → Space → ℝ) (z : Space) :
    gnormSq (fun i x => a x * g i x) z = (a z)^2 * gnormSq g z := by
  unfold gnormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Die Komponenten eines Segmentprofils liegen in L², also ist `|∇y|²` integrierbar. -/
theorem integrable_fieldGradientSq (y : SegmentProfile) : Integrable (fun x => fieldGradientSq y x) := by
  unfold fieldGradientSq
  refine integrable_finsetSum _ fun i _ => ?_
  have h' := (y.gradL2 i).integrable_norm_pow (by decide)
  simpa only [Real.norm_eq_abs, sq_abs] using h'

/-- Aus `0 ≤ A ≤ c • B` fast überall folgen die Integrierbarkeit von `A` und `∫A ≤ c ∫B`. -/
theorem integral_le_const_mul_of_ae_le (A B : Space → ℝ) (c : ℝ)
    (hA : AEStronglyMeasurable A volume) (hB : Integrable B)
    (hnn : ∀ᵐ x ∂volume, 0 ≤ A x) (h : ∀ᵐ x ∂volume, A x ≤ c * B x) :
    Integrable A ∧ ∫ x, A x ≤ c * ∫ x, B x := by
  have hB' : Integrable (fun x => c * B x) := hB.const_mul c
  have hAint : Integrable A := hB'.mono_nonneg hA hnn h
  refine ⟨hAint, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hAint hB' h

/-- `√(k² · x) = k · √x` für `k ≥ 0`. -/
theorem sqrt_sq_mul (k x : ℝ) (hk : 0 ≤ k) : Real.sqrt (k^2 * x) = k * Real.sqrt x := by
  rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]

/-- Die Quadratwurzel ist in beiden Faktoren monoton. -/
theorem sqrt_mul_le (a b c d : ℝ) (ha : 0 ≤ a) (h1 : a ≤ c) (h2 : b ≤ d) :
    Real.sqrt a * Real.sqrt b ≤ Real.sqrt (c * d) :=
  calc Real.sqrt a * Real.sqrt b ≤ Real.sqrt c * Real.sqrt d :=
        mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
          (Real.sqrt_nonneg _)
    _ = Real.sqrt (c * d) := (Real.sqrt_mul (ha.trans h1) d).symm

/-- Arithmetisch-geometrisches Mittel in Wurzelform: `√(ab) ≤ (a + b)/2`. -/
theorem sqrt_mul_le_add (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : Real.sqrt (a * b) ≤ (a + b)/2 :=
  (Real.sqrt_le_left (by linarith)).mpr (by nlinarith [sq_nonneg (a - b)])

theorem continuous_lapseMajorant : Continuous lapseMajorant :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_lapseMajorant t).continuousAt

theorem continuous_lapseMajorantDeriv : Continuous lapseMajorantDeriv := by
  have h1 : Continuous (fun t => Real.exp (t/2)) := Real.continuous_exp.comp (continuous_id.div_const 2)
  have h2 : Continuous (fun t => Real.exp t) := Real.continuous_exp.comp continuous_id
  have h7 : Continuous (fun t : ℝ => Real.exp t+1) := h2.add continuous_const
  have h3 : Continuous (fun t => (2:ℝ)/(Real.exp t+1)) :=
    Continuous.div continuous_const h7 (fun _ => by positivity)
  have h4 : Continuous (fun t => -(Real.exp (t/2)/2)) := (h1.div_const 2).neg
  have h5 : Continuous (fun t : ℝ => 1-Real.exp (t/2)) := continuous_const.sub h1
  have h6 : Continuous (fun t => (-2:ℝ)*Real.exp t/(Real.exp t+1)^2) :=
    Continuous.div (continuous_const.mul h2) (h7.pow 2) (fun _ => by positivity)
  unfold lapseMajorantDeriv
  exact (h4.mul h3).add (h5.mul h6)

/-- Der Majorant einer L⁶-Funktion liegt wieder in L⁶. -/
theorem integrable_lapseMajorant_pow6 (y : SegmentProfile) :
    Integrable (fun x => |lapseMajorant (y.y x)|^6) := by
  have hy : Integrable (fun x => (y.y x)^6) := by
    have h' := y.yL6.integrable_norm_pow (by decide)
    simpa only [Real.norm_eq_abs, abs_pow_six] using h'
  have hb : Integrable (fun x => (64:ℝ) * (y.y x)^6) := hy.const_mul 64
  refine hb.mono' ?_ ?_
  · simp only [abs_pow_six]
    exact AEStronglyMeasurable.pow
      (continuous_lapseMajorant.comp_aestronglyMeasurable y.yL6.aestronglyMeasurable) 6
  · filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) 6)]
    exact lapseMajorant_pow6_le (y.y x)

/-- Für ein Segmentprofil mit quartisch integrierbarem Gewicht ist die euklidische Norm des
    Majorant-Gradienten in L² und L⁴, und ihre Integrale werden durch `∫ |∇y|²` und
    `∫ e^{2y} |∇y|⁴` beherrscht (Schranken: Quadrat der Ableitung ≤ 1, vierte Potenz ≤ (256/81)·e^{2t}). -/
theorem majorant_grad_bounds (y : SegmentProfile)
    (hW4int : Integrable (fun x => Real.exp (2*y.y x)*(fieldGradientSq y x)^2)) :
    Integrable (fun z => gnormSq (morreyGrad y) z) ∧
    (∫ z, gnormSq (morreyGrad y) z) ≤ ∫ x, fieldGradientSq y x ∧
    Integrable (fun z => (gnormSq (morreyGrad y) z)^2) ∧
    (∫ z, (gnormSq (morreyGrad y) z)^2) ≤
      (256/81) * ∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2 := by
  have hy : AEStronglyMeasurable y.y volume := y.yL6.aestronglyMeasurable
  have hFint : Integrable (fun z => fieldGradientSq y z) := integrable_fieldGradientSq y
  have hF : AEStronglyMeasurable (fun z => fieldGradientSq y z) volume := hFint.1
  have hd : AEStronglyMeasurable (fun x => lapseMajorantDeriv (y.y x)) volume :=
    continuous_lapseMajorantDeriv.comp_aestronglyMeasurable hy
  have hnnF : ∀ z, 0 ≤ fieldGradientSq y z :=
    fun z => Finset.sum_nonneg fun i _ => sq_nonneg (y.grad i z)
  have hsq : ∀ t, (lapseMajorantDeriv t)^2 ≤ (1:ℝ) := by
    intro t
    have h : |lapseMajorantDeriv t|^2 ≤ (1:ℝ)^2 :=
      (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mpr (lapseMajorantDeriv_abs_le_one t)
    rwa [sq_abs, one_pow] at h
  have hgnorm : ∀ z, gnormSq (morreyGrad y) z =
      (lapseMajorantDeriv (y.y z))^2 * fieldGradientSq y z :=
    fun z => gnormSq_scale (fun x => lapseMajorantDeriv (y.y x)) y.grad z
  have hA1 : AEStronglyMeasurable (fun z => gnormSq (morreyGrad y) z) volume := by
    simp only [hgnorm]
    exact AEStronglyMeasurable.mul (AEStronglyMeasurable.pow hd 2) hF
  have hb1 : ∀ᵐ z ∂volume, gnormSq (morreyGrad y) z ≤ 1 * fieldGradientSq y z := by
    filter_upwards [] with z
    rw [hgnorm]
    exact mul_le_mul_of_nonneg_right (hsq (y.y z)) (hnnF z)
  have hA2 : AEStronglyMeasurable (fun z => (gnormSq (morreyGrad y) z)^2) volume :=
    AEStronglyMeasurable.pow hA1 2
  have hb2 : ∀ᵐ z ∂volume, (gnormSq (morreyGrad y) z)^2 ≤
      (256/81) * (Real.exp (2*y.y z)*(fieldGradientSq y z)^2) := by
    filter_upwards [] with z
    rw [hgnorm, mul_pow]
    calc ((lapseMajorantDeriv (y.y z))^2)^2 * (fieldGradientSq y z)^2
        = (lapseMajorantDeriv (y.y z))^4 * (fieldGradientSq y z)^2 := by ring
      _ ≤ ((256/81)*Real.exp (2*y.y z))*(fieldGradientSq y z)^2 :=
          mul_le_mul_of_nonneg_right (lapseMajorantDeriv_pow4_le_exp (y.y z)) (sq_nonneg _)
      _ = (256/81) * (Real.exp (2*y.y z)*(fieldGradientSq y z)^2) := by ring
  have hnn1 : ∀ᵐ z ∂volume, 0 ≤ gnormSq (morreyGrad y) z :=
    Filter.Eventually.of_forall fun z => gnormSq_nonneg _ _
  have hnn2 : ∀ᵐ z ∂volume, 0 ≤ (gnormSq (morreyGrad y) z)^2 :=
    Filter.Eventually.of_forall fun z => sq_nonneg _
  have i1 := integral_le_const_mul_of_ae_le _ _ 1 hA1 hFint hnn1 hb1
  have i2 := integral_le_const_mul_of_ae_le _ _ (256/81) hA2 hW4int hnn2 hb2
  refine ⟨i1.1, ?_, i2.1, i2.2⟩
  simpa only [one_mul] using i1.2

/-- P0 (Nachprüfung 11.12.2026): Die MemLp-Bedingungen eines Segmentprofils liefern die Messbarkeit
    von Feld und sämtlichen Gradientenkomponenten – also genau die Voraussetzungen, die `MorreyMixed`
    verlangt. Es wird keine neue physikalische Annahme eingeführt. -/
theorem segmentProfile_aestronglyMeasurable (y : SegmentProfile) :
    AEStronglyMeasurable y.y volume ∧ ∀ i, AEStronglyMeasurable (y.grad i) volume :=
  ⟨y.yL6.aestronglyMeasurable, fun i => (y.gradL2 i).aestronglyMeasurable⟩

/-- Dasselbe für den Majoranten der Lapse-Funktion und seinen Gradienten `morreyGrad`. -/
theorem morreyProfile_aestronglyMeasurable (y : SegmentProfile) :
    AEStronglyMeasurable (fun x => lapseMajorant (y.y x)) volume ∧
      ∀ i, AEStronglyMeasurable (morreyGrad y i) volume :=
  ⟨continuous_lapseMajorant.comp_aestronglyMeasurable y.yL6.aestronglyMeasurable,
    fun i => (continuous_lapseMajorantDeriv.comp_aestronglyMeasurable y.yL6.aestronglyMeasurable).mul
      (y.gradL2 i).aestronglyMeasurable⟩

/-- Die Lapse-Würfelschranke für ein Profil, aus der gemischten Morrey-Abschätzung (O1) und der
    Kettenregel des Majoranten (O2). Konstante: K·(16/9)·8πG/ℓ/2 = 36·√3·G/ℓ. -/
theorem lapse_cube_estimate_of_morrey (p : Parameters) (y : SegmentProfile)
    (hO1 : ∀ v g, MorreyMixed v g)
    (hchain : WeakGradient (fun x => lapseMajorant (y.y x)) (morreyGrad y))
    (hW4int : Integrable (fun x => Real.exp (2*y.y x)*(fieldGradientSq y x)^2)) :
    ∀ᵐ x ∂volume,
      (max 0 (1-Real.exp (y.y x/2)))^3 ≤ morreyC p * (W2 p y + W4 p y) := by
  have hb := majorant_grad_bounds y hW4int
  have h6 := integrable_lapseMajorant_pow6 y
  have hmeas := morreyProfile_aestronglyMeasurable y
  have hm := hO1 (fun x => lapseMajorant (y.y x)) (morreyGrad y) hmeas.1 hmeas.2 h6 hb.1 hb.2.2.1 hchain
  have hGp : 0 < p.G := p.GPos
  have hlp : 0 < p.ell := p.ellPos
  have hW2 : 0 ≤ W2 p y := W2_nonnegative p y
  have hW4 : 0 ≤ W4 p y := W4_nonnegative p y
  have hF1 : ∫ x, fieldGradientSq y x = 8*Real.pi*p.G * W2 p y := by
    unfold W2; field_simp
  have hF2 : ∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2 =
      (8*Real.pi*p.G/p.ell^2) * W4 p y := by
    unfold W4; field_simp
  have hF1nn : 0 ≤ ∫ x, fieldGradientSq y x := integral_nonneg fun _ => gnormSq_nonneg y.grad _
  have hF2nn : 0 ≤ ∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2 :=
    integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
  have hk : 0 ≤ morreyK := by unfold morreyK; positivity
  have hsB : Real.sqrt (∫ z, (gnormSq (morreyGrad y) z)^2) ≤
      (16/9) * Real.sqrt (∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2) := by
    refine le_trans (Real.sqrt_le_sqrt hb.2.2.2) ?_
    rw [show ((256/81:ℝ)) = ((16/9:ℝ))^2 from by norm_num, sqrt_sq_mul _ _ (by norm_num)]
  have hprod : morreyK * Real.sqrt (∫ z, gnormSq (morreyGrad y) z) *
      Real.sqrt (∫ z, (gnormSq (morreyGrad y) z)^2) ≤
      morreyK * ((16/9) * ((8*Real.pi*p.G/p.ell) * Real.sqrt (W2 p y * W4 p y))) := by
    calc morreyK * Real.sqrt (∫ z, gnormSq (morreyGrad y) z) *
          Real.sqrt (∫ z, (gnormSq (morreyGrad y) z)^2)
        = morreyK * (Real.sqrt (∫ z, gnormSq (morreyGrad y) z) *
            Real.sqrt (∫ z, (gnormSq (morreyGrad y) z)^2)) := by ring
      _ ≤ morreyK * (Real.sqrt (∫ x, fieldGradientSq y x) * ((16/9) *
            Real.sqrt (∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (Real.sqrt_le_sqrt hb.2.1) hsB (Real.sqrt_nonneg _)
              (Real.sqrt_nonneg _)) hk
      _ = morreyK * ((16/9) * (Real.sqrt (∫ x, fieldGradientSq y x) *
            Real.sqrt (∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2))) := by ring
      _ = morreyK * ((16/9) * Real.sqrt ((∫ x, fieldGradientSq y x) *
            (∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2))) := by
          rw [← Real.sqrt_mul hF1nn]
      _ = morreyK * ((16/9) * ((8*Real.pi*p.G/p.ell) * Real.sqrt (W2 p y * W4 p y))) := by
        rw [hF1, hF2]
        rw [show (8*Real.pi*p.G * W2 p y) * ((8*Real.pi*p.G/p.ell^2) * W4 p y) =
          (8*Real.pi*p.G/p.ell)^2 * (W2 p y * W4 p y) by field_simp]
        rw [sqrt_sq_mul _ _ (by positivity)]
  have hid : morreyK * (16/9) * (8*Real.pi*p.G/p.ell)/2 = morreyC p := by
    unfold morreyK morreyC; field_simp; ring
  have hgm : Real.sqrt (W2 p y * W4 p y) ≤ (W2 p y + W4 p y)/2 := sqrt_mul_le_add _ _ hW2 hW4
  have hlast : morreyK * ((16/9) * ((8*Real.pi*p.G/p.ell) * Real.sqrt (W2 p y * W4 p y))) ≤
      morreyC p * (W2 p y + W4 p y) := by
    have h1 : morreyK * (16/9) * (8*Real.pi*p.G/p.ell) * Real.sqrt (W2 p y * W4 p y) ≤
        morreyK * (16/9) * (8*Real.pi*p.G/p.ell) * ((W2 p y + W4 p y)/2) :=
      mul_le_mul_of_nonneg_left hgm (by positivity)
    calc morreyK * ((16/9) * ((8*Real.pi*p.G/p.ell) * Real.sqrt (W2 p y * W4 p y)))
        = morreyK * (16/9) * (8*Real.pi*p.G/p.ell) * Real.sqrt (W2 p y * W4 p y) := by ring
      _ ≤ morreyK * (16/9) * (8*Real.pi*p.G/p.ell) * ((W2 p y + W4 p y)/2) := h1
      _ = morreyC p * (W2 p y + W4 p y) := by rw [← hid]; ring
  filter_upwards [hm] with x hx
  have hle : (max 0 (1-Real.exp (y.y x/2)))^3 ≤ |lapseMajorant (y.y x)|^3 :=
    pow_le_pow_left₀ (le_max_left 0 _) (lapse_le_majorant (y.y x)) 3
  exact hle.trans (hx.trans (hprod.trans hlast))

/-! ### 4. T06 aus den offenen Verpflichtungen -/

/-- T06 folgt aus den beiden offenen Verpflichtungen (O1) `MorreyMixed` und (O2) `MajorantChainRule`.
    Der Zieltyp ist unverändert; die Konstante ist `morreyC p = 36·√3·G/ℓ`. -/
theorem quartic_positive_infimum_of_obligations (p : Parameters)
    (hO1 : ∀ v g, MorreyMixed v g) (hO2 : MajorantChainRule) :
    QuarticPositiveInfimumTarget p :=
  quartic_positive_infimum_of_lapse_cube p (C := morreyC p)
    (by have := p.GPos; have := p.ellPos; unfold morreyC; positivity)
    (fun u => lapse_cube_estimate_of_morrey p u.1.2 hO1 (hO2 u.1.2) u.2.2)

end SSZ.M1

#print axioms SSZ.M1.hasDerivAt_lapseMajorant
#print axioms SSZ.M1.lapse_le_majorant
#print axioms SSZ.M1.lapseMajorantDeriv_abs_le
#print axioms SSZ.M1.lapseMajorantDeriv_pow4_le
#print axioms SSZ.M1.lapseMajorant_abs_le_two
#print axioms SSZ.M1.lapseMajorant_pow6_le
#print axioms SSZ.M1.abs_pow_six
#print axioms SSZ.M1.gnormSq_scale
#print axioms SSZ.M1.integrable_fieldGradientSq
#print axioms SSZ.M1.integral_le_const_mul_of_ae_le
#print axioms SSZ.M1.sqrt_sq_mul
#print axioms SSZ.M1.sqrt_mul_le
#print axioms SSZ.M1.sqrt_mul_le_add
#print axioms SSZ.M1.continuous_lapseMajorant
#print axioms SSZ.M1.continuous_lapseMajorantDeriv
#print axioms SSZ.M1.integrable_lapseMajorant_pow6
#print axioms SSZ.M1.majorant_grad_bounds
#print axioms SSZ.M1.lapse_cube_estimate_of_morrey
#print axioms SSZ.M1.quartic_positive_infimum_of_obligations
#print axioms SSZ.M1.deriv_bound_all
#print axioms SSZ.M1.lapseMajorantDeriv_abs_le_one
#print axioms SSZ.M1.lapseMajorantDeriv_pow4_le_exp
#print axioms SSZ.M1.hasDerivAt_exp_half
#print axioms SSZ.M1.hasDerivAt_lapseMajorantDeriv
#print axioms SSZ.M1.abs_poly_le
#print axioms SSZ.M1.sum_pow_le
#print axioms SSZ.M1.lapseMajorantSecondDeriv_abs_le
#print axioms SSZ.M1.lipschitzWith_lapseMajorant
#print axioms SSZ.M1.lipschitzWith_lapseMajorantDeriv
#print axioms SSZ.M1.exp_half_sq
#print axioms SSZ.M1.exp_double
#print axioms SSZ.M1.exp_quarter
#print axioms SSZ.M1.lapseMajorantDeriv_closed
#print axioms SSZ.M1.deriv_bound_small
#print axioms SSZ.M1.deriv_abs_three_le_four
#print axioms SSZ.M1.deriv_bound_large
#print axioms SSZ.M1.lapseMajorantDeriv_abs_le_of_le
#print axioms SSZ.M1.lapseMajorantDeriv_abs_le_of_ge
#print axioms SSZ.M1.exp_half_sub_one_le
#print axioms SSZ.M1.one_sub_exp_half_le
#print axioms SSZ.M1.lapseMajorant_abs_le_of_abs_le
#print axioms SSZ.M1.gnormSq_nonneg
#print axioms SSZ.M1.segmentProfile_aestronglyMeasurable
#print axioms SSZ.M1.morreyProfile_aestronglyMeasurable
