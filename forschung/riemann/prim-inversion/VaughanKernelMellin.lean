import Mathlib
import TorusMoebiusMellin
import SignedNearFrequencyProducer

/-!
# Vaughan-Produktkern: Nullmoment, Mellin-Zeta-Faktorisierung und Torus-Kopplung

Dieses Modul formalisiert die konkrete Mellin–Fourier-Struktur des Vaughan-Produktkerns:
$$W(y) = y^2 \varphi''(y), \qquad K(y) = \sum_{m \ge 1} \frac{W(my)}{m}, \qquad k(v) = e^{-v/2} K(e^v).$$

Enthaltene exakt bewiesene Aussagen:
1. **Nullmomentbedingung (`vaughanW_zero_moment`):**
   Verschwindet $\varphi$ samt Ableitung an den Rändern $a, b$ ($0 < a \le b$), so gilt
   $$\int_a^b W(y)\,y^{-1}\,dy = \int_a^b y\,\varphi''(y)\,dy = 0.$$
   (Dadurch hebt $\widehat{W}_M(0) = 0$ den Pol von $\zeta(1 + s)$ bei $s = 0$ auf.)
2. **Mellin-Faktorisierung im Konvergenzbereich (`mellin_vaughanK_eq_zeta_mul_mellin_W`):**
   Für $\operatorname{Re}(s) > 0$ und geeignete Summierbarkeitsbedingungen gilt
   $$\widehat{K}_M(s) = \zeta(1 + s)\,\widehat{W}_M(s).$$
3. **Logarithmische Fourier–Mellin-Identität (`fourier_k_log_eq_mellin`):**
   $$\int_{\mathbb{R}} e^{-v/2} K(e^v) e^{-itv}\,dv = \widehat{K}_M\!\left(-\frac{1}{2} - it\right).$$
4. **Einsetzen in die Torus–Möbius–Mellin-Brücke (`vaughan_bilinear_B_eq_zeta_fourier`):**
   Unter expliziter Fourier-Inversions- und analytischer Fortsetzungsannahme
   $\widehat{k}(t) = \zeta(\frac{1}{2} - it)\,\widehat{W}_M(-\frac{1}{2} - it)$ folgt
   $$-B(X) = S(X) = \frac{1}{2\pi\sqrt{X}} \int_{\mathbb{R}}
     \zeta\!\left(\frac{1}{2} - it\right)\,\widehat{W}_M\!\left(-\frac{1}{2} - it\right)
     e^{-it\log X}\,M_H(t)^2\,dt.$$
-/

noncomputable section
namespace RH.VaughanKernelMellin

open Complex MeasureTheory Filter Set
open scoped BigOperators
open RH.TorusMoebiusMellin
open RH.SignedNearFrequencyProducer

/-- Mellin-Transformierte `∫_{y > 0} F(y) y^{s - 1} dy`. -/
def mellinTransform (F : ℝ → ℂ) (s : ℂ) : ℂ :=
  ∫ y in Set.Ioi (0 : ℝ), F y * (y : ℂ) ^ (s - 1)

/-- Konkreter Vaughan-Fensterkern `W(y) = y^2 φ''(y)`. -/
def vaughanW (φ : ℝ → ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ 2 * iteratedDeriv 2 φ y

/-- Vaughan-Produktkern `K(y) = ∑_{m ≥ 1} W(m y) / m`. -/
def vaughanK (W : ℝ → ℂ) (y : ℝ) : ℂ :=
  ∑' m : ℕ, if m = 0 then 0 else W ((m : ℝ) * y) / (m : ℂ)

/-- Logarithmischer Fourier-Kern `k(v) = exp(-v/2) K(exp v)`. -/
def k_log (K : ℝ → ℂ) (v : ℝ) : ℂ :=
  Complex.exp (-((v : ℂ) / 2)) * K (Real.exp v)

/-! ### 1. Nullmomentbedingung `∫_a^b y φ''(y) dy = 0` -/

/-- **Nullmoment von `W(y) = y^2 φ''(y)`:**
Gilt für $\varphi \in C^2$ auf $[a, b]$ ($0 < a \le b$), dass $\varphi(a)=\varphi(b)=0$ und
$\varphi'(a)=\varphi'(b)=0$, so verschwindet das Nullmoment $\int_a^b W(y)\,y^{-1}\,dy = 0$. -/
theorem vaughanW_zero_moment (φ : ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC2 : ContDiff ℝ 2 φ)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hdφa : deriv φ a = 0) (hdφb : deriv φ b = 0) :
    ∫ y in a..b, vaughanW φ y * (y : ℂ)⁻¹ = 0 := by
  have hint_eq : ∀ y ∈ Set.Icc a b,
      vaughanW φ y * (y : ℂ)⁻¹ = (y : ℂ) * iteratedDeriv 2 φ y := by
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    unfold vaughanW
    field_simp [hy_ne]
  have hcongr : ∫ y in a..b, vaughanW φ y * (y : ℂ)⁻¹ =
      ∫ y in a..b, (y : ℂ) * iteratedDeriv 2 φ y := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hab] at hy
    exact hint_eq y hy
  rw [hcongr]
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ => (t : ℂ) * deriv φ t - φ t) ((y : ℂ) * iteratedDeriv 2 φ y) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ y) y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hC11 : ContDiff ℝ ((1 : ℕ∞) + 1) φ := by simpa [one_add_one_eq_two] using hC2
      have hcd1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hC11).2.2
      exact (hcd1.differentiable (by norm_num) y).hasDerivAt
    have h3 : HasDerivAt φ (deriv φ y) y :=
      (hC2.differentiable (by norm_num) y).hasDerivAt
    have hmul := (h1.mul h2).sub h3
    convert hmul using 1
    ring
  have hint : IntervalIntegrable (fun y : ℝ => (y : ℂ) * iteratedDeriv 2 φ y) volume a b := by
    refine Continuous.intervalIntegrable ?_ a b
    exact Complex.continuous_ofReal.mul (hC2.continuous_iteratedDeriv 2 (by norm_num))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, hφa, hφb, hdφa, hdφb]
  ring

/-! ### 2. Mellin-Faktorisierung `Mellin(K)(s) = ζ(1 + s) * Mellin(W)(s)` -/

/-- Skalierungsidentität für einen einzelnen Summanden `∫_{y > 0} (W(my)/m) y^{s-1} dy = m^{-(1+s)} Mellin(W)(s)`
für `m ≥ 1`. -/
theorem mellin_scaled_term (W : ℝ → ℂ) {m : ℕ} (hm : 1 ≤ m) (s : ℂ) :
    ∫ y in Set.Ioi (0 : ℝ), (W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1) =
      (m : ℂ) ^ (-(1 + s)) * mellinTransform W s := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm_pos.ne'
  -- Substitution u = m * y on Ioi 0
  have hsub :
      (∫ y in Set.Ioi (0 : ℝ), W ((m : ℝ) * y) * (((m : ℝ) * y : ℝ) : ℂ) ^ (s - 1)) =
        (m : ℝ)⁻¹ • ∫ u in Set.Ioi (0 : ℝ), W u * (u : ℂ) ^ (s - 1) := by
    simpa [Set.Ioi] using
      (MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ => W u * (u : ℂ) ^ (s - 1)) 0 hm_pos)
  have hterm : ∀ y ∈ Set.Ioi (0 : ℝ),
      (W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1) =
        (m : ℂ) ^ (-s) * (W ((m : ℝ) * y) * (((m : ℝ) * y : ℝ) : ℂ) ^ (s - 1)) := by
    intro y hy
    have hy_pos : (0 : ℝ) < y := hy
    have hmul : (((m : ℝ) * y : ℝ) : ℂ) ^ (s - 1) =
        (m : ℂ) ^ (s - 1) * (y : ℂ) ^ (s - 1) := by
      push_cast
      exact Complex.mul_cpow_ofReal_nonneg hm_pos.le hy_pos.le (s - 1)
    rw [hmul]
    have hpow : (m : ℂ) ^ (-s) * (m : ℂ) ^ (s - 1) = (m : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hm_ne]
      rw [show -s + (s - 1) = -1 by ring, Complex.cpow_neg_one]
    calc (W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1)
        = (m : ℂ)⁻¹ * (W ((m : ℝ) * y) * (y : ℂ) ^ (s - 1)) := by ring
      _ = ((m : ℂ) ^ (-s) * (m : ℂ) ^ (s - 1)) * (W ((m : ℝ) * y) * (y : ℂ) ^ (s - 1)) := by rw [hpow]
      _ = (m : ℂ) ^ (-s) * (W ((m : ℝ) * y) * ((m : ℂ) ^ (s - 1) * (y : ℂ) ^ (s - 1))) := by ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hterm,
    MeasureTheory.integral_const_mul, hsub]
  unfold mellinTransform
  rw [Complex.real_smul]
  have hpow2 : (m : ℂ) ^ (-s) * ((m : ℝ)⁻¹ : ℂ) = (m : ℂ) ^ (-(1 + s)) := by
    have hinv : ((m : ℝ)⁻¹ : ℂ) = (m : ℂ) ^ (-1 : ℂ) := by
      rw [Complex.cpow_neg_one]; push_cast; rfl
    rw [hinv, ← Complex.cpow_add _ _ hm_ne]
    congr 1; ring
  push_cast at hpow2 ⊢
  rw [← mul_assoc, hpow2]

/-- **Mellin-Faktorisierung des Vaughan-Produktkerns:**
Im absoluten Konvergenzbereich `0 < s.re` gilt unter Vertauschbarkeit von Summe und Integral
`Mellin(vaughanK W)(s) = riemannZeta (1 + s) * Mellin(W)(s)`. -/
theorem mellin_vaughanK_eq_zeta_mul_mellin_W (W : ℝ → ℂ) {s : ℂ} (hs : 0 < s.re)
    (hint : ∀ m : ℕ, 1 ≤ m →
      IntegrableOn (fun y : ℝ => (W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1)) (Set.Ioi 0))
    (hsumm : Summable (fun m : ℕ =>
      ∫ y in Set.Ioi (0 : ℝ), ‖(if m = 0 then (0 : ℂ) else W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1)‖)) :
    mellinTransform (vaughanK W) s = riemannZeta (1 + s) * mellinTransform W s := by
  unfold mellinTransform vaughanK
  have hcongr : (∫ y in Set.Ioi (0 : ℝ),
      (∑' m : ℕ, if m = 0 then 0 else W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1)) =
      ∫ y in Set.Ioi (0 : ℝ),
        ∑' m : ℕ, (if m = 0 then (0 : ℂ) else W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    rw [← tsum_mul_right]
  rw [hcongr]
  have hint_m : ∀ m : ℕ,
      IntegrableOn (fun y : ℝ => (if m = 0 then (0 : ℂ) else W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1))
        (Set.Ioi 0) := by
    intro m
    by_cases hm0 : m = 0
    · subst hm0; simp
    · simpa [hm0] using hint m (Nat.pos_of_ne_zero hm0)
  have hne_top : (∑' m : ℕ, ∫⁻ y in Set.Ioi (0 : ℝ),
      ‖(if m = 0 then (0 : ℂ) else W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1)‖ₑ) ≠ ⊤ := by
    have h_eq : (fun m : ℕ => ∫⁻ y in Set.Ioi (0 : ℝ),
        ‖(if m = 0 then (0 : ℂ) else W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1)‖ₑ) =
        fun m : ℕ => ENNReal.ofReal
          (∫ y in Set.Ioi (0 : ℝ), ‖(if m = 0 then (0 : ℂ) else W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1)‖) := by
      ext m
      exact (MeasureTheory.ofReal_integral_norm_eq_lintegral_enorm (hint_m m)).symm
    rw [h_eq, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => integral_nonneg fun _ => norm_nonneg _) hsumm]
    exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.integral_tsum (fun m => (hint_m m).aestronglyMeasurable) hne_top]
  have hterm_eq : (fun m : ℕ => ∫ y in Set.Ioi (0 : ℝ),
      (if m = 0 then (0 : ℂ) else W ((m : ℝ) * y) / (m : ℂ)) * (y : ℂ) ^ (s - 1)) =
      fun m : ℕ => (1 / (m : ℂ) ^ (1 + s)) * mellinTransform W s := by
    ext m
    by_cases hm0 : m = 0
    · subst hm0
      have hne : (1 + s : ℂ) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      simp [hne]
    · simp only [hm0, ↓reduceIte]
      rw [mellin_scaled_term W (Nat.pos_of_ne_zero hm0) s]
      congr 1
      rw [Complex.cpow_neg, one_div]
  rw [hterm_eq, tsum_mul_right]
  congr 1
  have hs1 : 1 < (1 + s).re := by simp; linarith
  exact (zeta_eq_tsum_one_div_nat_cpow hs1).symm

/-! ### 3. Logarithmische Fourier–Mellin-Identität `Fourier(k_log K)(t) = Mellin(K)(-1/2 - it)` -/

/-- Exakte Fourier–Mellin-Korrespondenz für `k_log K v = exp(-v/2) K(exp v)`:
`∫_{ℝ} k_log K v * exp(-I t v) dv = Mellin(K)(-1/2 - I t)`. -/
theorem fourier_k_log_eq_mellin (K : ℝ → ℂ) (t : ℝ) :
    (∫ v : ℝ, k_log K v * Complex.exp (-Complex.I * t * v)) =
      mellinTransform K (-(1 / 2 : ℂ) - Complex.I * t) := by
  have hsub := MeasureTheory.integral_comp_exp
    (fun y : ℝ => K y * (y : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * t - 1))
  unfold mellinTransform
  rw [← hsub]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  dsimp only
  unfold k_log
  have hcpow : ((Real.exp v : ℝ) : ℂ) ^ (-(1 / 2 : ℂ) - Complex.I * t - 1) =
      Complex.exp (-((v : ℂ) / 2) - Complex.I * t * v - v) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
      ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    congr 1
    ring
  rw [Complex.real_smul, hcpow, Complex.ofReal_exp]
  calc Complex.exp (-((v : ℂ) / 2)) * K (Real.exp v) * Complex.exp (-Complex.I * t * v)
      = K (Real.exp v) * (Complex.exp (-((v : ℂ) / 2)) * Complex.exp (-Complex.I * t * v)) := by ring
    _ = K (Real.exp v) * (Complex.exp (v : ℂ) * Complex.exp (-((v : ℂ) / 2) - Complex.I * t * v - v)) := by
        congr 1
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        ring
    _ = Complex.exp (v : ℂ) * (K (Real.exp v) * Complex.exp (-((v : ℂ) / 2) - Complex.I * t * v - v)) := by ring

/-! ### 4. Einsetzen in die Torus–Möbius–Mellin-Brücke -/

/-- **Vaughan–Zeta–Torus-Darstellung:**
Unter den analytischen Fortsetzungs- und Fourier-Inversionsvoraussetzungen
`khat t = riemannZeta (1/2 - I*t) * mellinTransform W (-1/2 - I*t)` folgt aus
`TorusMoebiusMellin.bilinear_B_eq_fourier_M_sq` unmittelbar die explizite
Zeta-gewichtete Torus-Darstellung für `-B_signed = S_signed`. -/
theorem vaughan_bilinear_B_eq_zeta_fourier (H : ℕ) {X : ℝ} (hX : 0 < X)
    (W k : ℝ → ℂ)
    (hk : ∀ y > 0, vaughanK W y = (Real.sqrt y : ℂ) * k (Real.log y))
    (hkhat_int : Integrable (fun t : ℝ =>
      riemannZeta ((1 / 2 : ℂ) - Complex.I * t) * mellinTransform W (-(1 / 2 : ℂ) - Complex.I * t)))
    (hinv : ∀ v : ℝ, k v = (1 / (2 * Real.pi : ℂ)) *
      ∫ t : ℝ, (riemannZeta ((1 / 2 : ℂ) - Complex.I * t) *
        mellinTransform W (-(1 / 2 : ℂ) - Complex.I * t)) * Complex.exp (Complex.I * t * v)) :
    -(B_signed H X (vaughanK W)) =
      (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
        ∫ t : ℝ, (riemannZeta ((1 / 2 : ℂ) - Complex.I * t) *
          mellinTransform W (-(1 / 2 : ℂ) - Complex.I * t)) *
          Complex.exp (-Complex.I * t * Real.log X) * (M_poly H t) ^ 2 := by
  rw [neg_B_signed_eq_S_signed]
  have hS_congr : S_signed H X (vaughanK W) =
      S_signed H X (fun y => (Real.sqrt y : ℂ) * k (Real.log y)) := by
    unfold S_signed
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
    rw [hk _ (div_pos (mul_pos ha_pos hb_pos) hX)]
  rw [hS_congr]
  unfold S_signed
  exact bilinear_B_eq_fourier_M_sq H hX k
    (fun t : ℝ => riemannZeta ((1 / 2 : ℂ) - Complex.I * t) *
      mellinTransform W (-(1 / 2 : ℂ) - Complex.I * t))
    hkhat_int hinv

end RH.VaughanKernelMellin

#print axioms RH.VaughanKernelMellin.vaughanW_zero_moment
#print axioms RH.VaughanKernelMellin.mellin_scaled_term
#print axioms RH.VaughanKernelMellin.mellin_vaughanK_eq_zeta_mul_mellin_W
#print axioms RH.VaughanKernelMellin.fourier_k_log_eq_mellin
#print axioms RH.VaughanKernelMellin.vaughan_bilinear_B_eq_zeta_fourier
