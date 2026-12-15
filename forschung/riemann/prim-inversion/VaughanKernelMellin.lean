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
open scoped BigOperators Topology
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

/-! ### 5. Zweifache partielle Integration und Polaufhebung bei `s = 0` -/

/-- Für `φ ∈ C²` mit Träger in `[a, b]` (`0 < a ≤ b`) gilt auf ganz `ℂ` die exakte
Mellin-Identität `Mellin(W)(s) = s * (s + 1) * Mellin(φ)(s)` für `W(y) = y² φ''(y)`. -/
theorem mellin_vaughanW_eq_s_mul_s_add_one (φ : ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC2 : ContDiff ℝ 2 φ)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hdφa : deriv φ a = 0) (hdφb : deriv φ b = 0)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc a b → φ y = 0 ∧ iteratedDeriv 2 φ y = 0)
    (s : ℂ) :
    mellinTransform (vaughanW φ) s = s * (s + 1) * mellinTransform φ s := by
  have hIoi_W : mellinTransform (vaughanW φ) s =
      ∫ y in a..b, (y : ℂ) ^ (s + 1) * iteratedDeriv 2 φ y := by
    unfold mellinTransform
    have hvan : ∀ y ∈ Set.Ioi (0 : ℝ), y ∉ Set.Icc a b →
        vaughanW φ y * (y : ℂ) ^ (s - 1) = 0 := by
      intro y _ hy
      simp [vaughanW, (hsupp y hy).2]
    have hIcc_eq : ∫ y in Set.Ioi (0 : ℝ), vaughanW φ y * (y : ℂ) ^ (s - 1) =
        ∫ y in Set.Icc a b, vaughanW φ y * (y : ℂ) ^ (s - 1) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1; ext y
      by_cases hy : y ∈ Set.Icc a b
      · have hy_pos : y ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le ha hy.1
        simp [hy, hy_pos]
      · by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
        · simp [hy, hy0, hvan y hy0 hy]
        · simp [hy, hy0]
    have hIoc : ∫ y in Set.Icc a b, vaughanW φ y * (y : ℂ) ^ (s - 1) =
        ∫ y in Set.Ioc a b, vaughanW φ y * (y : ℂ) ^ (s - 1) :=
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
    rw [hIcc_eq, hIoc, ← intervalIntegral.integral_of_le hab]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le hab] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy_pos.ne'
    unfold vaughanW
    have hcpow : (y : ℂ) ^ 2 * (y : ℂ) ^ (s - 1) = (y : ℂ) ^ (s + 1) := by
      have h2 : (y : ℂ) ^ (2 : ℕ) = (y : ℂ) ^ (2 : ℂ) := by simp
      rw [h2, ← Complex.cpow_add _ _ hy_ne]
      congr 1
      ring
    calc
      ((y : ℂ) ^ 2 * iteratedDeriv 2 φ y) * (y : ℂ) ^ (s - 1)
          = ((y : ℂ) ^ 2 * (y : ℂ) ^ (s - 1)) * iteratedDeriv 2 φ y := by ring
      _ = (y : ℂ) ^ (s + 1) * iteratedDeriv 2 φ y := by rw [hcpow]
  have hIoi_φ : mellinTransform φ s =
      ∫ y in a..b, φ y * (y : ℂ) ^ (s - 1) := by
    unfold mellinTransform
    have hvan : ∀ y ∈ Set.Ioi (0 : ℝ), y ∉ Set.Icc a b →
        φ y * (y : ℂ) ^ (s - 1) = 0 := by
      intro y _ hy
      simp [(hsupp y hy).1]
    have hIcc_eq : ∫ y in Set.Ioi (0 : ℝ), φ y * (y : ℂ) ^ (s - 1) =
        ∫ y in Set.Icc a b, φ y * (y : ℂ) ^ (s - 1) := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
        ← MeasureTheory.integral_indicator measurableSet_Icc]
      congr 1; ext y
      by_cases hy : y ∈ Set.Icc a b
      · have hy_pos : y ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le ha hy.1
        simp [hy, hy_pos]
      · by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
        · simp [hy, hy0, hvan y hy0 hy]
        · simp [hy, hy0]
    have hIoc : ∫ y in Set.Icc a b, φ y * (y : ℂ) ^ (s - 1) =
        ∫ y in Set.Ioc a b, φ y * (y : ℂ) ^ (s - 1) :=
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
    rw [hIcc_eq, hIoc, ← intervalIntegral.integral_of_le hab]
  -- Zweifache partielle Integration mittels Stammfunktion
  -- F₁(y) = y^(s+1) * φ'(y) - (s+1) * y^s * φ(y)
  have hderiv : ∀ y ∈ Set.uIcc a b,
      HasDerivAt
        (fun t : ℝ => (t : ℂ) ^ (s + 1) * deriv φ t - (s + 1) * (t : ℂ) ^ s * φ t)
        ((y : ℂ) ^ (s + 1) * iteratedDeriv 2 φ y - s * (s + 1) * (φ y * (y : ℂ) ^ (s - 1)))
        y := by
    intro y hy
    rw [Set.uIcc_of_le hab] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le ha hy.1
    have hy_slit : (y : ℂ) ∈ Complex.slitPlane := Or.inl hy_pos
    have hpow1 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (s + 1)) ((s + 1) * (y : ℂ) ^ s) y := by
      have hc := ((Complex.hasStrictDerivAt_cpow_const (c := s + 1) hy_slit).hasDerivAt).comp_ofReal
      convert hc using 1
      ring_nf
    have hpow0 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (y : ℂ) ^ (s - 1)) y :=
      ((Complex.hasStrictDerivAt_cpow_const (c := s) hy_slit).hasDerivAt).comp_ofReal
    have hd2 : HasDerivAt (deriv φ) (iteratedDeriv 2 φ y) y := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have hC11 : ContDiff ℝ ((1 : ℕ∞) + 1) φ := by simpa [one_add_one_eq_two] using hC2
      have hcd1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.mp hC11).2.2
      exact (hcd1.differentiable (by norm_num) y).hasDerivAt
    have hd1 : HasDerivAt φ (deriv φ y) y :=
      (hC2.differentiable (by norm_num) y).hasDerivAt
    have hterm1 := hpow1.mul hd2
    have hterm2 := ((hpow0.const_mul (s + 1)).mul hd1)
    convert hterm1.sub hterm2 using 1
    ring
  have hint1 : IntervalIntegrable
      (fun y : ℝ => (y : ℂ) ^ (s + 1) * iteratedDeriv 2 φ y) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hpow_cont : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (s + 1)) (Set.Icc a b) := by
      intro y hy
      exact ((continuousAt_cpow_const (Or.inl (lt_of_lt_of_le ha hy.1))).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    exact hpow_cont.mul (hC2.continuous_iteratedDeriv 2 (by norm_num)).continuousOn
  have hint2 : IntervalIntegrable
      (fun y : ℝ => s * (s + 1) * (φ y * (y : ℂ) ^ (s - 1))) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hab]
    have hpow_cont : ContinuousOn (fun y : ℝ => (y : ℂ) ^ (s - 1)) (Set.Icc a b) := by
      intro y hy
      exact ((continuousAt_cpow_const (Or.inl (lt_of_lt_of_le ha hy.1))).comp
        Complex.continuous_ofReal.continuousAt).continuousWithinAt
    exact continuousOn_const.mul (hC2.continuous.continuousOn.mul hpow_cont)
  have hzero : ∫ y in a..b,
      ((y : ℂ) ^ (s + 1) * iteratedDeriv 2 φ y - s * (s + 1) * (φ y * (y : ℂ) ^ (s - 1))) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2),
      hφa, hφb, hdφa, hdφb]
    ring
  rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul] at hzero
  rw [hIoi_W, hIoi_φ]
  exact sub_eq_zero.mp hzero

/-- **Polaufhebung bei `s = 0`:** Für den konkreten Vaughan-Kern `W(y) = y² φ''(y)`
hebt `Mellin(W)(s) = s(s+1) Mellin(φ)(s)` den Pol von `ζ(1 + s)` bei `s = 0` exakt auf:
$$\lim_{s \to 0, s \ne 0} \zeta(1 + s)\,\widehat{W}_M(s) = \widehat{\varphi}_M(0).$$ -/
theorem vaughanK_mellin_tendsto_zero (φ : ℝ → ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hC2 : ContDiff ℝ 2 φ)
    (hφa : φ a = 0) (hφb : φ b = 0)
    (hdφa : deriv φ a = 0) (hdφb : deriv φ b = 0)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc a b → φ y = 0 ∧ iteratedDeriv 2 φ y = 0) :
    Tendsto (fun s : ℂ => riemannZeta (1 + s) * mellinTransform (vaughanW φ) s)
      (𝓝[≠] (0 : ℂ)) (𝓝 (mellinTransform φ 0)) := by
  have hzeta : Tendsto (fun s : ℂ => s * riemannZeta (1 + s)) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hmap : Tendsto (fun s : ℂ => 1 + s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
          continuousAt_id.continuousWithinAt
        simpa using (tendsto_const_nhds (x := (1 : ℂ))).add hid
      · filter_upwards [self_mem_nhdsWithin] with s hs
        simpa [add_eq_left] using hs
    have hres := riemannZeta_residue_one.comp hmap
    refine hres.congr fun s => ?_
    simp [add_sub_cancel_left]
  have hs1 : Tendsto (fun s : ℂ => s + 1) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    have hid : Tendsto (fun s : ℂ => s) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
      continuousAt_id.continuousWithinAt
    simpa using hid.add tendsto_const_nhds
  have hmellin_cont : Continuous (fun s : ℂ => mellinTransform φ s) := by
    have heq : (fun s : ℂ => mellinTransform φ s) =
        fun s : ℂ => ∫ y in a..b, φ y * ((max y a : ℝ) : ℂ) ^ (s - 1) := by
      ext s
      unfold mellinTransform
      have hvan : ∀ y ∈ Set.Ioi (0 : ℝ), y ∉ Set.Icc a b →
          φ y * (y : ℂ) ^ (s - 1) = 0 := by
        intro y _ hy
        simp [(hsupp y hy).1]
      have hIcc_eq : ∫ y in Set.Ioi (0 : ℝ), φ y * (y : ℂ) ^ (s - 1) =
          ∫ y in Set.Icc a b, φ y * (y : ℂ) ^ (s - 1) := by
        rw [← MeasureTheory.integral_indicator measurableSet_Ioi,
          ← MeasureTheory.integral_indicator measurableSet_Icc]
        congr 1; ext y
        by_cases hy : y ∈ Set.Icc a b
        · have hy_pos : y ∈ Set.Ioi (0 : ℝ) := lt_of_lt_of_le ha hy.1
          simp [hy, hy_pos]
        · by_cases hy0 : y ∈ Set.Ioi (0 : ℝ)
          · simp [hy, hy0, hvan y hy0 hy]
          · simp [hy, hy0]
      have hIoc : ∫ y in Set.Icc a b, φ y * (y : ℂ) ^ (s - 1) =
          ∫ y in Set.Ioc a b, φ y * (y : ℂ) ^ (s - 1) :=
        MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc.symm
      rw [hIcc_eq, hIoc, ← intervalIntegral.integral_of_le hab]
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hab] at hy
      rw [max_eq_left hy.1]
    rw [heq]
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ a b
    refine (hC2.continuous.comp continuous_snd).mul ?_
    rw [continuous_iff_continuousAt]
    intro p
    have hp_pos : 0 < max p.2 a := lt_of_lt_of_le ha (le_max_right _ _)
    have hcp : ContinuousAt (fun q : ℂ × ℂ => q.1 ^ q.2) (((max p.2 a : ℝ) : ℂ), p.1 - 1) :=
      continuousAt_cpow (p := (((max p.2 a : ℝ) : ℂ), p.1 - 1)) (Or.inl hp_pos)
    have hmap : ContinuousAt (fun q : ℂ × ℝ => (((max q.2 a : ℝ) : ℂ), q.1 - 1)) p :=
      (Complex.continuous_ofReal.continuousAt.comp
        (continuous_snd.continuousAt.max continuousAt_const)).prodMk
        (continuous_fst.continuousAt.sub continuousAt_const)
    exact hcp.tendsto.comp hmap.tendsto
  have hprod : Tendsto
      (fun s : ℂ => (s * riemannZeta (1 + s)) * ((s + 1) * mellinTransform φ s))
      (𝓝[≠] (0 : ℂ)) (𝓝 (1 * (1 * mellinTransform φ 0))) :=
    hzeta.mul (hs1.mul (hmellin_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  have hprod' : Tendsto
      (fun s : ℂ => (s * riemannZeta (1 + s)) * ((s + 1) * mellinTransform φ s))
      (𝓝[≠] (0 : ℂ)) (𝓝 (mellinTransform φ 0)) := by
    simpa using hprod
  refine hprod'.congr fun s => ?_
  rw [mellin_vaughanW_eq_s_mul_s_add_one φ ha hab hC2 hφa hφb hdφa hdφb hsupp s]
  ring

end RH.VaughanKernelMellin

#print axioms RH.VaughanKernelMellin.vaughanW_zero_moment
#print axioms RH.VaughanKernelMellin.mellin_scaled_term
#print axioms RH.VaughanKernelMellin.mellin_vaughanK_eq_zeta_mul_mellin_W
#print axioms RH.VaughanKernelMellin.fourier_k_log_eq_mellin
#print axioms RH.VaughanKernelMellin.vaughan_bilinear_B_eq_zeta_fourier
#print axioms RH.VaughanKernelMellin.mellin_vaughanW_eq_s_mul_s_add_one
#print axioms RH.VaughanKernelMellin.vaughanK_mellin_tendsto_zero
