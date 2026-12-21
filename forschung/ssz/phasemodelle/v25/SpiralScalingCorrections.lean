import Mathlib

/-!
# Spiral- und Segmentierungskorrekturen zu den Originalarbeiten

Mathematische Präzisierungen (keine Ersetzung der Originale) zu
„Segmented Spacetime – π and φ as Structural Constants" und
„Segmented Spacetime – Solution to the paradox of singularities":

* **Effektiver Spiralquotient.** Der im Paper verwendete Quotient `2s(π)/D` mit `D = r₀(e^{kπ} − 1)` ist die
  Radiendifferenz, nicht der euklidische Abstand gegenüberliegender Spiralpunkte `D_geo = r₀(e^{kπ} + 1)`.
  Mit `D_geo` lautet der normierte Halbspiralquotient `Π(k) = (2√(1+k²)/k)·tanh(kπ/2)` und hat den
  regulären Kreisgrenzfall `lim_{k→0} Π(k) = π`. Für die goldene Vierteldrehung `k_φ = 2 ln φ/π` ist
  `Π(k_φ) = √(π² + 4 ln²φ)/(√5·ln φ)` (numerisch 3,05357). Das mathematische `π` bleibt konstant.
* **Skalierungsschwelle.** Die Anzahl goldener Skalierungsschritte von `s₀` bis zu einer Länge `ℓ` ist
  `⌈ln(s₀/ℓ)/ln φ⌉` und hängt vom Ausgangsmaßstab ab; eine universelle Grenze „42" folgt nicht.
* **Original logarithmische Segmentierung.** `N(r) = N₀ + (4/(bπ))|ln(r/a)|` erfüllt die exakte
  Inversionssymmetrie `N(r) = N(a²/r)`; die gerichtete Fassung `σ(r) = log_φ(r/a)` erhält die
  verlorene Richtungsinformation (`r = a·φ^σ`).
* **Rapiditätsbrücke** (Identifikation `η = ln q` vorausgesetzt): `β = (q−q⁻¹)/(q+q⁻¹) = tanh ln q`,
  `γ = (q+q⁻¹)/2 = cosh ln q`, `E_kin = (mc²/2)(q+q⁻¹−2) = (mc²/2)(q−1)²/q`.
-/

open Matrix Real

-- Notation `φ` = `Real.goldenRatio` (Mathlib-Scope `goldenRatio`; `open Real` allein aktiviert sie nicht).
open scoped goldenRatio

open scoped Topology

namespace CarmenCore.V25

open Filter

/-- Normierter Halbspiralquotient `Π(k) = 2 s(π)/D_geo`. -/
noncomputable def spiralQuotient (k : ℝ) : ℝ := 2 * Real.sqrt (1 + k ^ 2) / k * Real.tanh (k * Real.pi / 2)

/-- Regulärer Kreisgrenzfall. -/
theorem spiralQuotient_limit_pi : Tendsto spiralQuotient (𝓝[>] 0) (𝓝 Real.pi) := by
  have hπ : (0:ℝ) < Real.pi := Real.pi_pos
  have hkey : Tendsto (fun t : ℝ => Real.tanh t / t) (𝓝[>] 0) (𝓝 1) := by
    have hfn : Real.tanh = fun x : ℝ =>
        (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)) := funext Real.tanh_eq
    have h1 : HasDerivAt (fun x : ℝ => Real.exp x) 1 0 := by
      simpa using Real.hasDerivAt_exp 0
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
      rw [← funext fun x => (Real.exp_neg x).symm]
      have h := h1.inv (by simp)
      rw [show (-(1:ℝ) / Real.exp 0 ^ 2) = -1 by norm_num] at h
      exact h
    have hnum : HasDerivAt (fun x : ℝ => Real.exp x - Real.exp (-x)) (1 - -1) 0 := h1.sub h2
    have hden : HasDerivAt (fun x : ℝ => Real.exp x + Real.exp (-x)) (1 + -1) 0 := h1.add h2
    have hhd : HasDerivAt Real.tanh 1 0 := by
      rw [hfn]
      have h := HasDerivAt.div hnum hden (by norm_num [Real.exp_zero, neg_zero])
      rw [show (Real.exp (0:ℝ) + Real.exp (-0) : ℝ) = 2 by norm_num] at h
      rw [show (Real.exp (0:ℝ) - Real.exp (-0) : ℝ) = 0 by norm_num] at h
      rw [show (((1:ℝ) - -1) * 2 - 0 * (1 + -1)) / 2 ^ 2 = 1 by norm_num] at h
      exact h
    have hstep := HasDerivAt.tendsto_slope_zero_right hhd
    have heq : (fun t : ℝ => Real.tanh t / t)
        = fun t => t⁻¹ • (Real.tanh (0 + t) - Real.tanh 0) := by
      funext t
      simp only [Real.tanh_zero, sub_zero, zero_add, smul_eq_mul]
      ring
    rw [heq]
    exact hstep
  have hfun : spiralQuotient
      = fun k : ℝ => 2 * Real.sqrt (1 + k ^ 2)
          * ((Real.pi / 2) * (Real.tanh (k * Real.pi / 2) / (k * Real.pi / 2))) := by
    funext k
    simp only [spiralQuotient]
    by_cases hk : k = 0
    · subst hk
      simp
    · have h0 : k ≠ 0 := hk
      have hpi0 : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
      field_simp
  have h1 : Tendsto (fun k : ℝ => 1 + k ^ 2) (𝓝[>] 0) (𝓝 (1:ℝ)) := by
    have hc : Continuous fun k : ℝ => 1 + k ^ 2 := continuous_const.add (continuous_pow 2)
    simpa using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hsq : Tendsto (fun k : ℝ => 2 * Real.sqrt (1 + k ^ 2)) (𝓝[>] 0) (𝓝 2) := by
    have hcomp : Tendsto (fun k : ℝ => Real.sqrt (1 + k ^ 2)) (𝓝[>] 0) (𝓝 (Real.sqrt (1:ℝ))) :=
      Filter.Tendsto.sqrt h1
    rw [Real.sqrt_one] at hcomp
    simpa using Tendsto.const_mul (2:ℝ) hcomp
  have hcomp2 : Tendsto (fun k : ℝ => (Real.pi / 2) * (Real.tanh (k * Real.pi / 2) / (k * Real.pi / 2)))
      (𝓝[>] 0) (𝓝 (Real.pi / 2)) := by
    have hsub : Tendsto (fun k : ℝ => k * Real.pi / 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous fun k : ℝ => k * Real.pi / 2 := by fun_prop
        simpa using (hc.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun k hk =>
          Set.mem_Ioi.mpr (div_pos (mul_pos (Set.mem_Ioi.mp hk) hπ) two_pos)
    have hg := Tendsto.const_mul (Real.pi / 2) hkey
    rw [mul_one] at hg
    exact hg.comp hsub
  rw [show (Real.pi:ℝ) = 2 * (Real.pi / 2) from by ring]
  rw [hfun]
  exact hsq.mul hcomp2

/-- `tanh(ln φ) = 1/√5`. -/
theorem tanh_log_phi : Real.tanh (Real.log φ) = 1 / Real.sqrt 5 := by
  rw [Real.tanh_eq, Real.exp_log Real.goldenRatio_pos, Real.exp_neg,
    Real.exp_log Real.goldenRatio_pos, Real.inv_goldenRatio, sub_neg_eq_add,
    Real.goldenRatio_add_goldenConj, ← sub_eq_add_neg, Real.goldenRatio_sub_goldenConj]

/-- Exakter Wert für die goldene Vierteldrehung `k_φ = 2 ln φ/π`. -/
theorem spiralQuotient_golden :
    spiralQuotient (2 * Real.log φ / Real.pi) =
      Real.sqrt (Real.pi ^ 2 + 4 * Real.log φ ^ 2) / (Real.sqrt 5 * Real.log φ) := by
  have hπ : (0:ℝ) < Real.pi := Real.pi_pos
  have hL : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have h5 : (0:ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hpos2 : (0:ℝ) ≤ Real.pi ^ 2 + 4 * Real.log φ ^ 2 := by positivity
  have hsq : 1 + (2 * Real.log φ / Real.pi) ^ 2 = (Real.pi ^ 2 + 4 * Real.log φ ^ 2) / Real.pi ^ 2 := by
    field_simp
    ring
  have hsqrt : Real.sqrt (1 + (2 * Real.log φ / Real.pi) ^ 2)
      = Real.sqrt (Real.pi ^ 2 + 4 * Real.log φ ^ 2) / Real.pi := by
    rw [hsq, Real.sqrt_div hpos2, Real.sqrt_sq (le_of_lt hπ)]
  have htanh : (2 * Real.log φ / Real.pi) * Real.pi / 2 = Real.log φ := by field_simp
  simp only [spiralQuotient]
  rw [htanh, tanh_log_phi, hsqrt]
  field_simp

/-- Skalierungsschwelle: `s₀·φ⁻ⁿ ≤ ℓ` genau für `n ≥ ln(s₀/ℓ)/ln φ`. -/
theorem scaling_threshold_iff (s0 ℓ : ℝ) (hs0 : 0 < s0) (hℓ : 0 < ℓ) (n : ℕ) :
    s0 * ((φ : ℝ)⁻¹) ^ n ≤ ℓ ↔ Real.log (s0 / ℓ) / Real.log φ ≤ n := by
  have hφ : 0 < ((φ : ℝ)⁻¹) := inv_pos.mpr Real.goldenRatio_pos
  have hlog : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  rw [← Real.log_le_log_iff (mul_pos hs0 (pow_pos hφ n)) hℓ, Real.log_mul hs0.ne' (pow_pos hφ n).ne',
    Real.log_pow, Real.log_inv, mul_neg, Real.log_div hs0.ne' hℓ.ne', div_le_iff₀ hlog]
  constructor <;> intro h <;> linarith

/-- Die Schwelle hängt vom Ausgangsmaßstab ab: startet man um den Faktor `φ` größer, verschiebt sie sich um eins.
Voraussetzung `ℓ ≤ s₀` (Länge höchstens das Ausgangsmaß). Ohne sie ist die Aussage falsch: `s₀ = 1`,
`ℓ = φ^(3/2)` ergibt links `0`, rechts `1` (Gegenbeispiel in `SpiralScalingCorrectionsErratum.lean`). -/
theorem scaling_threshold_shifts (s0 ℓ : ℝ) (hs0 : 0 < s0) (hℓ : 0 < ℓ) (hsℓ : ℓ ≤ s0) :
    Nat.ceil (Real.log ((φ : ℝ) * s0 / ℓ) / Real.log φ) = Nat.ceil (Real.log (s0 / ℓ) / Real.log φ) + 1 := by
  have hL : (0 : ℝ) < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hL0 : Real.log φ ≠ 0 := hL.ne'
  have h1 : Real.log ((φ : ℝ) * s0 / ℓ) = Real.log φ + Real.log (s0 / ℓ) := by
    rw [Real.log_div (mul_ne_zero (ne_of_gt Real.goldenRatio_pos) hs0.ne') hℓ.ne',
      Real.log_mul (ne_of_gt Real.goldenRatio_pos) hs0.ne', Real.log_div hs0.ne' hℓ.ne']
    ring
  have h2 : (Real.log φ + Real.log (s0 / ℓ)) / Real.log φ = Real.log (s0 / ℓ) / Real.log φ + 1 := by
    field_simp
    ring
  have hx : 0 ≤ Real.log (s0 / ℓ) / Real.log φ :=
    div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ hℓ]; simpa using hsℓ)) hL.le
  rw [h1, h2, Nat.ceil_add_one hx]

/-- Original logarithmische Segmentierung `N(r) = N₀ + (4/(bπ))|ln(r/a)|`. -/
noncomputable def segCount (N0 a b r : ℝ) : ℝ := N0 + 4 / (b * Real.pi) * |Real.log (r / a)|

/-- Inversionssymmetrie der ursprünglichen Segmentierungsfunktion: `N(r) = N(a²/r)`. -/
theorem segCount_inversion (N0 a b r : ℝ) : segCount N0 a b (a ^ 2 / r) = segCount N0 a b r := by
  simp only [segCount]
  by_cases ha : a = 0
  · rw [ha]
    simp
  · by_cases hr : r = 0
    · rw [hr]
      simp
    · have h1 : a ^ 2 / r / a = (r / a)⁻¹ := by
        field_simp
      rw [h1, Real.log_inv, abs_neg]

/-- Spiralparameter `b = ln φ/π` und `N₀ = 4`. -/
theorem segCount_golden (a r : ℝ) :
    segCount 4 a (Real.log φ / Real.pi) r = 4 + 4 * |Real.log (r / a)| / Real.log φ := by
  have hlog : Real.log φ ≠ 0 := Real.log_pos Real.one_lt_goldenRatio |>.ne'
  have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  simp only [segCount]
  field_simp

/-- Gerichtete (vorzeichenbehaftete) Skalierung `σ(r) = log_φ(r/a)`. -/
noncomputable def sigma (a r : ℝ) : ℝ := Real.log (r / a) / Real.log Real.goldenRatio

theorem radius_from_sigma (σ : ℝ) : Real.log ((φ : ℝ) ^ σ) = σ * Real.log φ :=
  Real.log_rpow Real.goldenRatio_pos σ

theorem sigma_inversion (a r : ℝ) : sigma a (a ^ 2 / r) = -(sigma a r) := by
  simp only [sigma]
  by_cases ha : a = 0
  · rw [ha]
    simp
  · by_cases hr : r = 0
    · rw [hr]
      simp
    · have h1 : a ^ 2 / r / a = (r / a)⁻¹ := by
        field_simp
      rw [h1, Real.log_inv]
      ring

/-- Segmentzahl als Betrag der gerichteten Skalierung: `N = 4 + 4|σ|`. -/
theorem segCount_abs_sigma (a r : ℝ) : segCount 4 a (Real.log φ / Real.pi) r = 4 + 4 * |sigma a r| := by
  have hL : 0 < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  rw [segCount_golden, sigma, abs_div, abs_of_pos hL]
  ring

/-- Rapiditätsbrücke: `β` und `γ` als Funktion von `q = e^η`. -/
theorem beta_gamma_q (q : ℝ) (hq : 0 < q) :
    (q - q⁻¹) / (q + q⁻¹) = Real.tanh (Real.log q) ∧ (q + q⁻¹) / 2 = Real.cosh (Real.log q) := by
  constructor
  · rw [Real.tanh_eq, Real.exp_log hq, Real.exp_neg, Real.exp_log hq]
  · rw [Real.cosh_eq, Real.exp_log hq, Real.exp_neg, Real.exp_log hq]

theorem kinetic_energy_q (m c q : ℝ) (hq : q ≠ 0) :
    (m * c ^ 2 / 2) * (q + q⁻¹ - 2) = (m * c ^ 2 / 2) * (q - 1) ^ 2 / q := by
  field_simp
  ring

theorem kinetic_energy_symmetric (m c q : ℝ) :
    (m * c ^ 2 / 2) * (q + q⁻¹ - 2) = (m * c ^ 2 / 2) * (q⁻¹ + q - 2) := by ring

end CarmenCore.V25
