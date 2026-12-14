/-
  SSZ ITEM 9 — Lean-Formalisierung (Lauf 78, 2026-11-22)

  Formalisiert aus der Abschlusskette (nachweisbar gegen:
  17_FINAL_REPORTS/SSZ_ITEM6_V8_ENTSCHEIDUNG.md  [Lauf 75, sympy]
  17_FINAL_REPORTS/SSZ_ITEM7_METRIKFRAGE_ENTSCHEIDUNG.md [Lauf 76]):

  (1) V8-Entkopplung:  A²(x) = exp(b·x²)  hat  A²'(0) = 0
      — die lineare Materie-Kopplung verschwindet ⇒ γ = β = 1 ist
        by-construction (nicht eine Vorhersage).
  (2) Gegenbeispiel:  Ã²(x) = 1 + 2a·x  hat  Ã²'(0) = 2a ≠ 0 für a ≠ 0
      — die lineare Kopplungsdass-Klasse (DEF-N) würde γ ≠ 1 geben.
  (3) β-Familie (statischer Sektor):  β(p) = 5/2 − p/2
      mit den bewiesenen Endpunkten  β(0) = 5/2  und  β(3) = 1
      — dieselbe algebraische Basis, zwei verschiedene PPN-Endpunkte
        (Unterbestimmtheits-Baustein, Item 7).

  Axiome: nur die Mathlib-Standarddrei (propext, Classical.choice, Quot.sound).
  Kein `sorry`.

  Nachtrag 2026-12-10 (Korrektur des Zusatzblocks zum Gradienten-Zweig p = 3).
  Die Entwurfsfassung war nie compiliert und enthielt drei Fehler:
  (a) `sol_p3` hatte den Exponenten `^ (1/2)` ohne Typangabe; `1/2` war damit die
      Natürliche-Division `1 / 2 = 0`, die Funktion wäre konstant 0 gewesen.
      Jetzt `^ ((1 : ℝ) / 2)`.
  (b) Der Satz `sol_p3_satisfies` behauptete die Gleichung mit `M`; das ist falsch.
      Die Kandidatenfunktion löst die Gleichung mit der Viertel-Masse `M / 4`
      (`sol_p3_satisfies_quarter_mass`), und die ursprüngliche Behauptung ist
      widerlegt (`sol_p3_original_claim_is_false`, Gegenbeispiel M = 1, C = −5, r = 1).
  (c) Im Beweis von `sol_p3_satisfies` stand ein `sorry`; der Beweis war nie geführt.
  Die drei Kernsätze (1), (2), (3) sind unverändert. `sol_p3_initial` trägt denselben Exponenten
  und bezieht sich jetzt auf die korrigierte Funktion.
-/
import Mathlib

namespace SszItem9

/- (1) V8-Entkopplung: die quadratische Kopplung A² = exp(b·x²) ist bei x = 0
      flach (Ableitung 0) — die lineare Skalar-Materie-Quelle verschwindet. -/
theorem deriv_A2_quadratic_at_zero (b : ℝ) :
    deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0 := by
  have hf : HasDerivAt (fun x => b * x ^ 2) (b * (2 * 0 ^ 1)) 0 :=
    (hasDerivAt_pow 2 0).const_mul b
  norm_num at hf
  have h := hf.exp
  simpa using h.deriv

/- Korollar-Form: die Tangentialsteigung der Kopplungsfunktion bei 0 ist 0. -/
theorem decoupling_slope (b : ℝ) :
    deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0 := deriv_A2_quadratic_at_zero b

/- (2) Gegenbeispiel: lineare Kopplung Ã² = 1 + 2a·x hat Steigung 2a ≠ 0 (a≠0).
      Diese Klasse ENTKOPPELT nicht; ihr 1PN-Sektor weicht von GR ab
      (γ_DEF(a) = (1−a²)/(1+a²) ≠ 1 für a ≠ 0 — algebraisch gesondert dokumentiert). -/
theorem deriv_linear_coupling_at_zero (a : ℝ) :
    deriv (fun x => 1 + 2 * a * x) 0 = 2 * a := by
  simp

theorem counterexample_nonzero (a : ℝ) (ha : a ≠ 0) :
    deriv (fun x => 1 + 2 * a * x) 0 ≠ 0 := by
  simp [deriv_linear_coupling_at_zero, ha]

/- (3) β-Familie des statischen Gradientenpostulats
      dΞ/dr = −(M/r²)(1+Ξ)^p  ⇒  β = 5/2 − p/2   (PROBLEM B, 5/5 Gates).
      Hier: die reine Koeffizientenrelation und ihre zwei bewiesenen Endpunkte. -/
noncomputable def betaOf (p : ℝ) : ℝ := 5 / 2 - p / 2

theorem beta_p0_eq_5_half : betaOf 0 = 5 / 2 := by norm_num [betaOf]

theorem beta_p3_eq_1 : betaOf 3 = 1 := by norm_num [betaOf]

/- Die zwei Endpunkte sind VERSCHIEDEN — dieselbe Basis, verschiedene PPN: -/
theorem endpoints_differ : betaOf 0 ≠ betaOf 3 := by
  rw [beta_p0_eq_5_half, beta_p3_eq_1]
  norm_num

/- Endmarkierung: mit den obigen Theoremen ist der unbestreitbare Kern
   (Entkopplung-by-construction + Gegenbeispiel-Klasse + β-Familie mit zwei
   verschiedenen Endpunkten) maschinengeprüft.  Kein `sorry` im File. -/


/- Additional verification for the positive SSZ gradient branch (p = 3).
   Corrected 2026-12-10, see the note at the top of the file. -/

open Real Topology

/-- Define the ODE for the SSZ gradient with parameter `p`. -/
noncomputable def sszt_eq (p M : ℝ) (Ξ : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv Ξ r = -(M / r ^ 2) * (1 + Ξ r) ^ p

/-- Explicit candidate solution for the case `p = 3` (exponent `(1 : ℝ) / 2`). -/
noncomputable def sol_p3 (M C : ℝ) (r : ℝ) : ℝ :=
  ((-2) / (M / r + C)) ^ ((1 : ℝ) / 2) - 1

/-- Corrected form: `sol_p3` solves the gradient equation for `p = 3` with the quarter mass `M / 4`. -/
theorem sol_p3_satisfies_quarter_mass (M C r : ℝ) (hr : r ≠ 0)
    (hden : M / r + C ≠ 0) (hpos : -2 / (M / r + C) > 0) :
    deriv (fun x => sol_p3 M C x) r = -(M / (4 * r ^ 2)) * (1 + sol_p3 M C r) ^ (3 : ℝ) := by
  have hGr : M / r + C = (M + r * C) / r := by field_simp
  have hG : M + r * C ≠ 0 := fun h => hden (by rw [hGr, h, zero_div])
  have h1 : HasDerivAt (fun x => -2 * x) (-2) r := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id r).const_mul (-2)
  have h2 : HasDerivAt (fun x => M + x * C) C r :=
    ((hasDerivAt_const (c := M) (x := r)).add (hasDerivAt_mul_const (x := r) C)).congr_deriv (by ring)
  have hw' : HasDerivAt (fun x => -2 * x / (M + x * C)) (-(2 * M) / (M + r * C) ^ 2) r := by
    have h3 : HasDerivAt (fun x => -2 * x / (M + x * C))
        ((-2 * (M + r * C) - -2 * r * C) / (M + r * C) ^ 2) r := h1.div h2 hG
    convert h3 using 1
    field_simp [hG]
    ring
  have hopen : ∀ᶠ x in 𝓝 r, x ≠ 0 := isOpen_compl_singleton.eventually_mem hr
  have hequ : (fun x => -2 / (M / x + C)) =ᶠ[𝓝 r] fun x => -2 * x / (M + x * C) := by
    filter_upwards [hopen] with x hx
    have h : M / x + C = (M + x * C) / x := by field_simp
    rw [h]
    field_simp
  have hw : HasDerivAt (fun x => -2 / (M / x + C)) (-(2 * M) / (M + r * C) ^ 2) r :=
    hequ.hasDerivAt_iff.mpr hw'
  have hcont : Filter.Tendsto (fun x => -2 / (M / x + C)) (𝓝 r) (𝓝 (-2 / (M / r + C))) :=
    hw.continuousAt.tendsto
  have hnb : ∀ᶠ x in 𝓝 r, 0 < -2 / (M / x + C) := tendsto_const_nhds.eventually_lt hcont hpos
  have hsqrt : HasDerivAt (fun x => Real.sqrt (-2 / (M / x + C)))
      ((1 / (2 * Real.sqrt (-2 / (M / r + C)))) * (-(2 * M) / (M + r * C) ^ 2)) r :=
    (Real.hasDerivAt_sqrt (x := -2 / (M / r + C)) (ne_of_gt hpos)).comp r hw
  have heq : (fun x => sol_p3 M C x) =ᶠ[𝓝 r] fun x => Real.sqrt (-2 / (M / x + C)) - 1 := by
    filter_upwards [hnb] with x hx
    have hz : ((-2) / (M / x + C)) ^ ((1 : ℝ) / 2) = Real.sqrt ((-2) / (M / x + C)) := by
      rw [Real.rpow_div_two_eq_sqrt 1 hx.le, Real.rpow_one]
    show ((-2) / (M / x + C)) ^ ((1 : ℝ) / 2) - 1 = Real.sqrt (-2 / (M / x + C)) - 1
    rw [hz]
  have hsol' : HasDerivAt (fun x => sol_p3 M C x)
      ((1 / (2 * Real.sqrt (-2 / (M / r + C)))) * (-(2 * M) / (M + r * C) ^ 2)) r :=
    (heq.hasDerivAt_iff.mpr (hsqrt.sub_const 1)).congr_deriv (by ring)
  rw [hsol'.deriv]
  set s := Real.sqrt (-2 / (M / r + C)) with hsdef
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hpos)
  have hs2 : (M + r * C) * s ^ 2 = -2 * r := by
    rw [hsdef, Real.sq_sqrt (le_of_lt hpos), hGr]
    field_simp [hG, hr]
  have hs4 : (M + r * C) ^ 2 * s ^ 4 = 4 * r ^ 2 := by
    calc
      (M + r * C) ^ 2 * s ^ 4 = ((M + r * C) * s ^ 2) ^ 2 := by ring
      _ = 4 * r ^ 2 := by rw [hs2]; ring
  have hgoal : (1 / (2 * s)) * (-(2 * M) / (M + r * C) ^ 2) = -(M / (4 * r ^ 2)) * s ^ (3 : ℝ) := by
    have hn : s ^ (3 : ℝ) = s ^ 3 := Real.rpow_natCast s 3
    rw [hn]
    field_simp [hr, hG, hs]
    linear_combination M * hs4
  have hsol : sol_p3 M C r = s - 1 := by
    show ((-2) / (M / r + C)) ^ ((1 : ℝ) / 2) - 1 = _
    rw [hsdef, Real.sqrt_eq_rpow]
  rw [hgoal, hsol, show 1 + (s - 1) = s by ring]

/-- The original claim (equation with the mass `M`, uncorrected) is false: it fails for
`M = 1`, `C = -5`, `r = 1`. -/
theorem sol_p3_original_claim_is_false :
    ¬ ∀ M C r : ℝ, r ≠ 0 → -2 / (M / r + C) > 0 → sszt_eq 3 M (fun x => sol_p3 M C x) r := by
  intro h
  have hbeh : deriv (fun x => sol_p3 1 (-5) x) 1 = -(1 : ℝ) * (1 + sol_p3 1 (-5) 1) ^ (3 : ℝ) := by
    have := h 1 (-5) 1 (by norm_num) (by norm_num)
    simpa only [sszt_eq, one_pow, one_mul, div_one] using this
  have hkorr : deriv (fun x => sol_p3 1 (-5) x) 1 = -((1 : ℝ) / 4) * (1 + sol_p3 1 (-5) 1) ^ (3 : ℝ) := by
    have := sol_p3_satisfies_quarter_mass 1 (-5) 1 (by norm_num) (by norm_num) (by norm_num)
    simpa only [one_pow, mul_one] using this
  have hdiff : (-(1 : ℝ) * (1 + sol_p3 1 (-5) 1) ^ (3 : ℝ)) - (-((1 : ℝ) / 4) * (1 + sol_p3 1 (-5) 1) ^ (3 : ℝ)) = 0 := by
    rw [← hbeh, ← hkorr]
    ring
  have hprod : (-(1 : ℝ) + (1 : ℝ) / 4) * (1 + sol_p3 1 (-5) 1) ^ (3 : ℝ) = 0 := by
    linear_combination hdiff
  have hnat : (1 + sol_p3 1 (-5) 1) ^ (3 : ℝ) = (1 + sol_p3 1 (-5) 1) ^ 3 := Real.rpow_natCast _ 3
  have hbase : (1 + sol_p3 1 (-5) 1) = 0 := by
    rw [hnat] at hprod
    exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp ((mul_eq_zero.mp hprod).resolve_left (by norm_num))
  have hwert : (1 + sol_p3 1 (-5) 1) = ((-2 : ℝ) / ((1 : ℝ) / 1 + -5)) ^ ((1 : ℝ) / 2) := by
    show (1 : ℝ) + (((-2 : ℝ) / ((1 : ℝ) / 1 + -5)) ^ ((1 : ℝ) / 2) - 1) = _
    ring
  have hpos' : 0 < (-2 : ℝ) / ((1 : ℝ) / 1 + -5) := by norm_num
  have hx0 : ((-2 : ℝ) / ((1 : ℝ) / 1 + -5)) ^ ((1 : ℝ) / 2) = 0 := by
    rw [← hwert]
    exact hbase
  exact (Real.rpow_pos_of_pos hpos' _).ne' hx0

/-- Initial value condition for the solution at a reference radius `r0`. -/
theorem sol_p3_initial (M C r0 Ξ0 : ℝ) (hinit : sol_p3 M C r0 = Ξ0) :
    Ξ0 = ((-2) / (M / r0 + C)) ^ ((1 : ℝ) / 2) - 1 := by
  exact hinit.symm

/-! ## Eindeutigkeit des positiven Zweigs für p = 3

Die Substitution u = (1 + Ξ)⁻² ergibt u′ = 2M/r². Zweimal dieselbe
transformierte Ableitung und derselbe Anfangswert ergeben dieselbe Funktion.
Für die Formulierung mit dem totalen Operator `deriv` erschließt M ≠ 0 die
Differenzierbarkeit aus der Gleichung. Für M = 0 muss man diese gesondert
fordern, wenn man klassische Lösungen meint.

Für M > 0 kann der positive Zweig nicht auf der ganzen positiven Halbachse
existieren. Der letzte Satz hier ist eine bedingte globale Eindeutigkeit.
Die tatsächlichen maximalen Intervalle, der Anfangswert und der Fall M = 0
werden im ergänzenden Modul Gradient behandelt. -/

/-- Die transformierte Ableitung: Ist `Ξ` eine Lösung der Gradientengleichung für `p = 3`
    mit `1 + Ξ r > 0`, so hat `u(r) = (1 + Ξ r)⁻²` die Ableitung `2M/r²`. Die
    Differenzierbarkeit von `Ξ` an `r` wird aus der Gleichung selbst abgeleitet. -/
theorem deriv_inv_sq_of_solution (M : ℝ) (hM : M ≠ 0) {Ξ : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hpos : 0 < 1 + Ξ r) (h : sszt_eq 3 M Ξ r) :
    HasDerivAt (fun s => (1 + Ξ s)⁻¹ ^ 2) (2 * M / r ^ 2) r := by
  -- Aus der Gradientengleichung: deriv Ξ r = -(M/r²)(1+Ξ r)³
  have hΞ : deriv Ξ r = -(M / r ^ 2) * (1 + Ξ r) ^ (3 : ℝ) := h
  -- `deriv Ξ r` ist von Null verschieden, also ist Ξ an r differenzierbar und
  -- hat dort Ableitung `deriv Ξ r`
  have hΞne : deriv Ξ r ≠ 0 := by
    intro hcon
    rw [hcon] at hΞ
    have h3 : (1 + Ξ r) ^ (3 : ℝ) = (1 + Ξ r) ^ 3 := Real.rpow_natCast _ 3
    rw [h3] at hΞ
    have hpos' : 0 < 1 + Ξ r := hpos
    have h1 : (1 + Ξ r) ^ 3 > 0 := pow_pos hpos' 3
    -- Aus 0 = -(M/r²)(1+Ξ r)³ und (1+Ξ r)³ > 0 folgt M/r² = 0, also M = 0 — Widerspruch zu hM
    have h2 : M / r ^ 2 = 0 := by
      have h3' : (M / r ^ 2) * (1 + Ξ r) ^ 3 = 0 := by linarith
      exact (mul_eq_zero.1 h3').resolve_right (ne_of_gt h1)
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    have hM0 : M = 0 := by
      calc M = (M / r ^ 2) * r ^ 2 := by field_simp [hr2]
        _ = 0 * r ^ 2 := by rw [h2]
        _ = 0 := by ring
    exact hM hM0
  have h1 : HasDerivAt (fun s => 1 + Ξ s) (deriv Ξ r) r :=
    ((hasDerivAt_const (c := (1 : ℝ)) (x := r)).add (differentiableAt_of_deriv_ne_zero hΞne).hasDerivAt).congr_deriv (by ring)
  -- u = (1+Ξ)⁻²: Ableitung über die Verkettung y ↦ y⁻² mit y = 1+Ξ
  have hne : 1 + Ξ r ≠ 0 := ne_of_gt hpos
  -- u = (1+Ξ)⁻²: Ableitung über die Verkettung y ↦ y⁻² mit y = 1+Ξ
  have h2 : HasDerivAt (fun s => (1 + Ξ s)⁻¹ ^ 2)
      (-2 * (1 + Ξ r)⁻¹ ^ 3 * deriv Ξ r) r := by
    -- y ↦ y⁻¹ hat Ableitung -(x²)⁻¹ an x = 1+Ξ r
    have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-((1 + Ξ r) ^ 2)⁻¹) (1 + Ξ r) :=
      hasDerivAt_inv hne
    -- y ↦ y⁻² hat Ableitung 2 * x¹ * (-(x²)⁻¹) = -2 * x⁻³
    have hpow0 : HasDerivAt ((fun y : ℝ => y⁻¹) ^ 2) (↑2 * (1 + Ξ r)⁻¹ ^ (2 - 1) * -((1 + Ξ r) ^ 2)⁻¹) (1 + Ξ r) :=
      hinv.pow 2
    have hfun : (fun y : ℝ => y⁻¹) ^ 2 = (fun y : ℝ => y⁻¹ ^ 2) := by
      funext y; exact Pi.pow_apply _ _ _
    have hderiv : ↑2 * (1 + Ξ r)⁻¹ ^ (2 - 1) * -((1 + Ξ r) ^ 2)⁻¹ = -2 * (1 + Ξ r)⁻¹ ^ 3 := by
      have h21 : (2 - 1 : ℕ) = 1 := by decide
      simp only [h21, pow_one]
      field_simp
    rw [hfun, hderiv] at hpow0
    exact hpow0.comp r h1
  -- Einsetzen der Gradientengleichung und Vereinfachung
  rw [hΞ] at h2
  have hsimplify : -2 * (1 + Ξ r)⁻¹ ^ 3 * (-(M / r ^ 2) * (1 + Ξ r) ^ (3 : ℝ)) = 2 * M / r ^ 2 := by
    have h3 : (1 + Ξ r) ^ (3 : ℝ) = (1 + Ξ r) ^ 3 := Real.rpow_natCast _ 3
    rw [h3]
    field_simp [hne, hr]
  rw [hsimplify] at h2
  exact h2

/-- **Eindeutigkeit des positiven Zweigs für `p = 3`.** Seien `Ξ₁, Ξ₂ : ℝ → ℝ` zwei Lösungen
    der Gradientengleichung mit `M ≠ 0`, die auf `(0, ∞)` dort `1 + Ξ > 0` sind, und die
    an einer Stelle `r₀ > 0` übereinstimmen. Dann stimmen sie auf ganz `(0, ∞)` überein.
    Die Substitution `u = (1+Ξ)⁻²` macht die ODE zu `u' = 2M/r²`; die Differenz zweier
    Lösungen hat daher verschwindende Ableitung und ist auf `(0, ∞)` konstant
    (Mittelwertsatz), also null. -/
theorem sol_p3_unique (M : ℝ) (hM : M ≠ 0) {Ξ₁ Ξ₂ : ℝ → ℝ}
    (h1 : ∀ r, 0 < r → sszt_eq 3 M Ξ₁ r)
    (h2 : ∀ r, 0 < r → sszt_eq 3 M Ξ₂ r)
    (hpos1 : ∀ r, 0 < r → 0 < 1 + Ξ₁ r)
    (hpos2 : ∀ r, 0 < r → 0 < 1 + Ξ₂ r)
    (hinit : ∃ r₀, 0 < r₀ ∧ Ξ₁ r₀ = Ξ₂ r₀) :
    ∀ r, 0 < r → Ξ₁ r = Ξ₂ r := by
  -- Beide Lösungen haben auf (0,∞) dieselbe transformierte Ableitung 2M/r².
  have hd1 : ∀ s, 0 < s → HasDerivAt (fun t => (1 + Ξ₁ t)⁻¹ ^ 2) (2 * M / s ^ 2) s :=
    fun s hs => deriv_inv_sq_of_solution M hM (ne_of_gt hs) (hpos1 s hs) (h1 s hs)
  have hd2 : ∀ s, 0 < s → HasDerivAt (fun t => (1 + Ξ₂ t)⁻¹ ^ 2) (2 * M / s ^ 2) s :=
    fun s hs => deriv_inv_sq_of_solution M hM (ne_of_gt hs) (hpos2 s hs) (h2 s hs)
  -- Differenz der transformierten Funktionen hat Ableitung 0 auf (0,∞)
  have hdiff : ∀ s, 0 < s → deriv (fun t => (1 + Ξ₁ t)⁻¹ ^ 2 - (1 + Ξ₂ t)⁻¹ ^ 2) s = 0 := by
    intro s hs
    have hsub : (fun t => (1 + Ξ₁ t)⁻¹ ^ 2 - (1 + Ξ₂ t)⁻¹ ^ 2)
        = (fun t => (1 + Ξ₁ t)⁻¹ ^ 2) - (fun t => (1 + Ξ₂ t)⁻¹ ^ 2) := by
      funext t; rfl
    rw [hsub, deriv_sub (hd1 s hs).differentiableAt (hd2 s hs).differentiableAt,
        (hd1 s hs).deriv, (hd2 s hs).deriv]
    ring
  -- Die transformierte Differenz ist auf der offenen, zusammenhängenden Menge (0,∞) konstant
  have hconst : ∀ s₁, 0 < s₁ → ∀ s₂, 0 < s₂ →
      (1 + Ξ₁ s₁)⁻¹ ^ 2 - (1 + Ξ₂ s₁)⁻¹ ^ 2 = (1 + Ξ₁ s₂)⁻¹ ^ 2 - (1 + Ξ₂ s₂)⁻¹ ^ 2 := by
    intro s₁ hs₁ s₂ hs₂
    have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
    have hpre : IsPreconnected (Set.Ioi (0 : ℝ)) := isPreconnected_Ioi
    have hdiffOn : Set.EqOn (deriv (fun t => (1 + Ξ₁ t)⁻¹ ^ 2 - (1 + Ξ₂ t)⁻¹ ^ 2)) 0 (Set.Ioi 0) :=
      fun s hs => hdiff s hs
    have hdiffble : DifferentiableOn ℝ (fun t => (1 + Ξ₁ t)⁻¹ ^ 2 - (1 + Ξ₂ t)⁻¹ ^ 2) (Set.Ioi 0) :=
      fun s hs => (hd1 s hs).differentiableAt.differentiableWithinAt.sub
        ((hd2 s hs).differentiableAt.differentiableWithinAt)
    exact IsOpen.is_const_of_deriv_eq_zero hopen hpre hdiffble hdiffOn (Set.mem_Ioi.2 hs₁) (Set.mem_Ioi.2 hs₂)
  obtain ⟨r₀, hr₀, hinit₀⟩ := hinit
  intro r hr
  -- Differenz ist konstant und an r₀ null ⇒ überall null
  have hdiff0 : (1 + Ξ₁ r)⁻¹ ^ 2 - (1 + Ξ₂ r)⁻¹ ^ 2 = (1 + Ξ₁ r₀)⁻¹ ^ 2 - (1 + Ξ₂ r₀)⁻¹ ^ 2 :=
    hconst r hr r₀ hr₀
  rw [hinit₀] at hdiff0
  have hsq : (1 + Ξ₁ r)⁻¹ ^ 2 = (1 + Ξ₂ r)⁻¹ ^ 2 := by
    have : (1 + Ξ₁ r₀)⁻¹ ^ 2 - (1 + Ξ₂ r₀)⁻¹ ^ 2 = 0 := by
      rw [hinit₀]; ring
    linarith
  -- Aus gleichem transformierten Wert folgt Ξ₁ r = Ξ₂ r (Positivität 1+Ξ > 0)
  have hne1 : 0 < 1 + Ξ₁ r := hpos1 r hr
  have hne2 : 0 < 1 + Ξ₂ r := hpos2 r hr
  have hinv : (1 + Ξ₁ r)⁻¹ = (1 + Ξ₂ r)⁻¹ := by
    have h1 : 0 < (1 + Ξ₁ r)⁻¹ := inv_pos.2 hne1
    have h2 : 0 < (1 + Ξ₂ r)⁻¹ := inv_pos.2 hne2
    have hsq' : (1 + Ξ₁ r)⁻¹ * (1 + Ξ₁ r)⁻¹ = (1 + Ξ₂ r)⁻¹ * (1 + Ξ₂ r)⁻¹ := by
      simpa [pow_two] using hsq
    nlinarith
  have : 1 + Ξ₁ r = 1 + Ξ₂ r := inv_inj.1 hinv
  linarith

#print axioms SszItem9.deriv_inv_sq_of_solution
#print axioms SszItem9.sol_p3_unique

end SszItem9


#print axioms SszItem9.deriv_A2_quadratic_at_zero
#print axioms SszItem9.counterexample_nonzero
#print axioms SszItem9.endpoints_differ
#print axioms SszItem9.sol_p3_satisfies_quarter_mass
#print axioms SszItem9.sol_p3_original_claim_is_false
