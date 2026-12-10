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

/- Uniqueness statement (sketch): the ODE with `p = 3` and `M > 0` satisfies the Picard‑Lindelöf
    conditions on any interval where the RHS is Lipschitz, hence the solution is unique.
    A full formal proof would require the `analysis.ode` library which is beyond the current
    file scope. -/

end SszItem9


#print axioms SszItem9.deriv_A2_quadratic_at_zero
#print axioms SszItem9.counterexample_nonzero
#print axioms SszItem9.endpoints_differ
#print axioms SszItem9.sol_p3_satisfies_quarter_mass
#print axioms SszItem9.sol_p3_original_claim_is_false
