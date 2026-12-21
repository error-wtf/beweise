import Mathlib

/-!
# Übergang von der goldenen Spirale zum Einheitskreis — Teil 1: Spirale, Rückkehr, Verfeinerung, relative Skalierung

Auftrag „Vollständige Rekonstruktion des Übergangs von der goldenen Spirale zum Einheitskreis" (18.12.2026).
Dieses Modul beweist die *mathematischen* Aussagen dieses Übergangs und trennt sie von jeder physikalischen
Hypothese. Ausgangspunkt ist der Core 0.2 („Back to the Core", 9.12.2026): Viertelphasen `θₙ = nπ/2`, goldene
Rekursion `Rₙ = R₀φⁿ`, gemeinsamer Phasenoperator `U = φJ`. In der Phasenebene `ℂ ≅ ℝ²` lautet die
kontinuierliche Darstellung

    z(θ) = R₀·e^{θ(k_φ + i)},   k_φ = 2·ln φ/π.

* **Euler-Zerlegung und inverse Skalierung.** `e^{θ(k+i)} = e^{kθ}·e^{iθ}`: Skalierung mal Phase. Division durch
  den Skalierungsfaktor liefert *exakt* den Einheitskreis (radiale Projektion `z ↦ z/|z|`; der Einheitskreis ist
  der Quotient der punktierten Phasenebene nach der Skalierungsgruppe).
* **Kein Schluss der Spirale selbst.** Für `R₀ ≠ 0` ist `θ ↦ z(θ)` injektiv. Rückkehr ist nur bis auf einen
  reellen Faktor möglich (`Θ ∈ πℤ`); mit positivem Faktor nur nach vollen Drehungen (`φ⁴` je Drehung).
* **Warum mehr Segmente allein nicht genügen.** Wachstumsfaktor φ je Teilschritt lässt den Spiralparameter
  linear mit der Segmentzahl wächst; Erhalt der goldenen Entfaltung bei feinerer Unterteilung lässt ihn
  *unverändert* `k_φ`.
* **Relative innere/äußere Skalierung.** `k` ist additiv über Faktoren: das Produkt der Faktoren bestimmt die
  absolute Bahn, das Verhältnis die relative Bahn. Die relative Bahn hat konstanten Radius genau für
  `k_in = k_out`. Auf der Nichtidentifizierbarkeitsfaser der Zweifaktor-Zerlegung ist das Produkt konstant, das
  Logarithmus-Verhältnis nicht.

**Nicht behauptet:** dass die Phasenprojektion oder das Verhältnis `R_in/R_out` ein physikalisches Objekt
beschreibt, dass innere und äußere Faktoren symmetrisch sind, dass `R` eine Länge ist oder dass die Skalierung
ein Lorentz-Boost ist. Der Einheitskreis ist innerhalb des Kerns der Zustand *ohne* Entfaltung (`U = J` statt
`φJ`), kein Grenzfall der Entfaltung. HERMES / ZCode, 18.12.2026.
-/

open Matrix Real
open scoped goldenRatio

set_option autoImplicit false

namespace CarmenCore.V25.UnitCircle

/-! ### Hilfssätze -/

theorem log_goldenRatio_pos : 0 < Real.log φ :=
  (Real.log_pos_iff Real.goldenRatio_pos.le).mpr Real.one_lt_goldenRatio

theorem log_goldenRatio_ne_zero : Real.log φ ≠ 0 := ne_of_gt log_goldenRatio_pos

/-- `↑a + ↑b·i = ↑c` mit reellen `a, b, c` ist gleichbedeutend mit `b = 0 ∧ a = c`. -/
theorem ofReal_eq_ofReal_add_mul_I {a b c : ℝ}
    (h : ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) * Complex.I = ((c : ℝ) : ℂ)) : b = 0 ∧ a = c := by
  have him := congrArg (fun z : ℂ => z.im) h
  have hre := congrArg (fun z : ℂ => z.re) h
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.I_im, Complex.I_re, Complex.ofReal_re,
    Complex.add_re, Complex.mul_re, mul_zero, add_zero, mul_one, sub_self] at him hre
  exact ⟨by linarith, hre⟩

/-- Zerlegung in Skalierungs- und Phasenteil: `e^{a + Θi} = e^{a}·(cos Θ + sin Θ·i)`. -/
theorem exp_re_add_mul_I (a Θ : ℝ) :
    Complex.exp (((a : ℝ) : ℂ) + ((Θ : ℝ) : ℂ) * Complex.I) =
      ((Real.exp a : ℝ) : ℂ) * (Complex.cos ((Θ : ℝ) : ℂ) + Complex.sin ((Θ : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.exp_add_mul_I, Complex.ofReal_exp]

/-! ### Die goldene Spirale und ihr Verschiebungsoperator -/

/-- Spiralparameter der goldenen Entfaltung (Viertelphasen-Wachstum φ): `k_φ = 2·ln φ/π`. -/
noncomputable def kGolden : ℝ := 2 * Real.log φ / Real.pi

theorem quarter_log : Real.pi / 2 * kGolden = Real.log φ := by
  unfold kGolden
  field_simp

theorem turn_log : 2 * Real.pi * kGolden = Real.log (φ ^ 4) := by
  unfold kGolden
  rw [Real.log_pow]
  field_simp
  ring

theorem kGolden_ne_zero : kGolden ≠ 0 := by
  intro h
  apply log_goldenRatio_ne_zero
  rw [← quarter_log, h, mul_zero]

/-- Goldene Spirale in der Phasenebene: `z(θ) = R₀·e^{θ(k_φ + i)}`. -/
noncomputable def goldenSpiral (R0 θ : ℝ) : ℂ :=
  ((R0 : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I))

/-- Verschiebungsoperator `S(Δ) = e^{Δ(k_φ + i)}`; es gilt `z(θ + Δ) = S(Δ)·z(θ)`. -/
noncomputable def shift (Δ : ℝ) : ℂ := Complex.exp (((Δ : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I))

theorem goldenSpiral_zero (R0 : ℝ) : goldenSpiral R0 0 = ((R0 : ℝ) : ℂ) := by
  simp [goldenSpiral]

theorem goldenSpiral_shift (R0 θ Δ : ℝ) : goldenSpiral R0 (θ + Δ) = shift Δ * goldenSpiral R0 θ := by
  rw [goldenSpiral, shift, goldenSpiral]
  have h : ((θ + Δ : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I) =
      ((θ : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I) + ((Δ : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add]
  ring

theorem shift_zero : shift 0 = 1 := by
  simp [shift]

theorem shift_add (a b : ℝ) : shift (a + b) = shift a * shift b := by
  rw [shift, shift, shift]
  have h : (((a + b : ℝ) : ℂ)) * (((kGolden : ℝ) : ℂ) + Complex.I) =
      ((a : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I) + ((b : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_add]

theorem shift_nat_mul (n : ℕ) (Δ : ℝ) : shift ((n : ℝ) * Δ) = shift Δ ^ n := by
  rw [shift, shift]
  have h : (((n : ℝ) * Δ : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I) =
      ((n : ℕ) : ℂ) * (((Δ : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I)) := by
    push_cast
    ring
  rw [h, Complex.exp_nat_mul]

theorem shift_eq (Δ : ℝ) :
    shift Δ = ((Real.exp (Δ * kGolden) : ℝ) : ℂ) *
      (Complex.cos ((Δ : ℝ) : ℂ) + Complex.sin ((Δ : ℝ) : ℂ) * Complex.I) := by
  rw [shift]
  have h : ((Δ : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I) =
      (((Δ * kGolden : ℝ) : ℂ)) + ((Δ : ℝ) : ℂ) * Complex.I := by
    rw [mul_add, ← Complex.ofReal_mul]
  rw [h, exp_re_add_mul_I]

theorem shift_eq_add (Δ : ℝ) :
    shift Δ = ((Real.exp (Δ * kGolden) * Real.cos Δ : ℝ) : ℂ) +
      ((Real.exp (Δ * kGolden) * Real.sin Δ : ℝ) : ℂ) * Complex.I := by
  rw [shift_eq, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.ofReal_mul]
  ring

/-- **Euler-Zerlegung.** Skalierung mal Phase: `z(θ) = R₀e^{k_φθ}·e^{iθ}`. -/
theorem goldenSpiral_euler (R0 θ : ℝ) :
    goldenSpiral R0 θ = ((R0 * Real.exp (θ * kGolden) : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by
  rw [goldenSpiral]
  have h : ((θ : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I) =
      (((θ * kGolden : ℝ) : ℂ)) + ((θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_add, ← Complex.ofReal_mul]
  rw [h, exp_re_add_mul_I, ← Complex.exp_mul_I, Complex.ofReal_mul, mul_assoc]

/-- Vierteldrehungs-Schritt: `S(π/2) = iφ` (der Operator `U = iφ`, Core 0.2 Abschnitt 2.3). -/
theorem shift_quarter : shift (Real.pi / 2) = Complex.I * ((φ : ℝ) : ℂ) := by
  rw [shift_eq_add, quarter_log, Real.exp_log Real.goldenRatio_pos, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [mul_zero, mul_one, Complex.ofReal_zero]
  ring

/-- Der Viertelphasen-Schritt ist der Operator `U = iφ`: `z(θ + π/2) = iφ·z(θ)`. -/
theorem goldenSpiral_step (R0 θ : ℝ) :
    goldenSpiral R0 (θ + Real.pi / 2) = (Complex.I * ((φ : ℝ) : ℂ)) * goldenSpiral R0 θ := by
  rw [goldenSpiral_shift, shift_quarter]

/-- Die Viertelphasen sind die Bahn von `U`: `z(nπ/2) = R₀·(iφ)ⁿ`. -/
theorem goldenSpiral_quarter_phases (R0 : ℝ) (n : ℕ) :
    goldenSpiral R0 ((n : ℝ) * (Real.pi / 2)) = ((R0 : ℝ) : ℂ) * (Complex.I * ((φ : ℝ) : ℂ)) ^ n := by
  rw [show (n : ℝ) * (Real.pi / 2) = 0 + (n : ℝ) * (Real.pi / 2) by ring, goldenSpiral_shift, goldenSpiral_zero,
    shift_nat_mul, shift_quarter]
  ring

/-- **Phase kehrt zurück, Skalierung schreitet fort:** `z(θ + 2π) = φ⁴·z(θ)`. -/
theorem goldenSpiral_turn (R0 θ : ℝ) :
    goldenSpiral R0 (θ + 2 * Real.pi) = ((φ ^ 4 : ℝ) : ℂ) * goldenSpiral R0 θ := by
  rw [goldenSpiral_shift, shift_eq_add, turn_log, Real.exp_log (pow_pos Real.goldenRatio_pos 4),
    Real.cos_two_pi, Real.sin_two_pi]
  simp only [mul_zero, mul_one, zero_mul, add_zero, Complex.ofReal_zero]

/-- `U⁴ = φ⁴`: nach vier Vierteldrehungen ist die Phase zurück, die Skalierung um `φ⁴` gewachsen. -/
theorem euler_four_cycle : (Complex.I * ((φ : ℝ) : ℂ)) ^ 4 = ((φ ^ 4 : ℝ) : ℂ) := by
  have h1 := goldenSpiral_quarter_phases 1 4
  have h2 := goldenSpiral_turn 1 0
  simp only [zero_add, goldenSpiral_zero, Complex.ofReal_one, mul_one] at h2
  rw [show ((4 : ℕ) : ℝ) * (Real.pi / 2) = 2 * Real.pi by push_cast; ring] at h1
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [h2] at h1
  exact h1.symm

/-! ### Inverse Euler-Skalierung: der Einheitskreis -/

/-- **Inverse Euler-Skalierung.** Division durch den Skalierungsfaktor `R₀e^{k_φθ}` liefert exakt den
Einheitskreis: `z / (R₀e^{kθ}) = e^{iθ}`. -/
theorem inverse_euler (R0 θ : ℝ) (hR0 : R0 ≠ 0) :
    goldenSpiral R0 θ / ((R0 * Real.exp (θ * kGolden) : ℝ) : ℂ) = Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by
  have hne : ((R0 * Real.exp (θ * kGolden) : ℝ) : ℂ) ≠ 0 :=
    (Complex.ofReal_ne_zero).mpr (mul_ne_zero hR0 (Real.exp_ne_zero _))
  rw [goldenSpiral_euler, div_eq_iff hne, mul_comm]

/-- **Kein Schluss.** Für `R₀ ≠ 0` ist die goldene Spirale injektiv: kein Punkt und kein Radius wird wiederholt. -/
theorem goldenSpiral_injective (R0 : ℝ) (hR0 : R0 ≠ 0) : Function.Injective (goldenSpiral R0) := by
  intro a b h
  rw [goldenSpiral, goldenSpiral] at h
  have hE : Complex.exp (((a : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I)) =
      Complex.exp (((b : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I)) :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR0) h
  have h1 : Complex.exp (((a : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I) -
      ((b : ℝ) : ℂ) * (((kGolden : ℝ) : ℂ) + Complex.I)) = 1 := by
    rw [Complex.exp_sub, hE, div_self (Complex.exp_ne_zero _)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
  rw [← sub_mul, ← Complex.ofReal_sub] at hn
  have hR : Complex.re (((n : ℤ) : ℂ) * (2 * ((Real.pi : ℝ) : ℂ) * Complex.I)) = 0 := by
    simp
  have hre := congrArg (fun z : ℂ => z.re) hn
  rw [hR] at hre
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_re,
    Complex.add_im, zero_mul, sub_zero, add_zero] at hre
  rcases mul_eq_zero.mp hre with h | h
  · exact sub_eq_zero.mp h
  · exact absurd h kGolden_ne_zero

/-! ### Rückkehrbedingungen -/

/-- **Klassifikation der Rückkehr bis auf einen reellen Faktor.** `z(θ+Θ) = λ·z(θ)` für alle θ gilt genau dann,
wenn `sin Θ = 0` ist (`Θ ∈ πℤ`) und `λ = e^{k_φΘ}·cos Θ` (mit `cos Θ = ±1`). -/
theorem return_classification (R0 Θ lam : ℝ) (hR0 : R0 ≠ 0) :
    (∀ θ : ℝ, goldenSpiral R0 (θ + Θ) = ((lam : ℝ) : ℂ) * goldenSpiral R0 θ) ↔
      (Real.sin Θ = 0 ∧ lam = Real.exp (Θ * kGolden) * Real.cos Θ) := by
  constructor
  · intro h
    have h0 := h 0
    rw [goldenSpiral_shift, goldenSpiral_zero] at h0
    have hs : shift Θ = ((lam : ℝ) : ℂ) := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hR0) h0
    rw [shift_eq_add] at hs
    obtain ⟨h1, h2⟩ := ofReal_eq_ofReal_add_mul_I hs
    refine ⟨?_, h2.symm⟩
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (Real.exp_ne_zero _)
    · exact h
  · rintro ⟨hs, hl⟩ θ
    rw [goldenSpiral_shift, shift_eq_add, hs]
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
    rw [← hl]

/-- Mit positivem Faktor ist Rückkehr nur nach vollen Drehungen möglich: `Θ = 2πm`, `λ = e^{k_φΘ}`. -/
theorem return_positive (R0 Θ lam : ℝ) (hR0 : R0 ≠ 0) (hlam : 0 < lam) :
    (∀ θ : ℝ, goldenSpiral R0 (θ + Θ) = ((lam : ℝ) : ℂ) * goldenSpiral R0 θ) ↔
      ∃ m : ℤ, Θ = (m : ℝ) * (2 * Real.pi) ∧ lam = Real.exp (Θ * kGolden) := by
  rw [return_classification R0 Θ lam hR0]
  constructor
  · rintro ⟨hs, hl⟩
    have he : 0 < Real.exp (Θ * kGolden) := Real.exp_pos _
    have hpos : 0 < Real.exp (Θ * kGolden) * Real.cos Θ := by
      rw [← hl]
      exact hlam
    have hc : 0 < Real.cos Θ := by nlinarith
    have hsq : Real.cos Θ ^ 2 = 1 := by
      have := Real.sin_sq_add_cos_sq Θ
      rw [hs] at this
      nlinarith
    have hcos : Real.cos Θ = 1 := by
      rcases sq_eq_one_iff.mp hsq with h | h
      · exact h
      · rw [h] at hc
        linarith
    obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff Θ).mp hcos
    exact ⟨m, hm.symm, by rw [hl, hcos, mul_one]⟩
  · rintro ⟨m, hm, hl⟩
    have htwo : (m : ℝ) * (2 * Real.pi) = (((2 * m : ℤ) : ℝ)) * Real.pi := by
      push_cast
      ring
    have hs : Real.sin Θ = 0 := by
      rw [hm, htwo, Real.sin_int_mul_pi]
    have hc : Real.cos Θ = 1 := by
      rw [hm, htwo, Real.cos_int_mul_pi]
      simp [_root_.zpow_mul]
    exact ⟨hs, by rw [hl, hc, mul_one]⟩

/-- Mit Faktor `1` (Punktschluss) ist nur die triviale Verschiebung möglich. -/
theorem return_one (R0 Θ : ℝ) (hR0 : R0 ≠ 0) :
    (∀ θ : ℝ, goldenSpiral R0 (θ + Θ) = goldenSpiral R0 θ) ↔ Θ = 0 := by
  have key : (∀ θ : ℝ, goldenSpiral R0 (θ + Θ) = ((1 : ℝ) : ℂ) * goldenSpiral R0 θ) ↔ Θ = 0 := by
    rw [return_classification R0 Θ 1 hR0]
    constructor
    · rintro ⟨hs, hl⟩
      have hsq : Real.cos Θ ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq Θ
        rw [hs] at this
        nlinarith
      have hc : Real.cos Θ = 1 := by
        rcases sq_eq_one_iff.mp hsq with h | h
        · exact h
        · rw [h, mul_neg_one] at hl
          have := Real.exp_pos (Θ * kGolden)
          linarith
      rw [hc, mul_one] at hl
      have hk : Θ * kGolden = 0 :=
        Real.exp_injective (calc Real.exp (Θ * kGolden) = 1 := hl.symm
          _ = Real.exp 0 := Real.exp_zero.symm)
      rcases mul_eq_zero.mp hk with h | h
      · exact h
      · exact absurd h kGolden_ne_zero
    · rintro rfl
      exact ⟨Real.sin_zero, by simp⟩
  constructor
  · intro h
    exact key.mp (fun θ => by rw [h θ, Complex.ofReal_one, one_mul])
  · rintro rfl θ
    rw [add_zero]

/-! ### Warum mehr Segmente allein nicht genügen -/

/-- Lesart 1 (Wachstumsfaktor φ je Teilschritt): der Spiralparameter `k_N = N·ln φ/(2π)` wächst streng mit
der Segmentzahl. -/
theorem k_grows_linearly : StrictMono (fun x : ℝ => x * (Real.log φ / (2 * Real.pi))) := by
  intro a b h
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  exact mul_lt_mul_of_pos_right h (div_pos log_goldenRatio_pos hπ)

/-- Lesart 2 (goldene Entfaltung je Umdrehung erhalten, `N` Teilschritte): der Spiralparameter ist unabhängig
von `N` gleich `k_φ`. -/
theorem k_of_refinement (N : ℕ) (hN : N ≠ 0) :
    (N : ℝ) * Real.log (φ ^ (4 / (N : ℝ))) / (2 * Real.pi) = kGolden := by
  rw [Real.log_rpow Real.goldenRatio_pos, kGolden]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp
  ring

/-- Verfeinerung: ein Teilschritt der Breite π/(2N) ist der Operator `e^{iπ/(2N)}·φ^{1/N}`. -/
theorem goldenSpiral_refine (R0 θ : ℝ) (N : ℕ) :
    goldenSpiral R0 (θ + Real.pi / (2 * (N : ℝ))) =
      Complex.exp ((((Real.pi / (2 * (N : ℝ)) : ℝ) : ℂ)) * Complex.I) * ((φ ^ (1 / (N : ℝ) : ℝ) : ℝ) : ℂ) *
        goldenSpiral R0 θ := by
  rw [goldenSpiral_shift, shift_eq]
  have hk : Real.pi / (2 * (N : ℝ)) * kGolden = Real.log (φ ^ (1 / (N : ℝ) : ℝ)) := by
    cases Nat.eq_zero_or_pos N with
    | inl h =>
      subst h
      simp [kGolden]
    | inr h =>
      have hN : (N : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt h
      rw [Real.log_rpow Real.goldenRatio_pos]
      unfold kGolden
      field_simp [hN, Real.pi_ne_zero]
  rw [hk, Real.exp_log (Real.rpow_pos_of_pos Real.goldenRatio_pos _), ← Complex.exp_mul_I]
  ring

/-- `N` verfeinerte Teilschritte ergeben wieder den Viertelschritt: die Entfaltung ist erhalten. -/
theorem refine_reproduces (N : ℕ) (hN : N ≠ 0) :
    shift (Real.pi / (2 * (N : ℝ))) ^ N = shift (Real.pi / 2) := by
  rw [← shift_nat_mul]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have : (N : ℝ) * (Real.pi / (2 * (N : ℝ))) = Real.pi / 2 := by
    field_simp
  rw [this]

/-! ### Relative innere/äußere Skalierung -/

/-- Spiralparameter eines radialen Faktors `F` je Winkelschritt `Δ`: `k = ln F/Δ`. -/
noncomputable def kOf (F Δ : ℝ) : ℝ := Real.log F / Δ

/-- `k` ist additiv über Faktoren: das Produkt der Faktoren bestimmt die absolute Bahn. -/
theorem kOf_mul (Fa Fb Δ : ℝ) (ha : 0 < Fa) (hb : 0 < Fb) : kOf (Fa * Fb) Δ = kOf Fa Δ + kOf Fb Δ := by
  unfold kOf
  rw [Real.log_mul ha.ne' hb.ne']
  ring

/-- Das Verhältnis der Faktoren bestimmt die relative Bahn. -/
theorem kOf_div (Fa Fb Δ : ℝ) (ha : 0 < Fa) (hb : 0 < Fb) : kOf (Fa / Fb) Δ = kOf Fa Δ - kOf Fb Δ := by
  unfold kOf
  rw [Real.log_div ha.ne' hb.ne']
  ring

theorem kOf_golden : kOf φ (Real.pi / 2) = kGolden := by
  unfold kOf kGolden
  field_simp

theorem kOf_golden_turn : kOf (φ ^ 4) (2 * Real.pi) = kGolden := by
  unfold kOf kGolden
  rw [Real.log_pow]
  field_simp
  ring

/-- Relative Bahn bei innerer und äußerer radialscher Skalierung: `z_rel(θ) = R₀·e^{θ(k_in − k_out + i)}`. -/
noncomputable def relOrbit (R0 kIn kOut θ : ℝ) : ℂ :=
  ((R0 : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * ((((kIn - kOut : ℝ) : ℂ)) + Complex.I))

/-- Radialfaktor der relativen Bahn. -/
noncomputable def relRadial (R0 kIn kOut θ : ℝ) : ℝ := R0 * Real.exp (θ * (kIn - kOut))

theorem relOrbit_eq (R0 kIn kOut θ : ℝ) :
    relOrbit R0 kIn kOut θ = ((relRadial R0 kIn kOut θ : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I) := by
  rw [relOrbit]
  have h : ((θ : ℝ) : ℂ) * ((((kIn - kOut : ℝ) : ℂ)) + Complex.I) =
      (((θ * (kIn - kOut) : ℝ) : ℂ)) + ((θ : ℝ) : ℂ) * Complex.I := by
    rw [mul_add, ← Complex.ofReal_mul]
  rw [h, exp_re_add_mul_I, ← Complex.exp_mul_I]
  conv_rhs => rw [relRadial, Complex.ofReal_mul]
  rw [mul_assoc]

/-- Nach einem Winkelschritt `Δ` trägt die relative Bahn den Faktor `F_in/F_out`. -/
theorem relOrbit_step (R0 FIn FOut Δ : ℝ) (hi : 0 < FIn) (ho : 0 < FOut) (hΔ : Δ ≠ 0) :
    relOrbit R0 (kOf FIn Δ) (kOf FOut Δ) Δ = ((R0 * (FIn / FOut) : ℝ) : ℂ) * Complex.exp (((Δ : ℝ) : ℂ) * Complex.I) := by
  have h1 : Δ * (kOf FIn Δ - kOf FOut Δ) = Real.log (FIn / FOut) := by
    rw [← kOf_div FIn FOut Δ hi ho]
    unfold kOf
    field_simp [hΔ]
  rw [relOrbit]
  have h : ((Δ : ℝ) : ℂ) * (((((kOf FIn Δ - kOf FOut Δ : ℝ) : ℂ))) + Complex.I) =
      ((Real.log (FIn / FOut) : ℝ) : ℂ) + ((Δ : ℝ) : ℂ) * Complex.I := by
    rw [mul_add, ← Complex.ofReal_mul, h1]
  rw [h, exp_re_add_mul_I, Real.exp_log (div_pos hi ho), ← Complex.exp_mul_I, ← mul_assoc, ← Complex.ofReal_mul]

/-- **Kreisbedingung.** Die relative Bahn hat konstanten Radius genau dann, wenn `k_in = k_out`
(äquivalent: `ln R_in − ln R_out` ist konstant). -/
theorem relOrbit_circle_iff (R0 kIn kOut : ℝ) (hR0 : 0 < R0) :
    (∃ r : ℝ, ∀ θ : ℝ, relRadial R0 kIn kOut θ = r) ↔ kIn = kOut := by
  constructor
  · rintro ⟨r, hr⟩
    have h0 : r = R0 := by
      symm
      simpa [relRadial] using hr 0
    have h1' := hr 1
    rw [h0] at h1'
    have hA : R0 * Real.exp (kIn - kOut) = R0 := by simpa [relRadial] using h1'
    have hB : Real.exp (kIn - kOut) * R0 = 1 * R0 := by
      rw [one_mul, mul_comm (Real.exp (kIn - kOut)) R0]
      exact hA
    have h3 : Real.exp (kIn - kOut) = 1 := mul_right_cancel₀ hR0.ne' hB
    have h4 : kIn - kOut = 0 := by
      refine Real.exp_injective ?_
      rw [h3]
      simp
    linarith
  · rintro rfl
    exact ⟨R0, fun θ => by simp [relRadial]⟩

/-- Nichtidentifizierbarkeitsfaser der Zweifaktor-Zerlegung (`S_in, S_out ↦ cS_in, S_out/c`): das Produkt — die
segmentierte Rate — ist konstant … -/
theorem fiber_product (Sin Sout c : ℝ) (hc : c ≠ 0) : (c * Sin) * (Sout / c) = Sin * Sout := by
  field_simp

/-- ... das Logarithmus-Verhältnis — der Formparameter der relativen Bahn — nicht. -/
theorem fiber_logratio (Sin Sout c : ℝ) (hc : 0 < c) (hi : 0 < Sin) (ho : 0 < Sout) :
    Real.log ((c * Sin) / (Sout / c)) = Real.log (Sin / Sout) + 2 * Real.log c := by
  rw [Real.log_div (mul_ne_zero hc.ne' hi.ne') (div_ne_zero ho.ne' hc.ne'), Real.log_mul hc.ne' hi.ne',
    Real.log_div ho.ne' hc.ne', Real.log_div hi.ne' ho.ne']
  ring

/-- Symmetrische Aufteilung der goldenen Entfaltung auf inneren und äußeren Faktor (`√φ` je): Produkt `φ` — die
absolute Bahn ist die goldene Spirale —, Verhältnis `1` — die relative Bahn hat konstanten Radius. -/
theorem symmetric_split (Δ : ℝ) :
    Real.sqrt φ * Real.sqrt φ = φ ∧ kOf (Real.sqrt φ * Real.sqrt φ) Δ = kOf φ Δ ∧
      kOf (Real.sqrt φ / Real.sqrt φ) Δ = 0 := by
  refine ⟨Real.mul_self_sqrt Real.goldenRatio_pos.le, by rw [Real.mul_self_sqrt Real.goldenRatio_pos.le], ?_⟩
  unfold kOf
  rw [div_self (Real.sqrt_pos.2 Real.goldenRatio_pos).ne', Real.log_one, zero_div]

end CarmenCore.V25.UnitCircle
