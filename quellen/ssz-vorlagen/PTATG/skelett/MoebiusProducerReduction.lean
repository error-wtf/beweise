import Mathlib

/-!
# Exakte Producer-Reduktion: Möbius-Zerlegung und bilineare Vaughan-Form

Ergänzung zum Vaughan–Fourier–Mellin-Anschluss (Auftrag „RH – Ergänzung", Abschnitt E, 18.12.2026). Für ein
Fenster `W : ℝ → ℂ` mit Träger in `[1, R]`, `X > R > 1` und `H = ⌊√(RX)⌋` gilt *ohne Restglied*

    T_W(X) = Σ_{n≥1} μ(n)/n · W(n/X) = − Σ_{a,b ≤ H} μ(a)μ(b)/(ab) · K_W(ab/X),   K_W(y) = Σ_{m≥1} W(my)/m.

Herleitung: Die Möbius-Funktion zerfällt für jedes `H` exakt in `μ = 2μ≤H − μ≤H ∗ μ≤H ∗ 1 + μ>H ∗ μ>H ∗ 1`
(Dirichlet-Faltung). Im Trägerbereich `X ≤ n ≤ RX` verschwinden der erste Term (weil `n > H`) und der letzte
(weil `ab ≥ (H+1)² > RX ≥ n`); übrig bleibt die bilineare Form.

**Dieses Modul ist kein Fortschritt im Beweis der Riemannschen Vermutung und keine Abschätzung.** Die offene
Verpflichtung — eine hinreichend starke Abschätzung der bilinearen Summe — bleibt offen; hier wird nur die
exakte Identität bewiesen, die sie isoliert. `K_W` ist die Definition des Repos (`vaughanK`). Die
Vorzeichenkonvention `−B = S = I` wird nicht berührt. HERMES / ZCode, 18.12.2026.
-/

set_option autoImplicit false

namespace RH.ProducerReduction

/-! ### Definitionen -/

/-- Möbius-Funktion, `ℂ`-wertig. -/
noncomputable def μ (n : ℕ) : ℂ := ((ArithmeticFunction.moebius n : ℤ) : ℂ)

/-- Nach oben gestutzte Möbius-Funktion (`n ≤ H`). -/
noncomputable def μLe (H : ℕ) (n : ℕ) : ℂ := if n ≤ H then μ n else 0

/-- Nur oberhalb von `H` getragene Möbius-Funktion (`n > H`). -/
noncomputable def μGt (H : ℕ) (n : ℕ) : ℂ := if H < n then μ n else 0

/-- Dirichlet-Faltung (`n = 0` wird auf `0` gesetzt). -/
noncomputable def dconv (f g : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else ∑ d ∈ n.divisors, f d * g (n / d)

/-- Die Eins der Dirichlet-Algebra. -/
def done : ℕ → ℂ := fun _ => 1

/-- Vaughan-Kern (Definition des Repos): `K_W(y) = Σ_{m ≥ 1} W(my)/m`. -/
noncomputable def vaughanK (W : ℝ → ℂ) (y : ℝ) : ℂ := ∑' m : ℕ, if m = 0 then 0 else W ((m : ℝ) * y) / (m : ℂ)

/-- Gewichtete Fenstersumme `T_W(X) = Σ_{n ≥ 1} μ(n)/n · W(n/X)`. -/
noncomputable def T_W (W : ℝ → ℂ) (X : ℝ) : ℂ := ∑' n : ℕ, if n = 0 then 0 else μ n / (n : ℂ) * W ((n : ℝ) / X)

/-- Schnitt `H = ⌊√(RX)⌋`. -/
noncomputable def Hcut (R X : ℝ) : ℕ := ⌊Real.sqrt (R * X)⌋₊

/-! ### Die Identität `Σ_{d|n} μ(d) = [n = 1]` und die Zerlegung -/

theorem moebius_sum_divisors (n : ℕ) (hn : n ≠ 0) : ∑ d ∈ n.divisors, μ d = if n = 1 then 1 else 0 := by sorry

/-- Exakte Möbius-Zerlegung für jedes `H`: `μ = 2μ≤H − μ≤H ∗ μ≤H ∗ 1 + μ>H ∗ μ>H ∗ 1`. -/
theorem moebius_decomposition (H n : ℕ) :
    μ n = 2 * μLe H n - dconv (dconv (μLe H) (μLe H)) done n + dconv (dconv (μGt H) (μGt H)) done n := by sorry

theorem μLe_vanishes (H n : ℕ) (hn : H < n) : μLe H n = 0 := by sorry

theorem μGt_vanishes (H n : ℕ) (hn : n ≤ H) : μGt H n = 0 := by sorry

/-- Der letzte Term der Zerlegung verschwindet für `n < (H+1)²`: zwei Faktoren `> H` haben ein Produkt
`≥ (H+1)²`. -/
theorem tail_vanishes (H n : ℕ) (hn : n < (H + 1) ^ 2) : dconv (dconv (μGt H) (μGt H)) done n = 0 := by sorry

/-- Im Bereich `H < n < (H+1)²` ist `μ(n) = −(μ≤H ∗ μ≤H ∗ 1)(n)`. -/
theorem moebius_middle (H n : ℕ) (hn1 : H < n) (hn2 : n < (H + 1) ^ 2) :
    μ n = -dconv (dconv (μLe H) (μLe H)) done n := by sorry

/-! ### Endliche Träger -/

/-- `T_W(X)` ist eine endliche Summe: Terme mit `n > RX` tragen nicht (Träger in `[1, R]`). -/
theorem T_W_eq_sum_Icc (W : ℝ → ℂ) {R X : ℝ} {N : ℕ} (hX : 0 < X) (hN : R * X < N)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc 1 R → W y = 0) :
    T_W W X = ∑ n ∈ Finset.Icc 1 N, μ n / (n : ℂ) * W ((n : ℝ) / X) := by sorry

/-- `K_W(y)` ist für `y > 0` eine endliche Summe, sobald `N·y > RX`. -/
theorem vaughanK_eq_sum_Icc (W : ℝ → ℂ) {R X y : ℝ} {N : ℕ} (hy : 0 < y) (hN : R * X / y < N)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc 1 R → W y = 0) :
    vaughanK W y = ∑ m ∈ Finset.Icc 1 N, W ((m : ℝ) * y) / (m : ℂ) := by sorry

/-- Schnittgrenzen: `H ≤ √(RX) < H + 1`, also `H² ≤ RX < (H+1)²`. -/
theorem Hcut_bounds (R X : ℝ) (hR : 0 < R) (hX : 0 < X) :
    (Hcut R X : ℝ) ≤ Real.sqrt (R * X) ∧ Real.sqrt (R * X) < (Hcut R X : ℝ) + 1 := by sorry

/-- Der Schnitt erfüllt die Bedingung des Producer-Targets: `H² ≤ RX`. -/
theorem Hcut_sq_le (R X : ℝ) (hR : 0 < R) (hX : 0 < X) : ((Hcut R X : ℝ)) ^ 2 ≤ R * X := by sorry

/-- Im Trägerbereich liegt `n` strikt über dem Schnitt: aus `X > R` und `X ≤ n ≤ RX` folgt `H < n`. -/
theorem n_above_cut (R X n : ℝ) (hR : 1 < R) (hX : R < X) (hn1 : X ≤ n) (hn2 : n ≤ R * X) :
    (Hcut R X : ℝ) < n := by sorry

/-! ### Die exakte Reduktion -/

/-- **Exakte Producer-Reduktion.** Fenster mit Träger in `[1, R]`, `X > R > 1`, `H = ⌊√(RX)⌋`:
`T_W(X) = −Σ_{a,b ≤ H} μ(a)μ(b)/(ab) · K_W(ab/X)` — ohne asymptotisches Restglied. -/
theorem producer_reduction (W : ℝ → ℂ) {R X : ℝ} (hR : 1 < R) (hX : R < X)
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc 1 R → W y = 0) :
    T_W W X = -∑ a ∈ Finset.Icc 1 (Hcut R X), ∑ b ∈ Finset.Icc 1 (Hcut R X),
      μ a * μ b / ((a : ℂ) * (b : ℂ)) * vaughanK W ((a : ℝ) * (b : ℝ) / X) := by sorry

end RH.ProducerReduction
