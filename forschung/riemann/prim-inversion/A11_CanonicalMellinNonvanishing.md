# A11: `CanonicalMellinNonvanishing` — Nichtverschwindung des kanonischen Mellin-Zählers

- **Lean-Datei:** [`beweisversuche/RH_A11/CanonicalMellinNonvanishing.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/CanonicalMellinNonvanishing.lean)
- **Axiom-/Compile-Protokoll:** [`CanonicalMellinNonvanishing.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/CanonicalMellinNonvanishing.compile.log)
- **Prüfstand:** **11/11 Sätze** mit Lean 4 `v4.35.0-rc4`, `-DwarningAsError=true`, **0 `sorry`**, `#print axioms`: ausschließlich Standardaxiome (`propext`, `Classical.choice`, `Quot.sound`). *(Außerhalb des zentralen Voll-Replays.)*

## Bewiesene Sätze

1. **`sinh_ne_zero_of_re_ne_zero` & `sinh_div_ne_zero_of_re_ne_zero`:**
   Für jedes $a > 0$ und jedes $z \in \mathbb{C}$ mit $\operatorname{Re}(z) \neq 0$ gilt $\dfrac{\sinh(az)}{az} \neq 0$.
2. **`norm_sinh_sub_self_le_sq` & `norm_sinh_div_sub_one_le`:**
   Für $\|w\| \le 1$ gilt $\|\sinh(w) - w\| \le \|w\|^2$ und (für $w \neq 0$) $\left\|\dfrac{\sinh(w)}{w} - 1\right\| \le \|w\|$.
3. **`canonicalTerm_norm_summable` & `canonicalG_multipliable`:**
   Für $a_j = h / 2^{j+1}$ ($h > 0$) konvergiert die Summe $\sum_{j=0}^\infty \|f_j(z) - 1\|$ und damit das unendliche Produkt
   $$G_h(z) = \prod_{j=0}^\infty \frac{\sinh(a_j z)}{a_j z}$$
   für **jedes** $z \in \mathbb{C}$.
4. **`canonicalG_ne_zero_of_re_ne_zero`:**
   Über `Complex.cexp_tsum_eq_tprod` und `Complex.norm_log_one_add_half_le_self` gilt $G_h(z) \neq 0$ für alle $z \in \mathbb{C}$ mit $\operatorname{Re}(z) \neq 0$.
5. **`canonicalMellinNumerator_ne_zero_off_axis`:**
   Für
   $$\widehat{W}_h(s) = s(s+1) e^{(s+1/2)v_0} G_h(s+1/2) G_h(-s-1/2)$$
   gilt für alle $h > 0$, $v_0 \in \mathbb{R}$ und alle $s \in \mathbb{C}$ mit $-1 < \operatorname{Re}(s) < 0$ und $\operatorname{Re}(s) \neq -1/2$:
   $$\widehat{W}_h(s) \neq 0.$$
   Hypothetische außeraxiale Pole von $1/\zeta(1+s)$ können daher nicht durch den kanonischen Zähler aufgehoben werden.

## Ehrliche Abgrenzung (was weiterhin offen ist)

- Dieses Modul schließt **den Nichtverschwindungsbaustein von A11** ab.
- Weiterhin **offen**: der vollständige analytische Landau-Consumer (Differentiation unter dem Integral, Taylor-Positivität, Poisson–Fourier-Inversion der Nullfortsetzung), der **unbedingte arithmetische Producer** ($\mathcal{R}(X, Y(X)) \le C_\varepsilon X^{-1/2+\varepsilon}$) und damit **`RiemannHypothesis`**.
