# JumpDecay.lean

- Quelle: [eigen/riemann/replay/src/JumpDecay.lean](../../eigen/riemann/replay/src/JumpDecay.lean)
- Herkunft im Arbeitsbestand: `beweise/Master-V1.L18crv8C/JumpDecay.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `ecd0e2b30c6ca83726f91f46b81af585760cb703c194915adcafea3e8c73e878`; Arbeitsstand (mtime, UTC): `2026-11-25T16:09:29+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `JumpTransport`, `Mathlib.Analysis.Fourier.RiemannLebesgueLemma`
- Namespace-Zeilen: `JumpDecay`
- Kompilierungs- und Axiomstatus: [Replay](../REPRODUZIEREN.md); nur die exakte Quittung ist Evidenz.

## Fachliche Einordnung

Der getiltete Kern wird als L¹-Funktion gebunden und der Jump als Fouriertransform dargestellt. Sein Verschwinden im Hochfrequenzlimit widerspricht einer uniformen positiven Untergrenze, nicht punktweiser Nichtverschwindung.

## Einzelaussagen

### `tilt_L1` · theorem

[Original, Zeile 9](../../eigen/riemann/replay/src/JumpDecay.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem tilt_L1 (b : ℝ) : Integrable (tilt b)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `asFourier` · theorem

[Original, Zeile 11](../../eigen/riemann/replay/src/JumpDecay.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem asFourier (b u : ℝ) : D ((u : ℂ) + I*b) = 𝓕 (tilt b) (-u/(2*Real.pi))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `limit` · theorem

[Original, Zeile 22](../../eigen/riemann/replay/src/JumpDecay.lean#L22). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem limit (b : ℝ) : Tendsto (fun u : ℝ => D ((u : ℂ) + I*b)) atTop (𝓝 0)
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen).

### `noFloor` · theorem

[Original, Zeile 27](../../eigen/riemann/replay/src/JumpDecay.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem noFloor (b : ℝ) : ¬ ∃ c : ℝ, 0 < c ∧ ∀ᶠ u : ℝ in atTop, c ≤ ‖D ((u : ℂ) + I*b)‖
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
