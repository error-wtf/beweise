# JumpDecay.lean

- Quelle: [eigen/riemann/replay/src/JumpDecay.lean](../../eigen/riemann/replay/src/JumpDecay.lean)
- Herkunft im Arbeitsbestand: `beweise/Master-V1.L18crv8C/JumpDecay.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `ecd0e2b30c6ca83726f91f46b81af585760cb703c194915adcafea3e8c73e878`; Arbeitsstand (mtime, UTC): `2026-11-25T16:09:29+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `JumpTransport`, `Mathlib.Analysis.Fourier.RiemannLebesgueLemma`
- Namespace-Zeilen: `JumpDecay`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 15 Theorem-Einträge | [`JumpDecay`](../../eigen/riemann/replay/src/JumpDecay.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__JumpDecay.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__JumpDecay.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`JumpDecay`](../../eigen/riemann/replay/src/JumpDecay.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/JumpDecay.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`JumpDecay`](../../eigen/riemann/replay/src/JumpDecay.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/JumpDecay.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `JumpDecay.asFourier`: `Classical.choice`, `Quot.sound`, `propext`.
- `JumpDecay.limit`: `Classical.choice`, `Quot.sound`, `propext`.
- `JumpDecay.noFloor`: `Classical.choice`, `Quot.sound`, `propext`.
- `JumpDecay.tilt_L1`: `Classical.choice`, `Quot.sound`, `propext`.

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
