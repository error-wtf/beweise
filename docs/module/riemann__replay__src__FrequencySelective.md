# FrequencySelective.lean

- Quelle: [eigen/riemann/replay/src/FrequencySelective.lean](../../eigen/riemann/replay/src/FrequencySelective.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/FrequencySelective.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `1de89c0b23ae3ca77e957818e8d2c0d2041bb6a4d49910be68540294c937ed86`; Arbeitsstand (mtime, UTC): `2026-12-02T10:54:44+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `LaguerrePringsheimBridge`, `Mathlib.Analysis.Analytic.OfScalars`
- Namespace-Zeilen: `RHResearch.FrequencySelective`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 25 Theorem-Einträge | [`FrequencySelective`](../../eigen/riemann/replay/src/FrequencySelective.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__FrequencySelective.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__FrequencySelective.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 10 Axiomabfragen | [`FrequencySelective`](../../eigen/riemann/replay/src/FrequencySelective.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/FrequencySelective.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 10 Axiomabfragen | [`FrequencySelective`](../../eigen/riemann/replay/src/FrequencySelective.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/FrequencySelective.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.FrequencySelective.aligned_mode_norm`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FrequencySelective.aligned_w`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FrequencySelective.laguerreDifference`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FrequencySelective.mellinPoleInterpolation`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FrequencySelective.mode_detuning`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FrequencySelective.mode_normSq`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FrequencySelective.mode_trichotomy`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FrequencySelective.rhOfShiftedDiskExtension`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FrequencySelective.rhOfShiftedTaylorRadius`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FrequencySelective.shiftedH_eq_logDeriv`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Die Möbius-Transformation des Spektralparameters bestimmt Betrag, Resonanz und Detuning der Polmode; nach Anpassen der Höhe verschiebt sich die relevante Geometrie. Die RH-Consumer benötigen weiter eine analytische Erweiterung oder einen nachgewiesenen Taylor-Radius.

## Einzelaussagen

### `mode_normSq` · theorem

[Original, Zeile 14](../../eigen/riemann/replay/src/FrequencySelective.lean#L14). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mode_normSq (δ T : ℝ) :
    normSq (mode δ T) = ((1+δ)^2+T^2)/((1-δ)^2+T^2)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `mode_trichotomy` · theorem

[Original, Zeile 20](../../eigen/riemann/replay/src/FrequencySelective.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mode_trichotomy (δ T : ℝ) (hδ : δ < 1) :
    (‖mode δ T‖ < 1 ↔ δ < 0) ∧
    (‖mode δ T‖ = 1 ↔ δ = 0) ∧
    (1 < ‖mode δ T‖ ↔ 0 < δ)
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `rw` (schreibt mit angegebenen Gleichheiten um); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `mode_detuning` · theorem

[Original, Zeile 50](../../eigen/riemann/replay/src/FrequencySelective.lean#L50). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mode_detuning (δ T τ : ℝ) :
    normSq (mode δ (T-τ)) = 1 + 4*δ/((1-δ)^2+(T-τ)^2) ∨ (δ = 1 ∧ T = τ)
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `constructor` (zerlegt das Ziel über seine Konstruktoren); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `aligned_w` · theorem

[Original, Zeile 60](../../eigen/riemann/replay/src/FrequencySelective.lean#L60). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem aligned_w (δ : ℝ) :
    toW ((1/2 : ℂ) + (δ : ℂ)) = (((δ-1)/(δ+1) : ℝ) : ℂ)
```

Im Beweisskript sichtbar: `ring_nf` (normalisiert Polynomterme).

### `aligned_mode_norm` · theorem

[Original, Zeile 66](../../eigen/riemann/replay/src/FrequencySelective.lean#L66). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem aligned_mode_norm (δ : ℝ) (hlo : 0 < δ) (hhi : δ < 1) :
    ‖mode δ 0‖ = (1+δ)/(1-δ)
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `ring_nf` (normalisiert Polynomterme).

### `mellinPoleInterpolation` · theorem

[Original, Zeile 77](../../eigen/riemann/replay/src/FrequencySelective.lean#L77). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinPoleInterpolation (s z : ℂ) (hs : s ≠ 0) (hs1 : s ≠ 1)
    (hz : z ≠ 0) (hz1 : z ≠ 1) (hsz : s ≠ z) :
    (1/(s-z) - ((1-s)*(1/(-z)) + s*(1/(1-z)))) / (s*(s-1)) =
      1/(z*(z-1)*(s-z))
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `laguerreDifference` · theorem

[Original, Zeile 96](../../eigen/riemann/replay/src/FrequencySelective.lean#L96). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem laguerreDifference (k j : ℕ) :
    minusOneLaguerreCoeff (k+1) j = ordinaryLaguerreCoeff (k+1) j - ordinaryLaguerreCoeff k j
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `shiftedProduct_analytic` · theorem

[Original, Zeile 110](../../eigen/riemann/replay/src/FrequencySelective.lean#L110). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem shiftedProduct_analytic (τ : ℝ) (s : ℂ) :
    AnalyticAt ℂ (shiftedProduct τ) s
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `shiftedProduct_euler` · theorem

[Original, Zeile 116](../../eigen/riemann/replay/src/FrequencySelective.lean#L116). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem shiftedProduct_euler (τ : ℝ) (s : ℂ) (hs : 1 < s.re) :
    shiftedProduct τ s ≠ 0
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `shiftedH_eq_logDeriv` · theorem

[Original, Zeile 122](../../eigen/riemann/replay/src/FrequencySelective.lean#L122). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem shiftedH_eq_logDeriv (τ : ℝ) (w : ℂ)
    (hn : shiftedProduct τ (toS w) ≠ 0) :
    shiftedH τ w = logDeriv (shiftedProduct τ) (toS w) / 2
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um).

### `rhOfShiftedDiskExtension` · theorem

[Original, Zeile 142](../../eigen/riemann/replay/src/FrequencySelective.lean#L142). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rhOfShiftedDiskExtension (τ : ℝ) {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hg : F =ᶠ[𝓝 0] shiftedH τ) : RiemannHypothesis
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `rw` (schreibt mit angegebenen Gleichheiten um); `rwa` (schreibt um und benutzt eine passende Annahme); `ring` (normalisiert Polynomidentitäten); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms).

### `rhOfShiftedTaylorRadius` · theorem

[Original, Zeile 208](../../eigen/riemann/replay/src/FrequencySelective.lean#L208). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rhOfShiftedTaylorRadius (τ : ℝ) {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hg : HasFPowerSeriesAt (shiftedH τ) p 0) (hr : 1 ≤ p.radius) : RiemannHypothesis
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
