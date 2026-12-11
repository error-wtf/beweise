# RadialP0.lean

- Quelle: [eigen/ssz-verwandt/radiale-transformation/e25f4c9de876/RadialP0.lean](../../eigen/ssz-verwandt/radiale-transformation/e25f4c9de876/RadialP0.lean)
- Herkunft im Arbeitsbestand: `physics/math-revision.TiPD2jlh/lean/replay.p1gDFdWn/RadialP0.lean`; Zuordnung: SSZ-Bezug: radiale-transformation.
- SHA-256: `e25f4c9de8763aa6f32e346cf10ff572364e198edc6ab2f391b0f76e213dd60c`; Arbeitsstand (mtime, UTC): `2026-11-24T14:13:51.953858+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.MeasureTheory.Function.JacobianOneDim`, `Mathlib.Analysis.SpecialFunctions.Log.Deriv`
- Namespace-Zeilen: `RadialP0`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`e25f4c9de876.RadialP0`](../../eigen/ssz-verwandt/radiale-transformation/e25f4c9de876/RadialP0.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Historische Varianten der radialen Normintegral-Identität. Rechenstand und Variablendefinitionen gelten jeweils für genau diese Datei; der aktuelle Replay der Differentialidentität bestätigt keine alte Fassung automatisch.

## Einzelaussagen

### `measurable_rho` · lemma

[Original, Zeile 32](../../eigen/ssz-verwandt/radiale-transformation/e25f4c9de876/RadialP0.lean#L32). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private lemma measurable_rho : Measurable fun r : ℝ => ENNReal.ofReal r⁻¹
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `map_exp_volume_eq` · theorem

[Original, Zeile 52](../../eigen/ssz-verwandt/radiale-transformation/e25f4c9de876/RadialP0.lean#L52). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem map_exp_volume_eq :
    (volume : Measure ℝ).map Real.exp
      = (volume.restrict (Set.Ioi (0:ℝ))).withDensity (fun r => ENNReal.ofReal r⁻¹)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `constructor` (zerlegt das Ziel über seine Konstruktoren); `exact` (übergibt einen expliziten Beweisterm).

### `lintegral_exp_pullback` · theorem

[Original, Zeile 81](../../eigen/ssz-verwandt/radiale-transformation/e25f4c9de876/RadialP0.lean#L81). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem lintegral_exp_pullback (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) * g (Real.exp x))
      = ∫⁻ r in Set.Ioi (0:ℝ), g r
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `liouville_isometry` · theorem

[Original, Zeile 113](../../eigen/ssz-verwandt/radiale-transformation/e25f4c9de876/RadialP0.lean#L113). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem liouville_isometry (u : ℝ → ℝ) (hu : Measurable u) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((Real.exp (x/2) * u (Real.exp x))^2))
      = ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal ((u r)^2)
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `exact` (übergibt einen expliziten Beweisterm); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `calc` (verkettet Gleichheiten oder Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
