# ThetaSeriesDifferentiation.lean

- Quelle: [eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaSeriesDifferentiation.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `f65d0adbb8fe243db10b42871e47db03f9a440f15f9cf14f792b393ff61c45f5`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaJacobiInversion`, `Mathlib.Analysis.Calculus.SmoothSeries`, `Mathlib.Analysis.Complex.RealDeriv`, `Mathlib.Analysis.SpecialFunctions.ExpDeriv`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `ThetaSeriesDifferentiation`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 27 Theorem-Einträge | [`ThetaSeriesDifferentiation`](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaSeriesDifferentiation.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaSeriesDifferentiation.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`ThetaSeriesDifferentiation`](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaSeriesDifferentiation.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`ThetaSeriesDifferentiation`](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaSeriesDifferentiation.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `ThetaSeriesDifferentiation.gaussianMoment_hasDerivAt`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaSeriesDifferentiation.gaussianMoment_summable`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaSeriesDifferentiation.logThetaDifferential_eq_series`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaSeriesDifferentiation.thetaSeries_inv`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Beweist die Ableitung der Einzelmoden und verwendet summierbare Majoranten für den Differentiationstausch; das Differenzieren einer unendlichen Reihe ist hier ein eigener Teil des Beweises.

## Einzelaussagen

### `modeParameter_pos` · theorem

[Original, Zeile 33](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L33). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem modeParameter_pos (n : ℕ) : 0 < modeParameter n
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen).

### `momentMode_hasDerivAt` · theorem

[Original, Zeile 37](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L37). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem momentMode_hasDerivAt (k n : ℕ) (y : ℝ) :
    HasDerivAt (momentMode k n) (-momentMode (k + 1) n y) y
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `majorant_summable` · theorem

[Original, Zeile 52](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L52). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem majorant_summable {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Summable (majorant a k)
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `norm_momentMode_le` · theorem

[Original, Zeile 57](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L57). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem norm_momentMode_le (k n : ℕ) {a y : ℝ} (ha : 0 < a) (hay : a ≤ y) :
    ‖momentMode k n y‖ ≤ majorant a k n
```

Im Beweisskript sichtbar: `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `calc` (verkettet Gleichheiten oder Ungleichungen); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen).

### `gaussianMoment_summable` · theorem

[Original, Zeile 87](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L87). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem gaussianMoment_summable (k : ℕ) (y : ℝ) (hy : 0 < y) :
    Summable (fun n => momentMode k n y)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `gaussianMoment_hasDerivAt` · theorem

[Original, Zeile 92](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L92). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem gaussianMoment_hasDerivAt (k : ℕ) (y : ℝ) (hy : 0 < y) :
    HasDerivAt (gaussianMoment k) (-gaussianMoment (k + 1) y) y
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `hv` · theorem

[Original, Zeile 115](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L115). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem hv (x : ℝ) : HasDerivAt v (2 * v x) x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `hV` · theorem

[Original, Zeile 120](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L120). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem hV (x : ℝ) : HasDerivAt V (2 * V x) x
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `hW` · theorem

[Original, Zeile 124](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L124). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem hW (x : ℝ) : HasDerivAt W (W x / 2) x
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `hg` · theorem

[Original, Zeile 130](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L130). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem hg (k : ℕ) (x : ℝ) : HasDerivAt (g k) (-2 * V x * g (k + 1) x) x
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `hA` · theorem

[Original, Zeile 138](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L138). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem hA (x : ℝ) : HasDerivAt A (-4 * V x * g 1 x) x
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `weighted_eq` · theorem

[Original, Zeile 144](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L144). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem weighted_eq (x : ℝ) : weightedLogTheta x = W x * A x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `weighted_hasDerivAt` · theorem

[Original, Zeile 149](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L149). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem weighted_hasDerivAt (x : ℝ) :
    HasDerivAt weightedLogTheta (W x * (A x / 2 - 4 * V x * g 1 x)) x
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `weighted_second` · theorem

[Original, Zeile 155](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L155). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem weighted_second (x : ℝ) :
    iteratedDeriv 2 weightedLogTheta x = W x * (A x / 4 - 12 * V x * g 1 x + 8 * V x ^ 2 * g 2 x)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `thetaSeries_eq_gaussianMoments` · theorem

[Original, Zeile 170](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L170). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_eq_gaussianMoments (t : ℝ) (ht : 0 < t) :
    thetaSeries t = 2 * (↑t : ℂ) ^ 4 * gaussianMoment 2 (t ^ 2) -
      3 * (↑t : ℂ) ^ 2 * gaussianMoment 1 (t ^ 2)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `logThetaDifferential_eq_series` · theorem

[Original, Zeile 184](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L184). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem logThetaDifferential_eq_series (x : ℝ) :
    (iteratedDeriv 2 weightedLogTheta x - weightedLogTheta x / 4) / 4 =
      (Real.exp (x / 2) : ℂ) * thetaSeries (Real.exp x)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `thetaSeries_inv` · theorem

[Original, Zeile 195](../../eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean#L195). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_inv (t : ℝ) (ht : 0 < t) : thetaSeries t⁻¹ = (t : ℂ) * thetaSeries t
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
