# ThetaMellinConvergence.lean

- Quelle: [eigen/riemann/replay/src/ThetaMellinConvergence.lean](../../eigen/riemann/replay/src/ThetaMellinConvergence.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaMellinConvergence.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `bb9129722dbf1efd947e7ff57b188abcfd6835ce54ccd562988b531f26c9df81`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaEndpoints`, `Mathlib.Analysis.MellinTransform`, `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `ThetaMellinConvergence`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 5 Theorem-Einträge | [`ThetaMellinConvergence`](../../eigen/riemann/replay/src/ThetaMellinConvergence.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaMellinConvergence.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaMellinConvergence.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`ThetaMellinConvergence`](../../eigen/riemann/replay/src/ThetaMellinConvergence.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaMellinConvergence.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`ThetaMellinConvergence`](../../eigen/riemann/replay/src/ThetaMellinConvergence.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaMellinConvergence.log) |

## Fachliche Einordnung

Stetigkeit und Abnahme bei ∞ und 0 liefern hinreichende Endpunktkontrolle für das Mellin-Integral. Konvergenz ist nicht mit Positivität des komplexen Integrals zu verwechseln.

## Einzelaussagen

### `thetaSeries_continuousOn` · theorem

[Original, Zeile 27](../../eigen/riemann/replay/src/ThetaMellinConvergence.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_continuousOn : ContinuousOn thetaSeries (Ioi (0 : ℝ))
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `thetaSeries_atTop_exp` · theorem

[Original, Zeile 44](../../eigen/riemann/replay/src/ThetaMellinConvergence.lean#L44). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem thetaSeries_atTop_exp :
    thetaSeries =O[atTop] (fun t : ℝ => Real.exp (-(1 / 2) * t))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `thetaSeries_atTop_power` · theorem

[Original, Zeile 60](../../eigen/riemann/replay/src/ThetaMellinConvergence.lean#L60). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_atTop_power (a : ℝ) : thetaSeries =O[atTop] (fun t : ℝ => t ^ a)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `thetaSeries_zero_power` · theorem

[Original, Zeile 65](../../eigen/riemann/replay/src/ThetaMellinConvergence.lean#L65). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_zero_power (a : ℝ) :
    thetaSeries =O[𝓝[>] 0] (fun t : ℝ => t ^ a)
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `thetaSeries_mellinConvergent` · theorem

[Original, Zeile 84](../../eigen/riemann/replay/src/ThetaMellinConvergence.lean#L84). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellinConvergent (s : ℂ) : MellinConvergent thetaSeries s
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
