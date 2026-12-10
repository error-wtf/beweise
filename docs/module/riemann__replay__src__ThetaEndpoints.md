# ThetaEndpoints.lean

- Quelle: [eigen/riemann/replay/src/ThetaEndpoints.lean](../../eigen/riemann/replay/src/ThetaEndpoints.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaEndpoints.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `7d6d80b8ee281c68f2c2b320747e16a75a1ff75af9c845c22c0fc656248cb1fd`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaSeriesDifferentiation`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `ThetaEndpoints`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 9 Theorem-Einträge | [`ThetaEndpoints`](../../eigen/riemann/replay/src/ThetaEndpoints.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaEndpoints.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaEndpoints.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`ThetaEndpoints`](../../eigen/riemann/replay/src/ThetaEndpoints.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaEndpoints.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`ThetaEndpoints`](../../eigen/riemann/replay/src/ThetaEndpoints.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaEndpoints.log) |

## Fachliche Einordnung

Vergleicht die einzelnen Gaußmomente mit einer expliziten Majorante und bindet beide Endpunkte. Ohne beide Endpunktabschätzungen ist die gesamte Mellin-Konvergenzbehauptung nicht abgesichert.

## Einzelaussagen

### `mass_nonneg` · theorem

[Original, Zeile 26](../../eigen/riemann/replay/src/ThetaEndpoints.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem mass_nonneg (k : ℕ) : 0 ≤ gaussianAnchorMass k
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `pi_le_modeParameter` · theorem

[Original, Zeile 29](../../eigen/riemann/replay/src/ThetaEndpoints.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem pi_le_modeParameter (n : ℕ) : Real.pi ≤ modeParameter n
```

Im Beweisskript sichtbar: `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `norm_momentMode_eq` · theorem

[Original, Zeile 36](../../eigen/riemann/replay/src/ThetaEndpoints.lean#L36). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem norm_momentMode_eq (k n : ℕ) (y : ℝ) :
    ‖momentMode k n y‖ = modeParameter n ^ k * Real.exp (-(modeParameter n * y))
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `norm_momentMode_le` · theorem

[Original, Zeile 42](../../eigen/riemann/replay/src/ThetaEndpoints.lean#L42). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem norm_momentMode_le (k n : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ‖momentMode k n y‖ ≤ ‖momentMode k n (1 / 2)‖ * Real.exp (-(Real.pi * y / 2))
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `norm_gaussianMoment_le` · theorem

[Original, Zeile 55](../../eigen/riemann/replay/src/ThetaEndpoints.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem norm_gaussianMoment_le (k : ℕ) {y : ℝ} (hy : 1 ≤ y) :
    ‖gaussianMoment k y‖ ≤ gaussianAnchorMass k * Real.exp (-(Real.pi * y / 2))
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `thetaSeries_norm_le_large` · theorem

[Original, Zeile 70](../../eigen/riemann/replay/src/ThetaEndpoints.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_norm_le_large (t : ℝ) (ht : 1 ≤ t) :
    ‖thetaSeries t‖ ≤ endpointConstant * t ^ 4 * Real.exp (-(Real.pi * t ^ 2 / 2))
```

Im Beweisskript sichtbar: `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `rw` (schreibt mit angegebenen Gleichheiten um); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `calc` (verkettet Gleichheiten oder Ungleichungen); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `ring` (normalisiert Polynomidentitäten).

### `thetaSeries_norm_le_small` · theorem

[Original, Zeile 98](../../eigen/riemann/replay/src/ThetaEndpoints.lean#L98). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_norm_le_small (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    ‖thetaSeries t‖ ≤ endpointConstant * t⁻¹ ^ 5 * Real.exp (-(Real.pi * t⁻¹ ^ 2 / 2))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
