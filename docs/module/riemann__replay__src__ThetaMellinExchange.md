# ThetaMellinExchange.lean

- Quelle: [eigen/riemann/replay/src/ThetaMellinExchange.lean](../../eigen/riemann/replay/src/ThetaMellinExchange.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaMellinExchange.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `db8e274caab7ac3f9e8862836c864a1435770152d2804da19d2eac0fc151d17a`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaZetaMellin`, `Mathlib.MeasureTheory.Integral.DominatedConvergence`, `Mathlib.MeasureTheory.Integral.IntegralEqImproper`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `ThetaMellinExchange`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 12 Theorem-Einträge | [`ThetaMellinExchange`](../../eigen/riemann/replay/src/ThetaMellinExchange.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__ThetaMellinExchange.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__ThetaMellinExchange.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`ThetaMellinExchange`](../../eigen/riemann/replay/src/ThetaMellinExchange.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaMellinExchange.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`ThetaMellinExchange`](../../eigen/riemann/replay/src/ThetaMellinExchange.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaMellinExchange.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `ThetaMellinExchange.thetaMode_absoluteMoment_scale`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaMellinExchange.thetaMode_absoluteMoments_summable`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaMellinExchange.thetaSeries_hasMellin`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaMellinExchange.thetaSeries_hasMellin_two`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Berechnet Einzelmodenmomente nach Skalierung und benutzt absolute Summierbarkeit für den Reihen-/Integralwechsel. Der Übergang ist ein analytischer, kein rein formaler Austausch.

## Einzelaussagen

### `thetaMode_scale` · theorem

[Original, Zeile 36](../../eigen/riemann/replay/src/ThetaMellinExchange.lean#L36). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem thetaMode_scale (c b t : ℝ) :
    thetaMode (c * b ^ 2) t = thetaMode c (b * t)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `thetaMode_absoluteMoment_scale` · theorem

[Original, Zeile 47](../../eigen/riemann/replay/src/ThetaMellinExchange.lean#L47). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaMode_absoluteMoment_scale (s : ℂ) (c : ℝ) {b : ℝ} (hb : 0 < b) :
    thetaModeAbsoluteMoment s (c * b ^ 2) = b ^ (-s.re) * thetaModeAbsoluteMoment s c
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `thetaMode_absoluteMoments_summable` · theorem

[Original, Zeile 70](../../eigen/riemann/replay/src/ThetaMellinExchange.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaMode_absoluteMoments_summable (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => thetaModeAbsoluteMoment s (modeParameter n))
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `thetaSeries_hasMellin` · theorem

[Original, Zeile 79](../../eigen/riemann/replay/src/ThetaMellinExchange.lean#L79). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_hasMellin (s : ℂ) (hs : 1 < s.re) :
    HasMellin thetaSeries s
      (s * (s - 1) / 4 * (Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2) * riemannZeta s)
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `constructor` (zerlegt das Ziel über seine Konstruktoren); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms).

### `thetaSeries_hasMellin_two` · theorem

[Original, Zeile 110](../../eigen/riemann/replay/src/ThetaMellinExchange.lean#L110). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_hasMellin_two : HasMellin thetaSeries (2 : ℂ) ((Real.pi : ℂ) / 12)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
