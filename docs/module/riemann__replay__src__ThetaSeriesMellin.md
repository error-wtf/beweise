# ThetaSeriesMellin.lean

- Quelle: [eigen/riemann/replay/src/ThetaSeriesMellin.lean](../../eigen/riemann/replay/src/ThetaSeriesMellin.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaSeriesMellin.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `7a2e22130ab97bfb9e105ef2ebba9fc11613807ab24f700fe76051189f21547f`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.PSeries`, `Mathlib.Analysis.Normed.Module.FiniteDimension`, `Mathlib.Analysis.MellinTransform`, `Mathlib.Analysis.SpecialFunctions.Gamma.Basic`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`, `ThetaModeMellin`
- Namespace-Zeilen: `ThetaSeriesMellin`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 5 Theorem-Einträge | [`ThetaSeriesMellin`](../../eigen/riemann/replay/src/ThetaSeriesMellin.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaSeriesMellin.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaSeriesMellin.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`ThetaSeriesMellin`](../../eigen/riemann/replay/src/ThetaSeriesMellin.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaSeriesMellin.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`ThetaSeriesMellin`](../../eigen/riemann/replay/src/ThetaSeriesMellin.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaSeriesMellin.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `ThetaSeriesMellin.hasMellin_thetaModeMellinValue`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaSeriesMellin.thetaModeMellinValue_series_summable`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Bindet Reihenwerte und die Mellin-Formel der einzelnen Moden. Die Summierbarkeit ist die Voraussetzung, die die spätere Identifikation mit ζ organisatorisch und logisch trägt.

## Einzelaussagen

### `hasMellin_thetaModeMellinValue` · theorem

[Original, Zeile 39](../../eigen/riemann/replay/src/ThetaSeriesMellin.lean#L39). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hasMellin_thetaModeMellinValue {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (thetaMode c) s (thetaModeMellinValue s c)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `thetaModeMellinValue_series_summable` · theorem

[Original, Zeile 46](../../eigen/riemann/replay/src/ThetaSeriesMellin.lean#L46). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaModeMellinValue_series_summable (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => thetaModeMellinValue s (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2)))
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
