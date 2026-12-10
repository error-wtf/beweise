# ThetaMellinBand.lean

- Quelle: [eigen/riemann/replay/src/ThetaMellinBand.lean](../../eigen/riemann/replay/src/ThetaMellinBand.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaMellinBand.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `38efc1ed8c1732bfbe35fbf9bccd6c039be2c1b33afa25b72eb9965c973cf07e`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaMellinRealAxis`, `Mathlib.Topology.MetricSpace.Thickening`
- Namespace-Zeilen: `ThetaMellinBand`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`ThetaMellinBand`](../../eigen/riemann/replay/src/ThetaMellinBand.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaMellinBand.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaMellinBand.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`ThetaMellinBand`](../../eigen/riemann/replay/src/ThetaMellinBand.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaMellinBand.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`ThetaMellinBand`](../../eigen/riemann/replay/src/ThetaMellinBand.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaMellinBand.log) |

## Fachliche Einordnung

Isoliert ein positives Band mittels Abschätzung im linken Restbereich. Das Band ist nicht der ganze rechte Streifen; die Nichtverschwindungsprüfung außerhalb des Bands bleibt offen.

## Einzelaussagen

### `thetaSeries_mellin_exists_positive_band` · theorem

[Original, Zeile 20](../../eigen/riemann/replay/src/ThetaMellinBand.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellin_exists_positive_band : ∃ δ : ℝ, 0 < δ ∧
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → |s.im| ≤ δ →
      0 < (mellin thetaSeries s).re
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `exact` (übergibt einen expliziten Beweisterm); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rw` (schreibt mit angegebenen Gleichheiten um).

### `rh_iff_theta_mellin_above_band` · theorem

[Original, Zeile 45](../../eigen/riemann/replay/src/ThetaMellinBand.lean#L45). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_theta_mellin_above_band (δ : ℝ) (hδ : 0 < δ)
    (hBand : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → |s.im| ≤ δ →
      0 < (mellin thetaSeries s).re) :
    RiemannHypothesis ↔
      (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → δ < s.im → mellin thetaSeries s ≠ 0)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `by_cases` (führt eine Fallunterscheidung durch); `rwa` (schreibt um und benutzt eine passende Annahme); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
