# RiemannChallengeAdapter.lean

- Quelle: [eigen/riemann/replay/src/RiemannChallengeAdapter.lean](../../eigen/riemann/replay/src/RiemannChallengeAdapter.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/RiemannChallengeAdapter.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `96d669f6b2ae8df90946059811d9381bb2fd4d0e819053146c0ef0c87fc51644`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `RiemannChallenge`, `ThetaMellinExplicitBand`
- Namespace-Zeilen: `RiemannChallengeAdapter`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`RiemannChallengeAdapter`](../../eigen/riemann/replay/src/RiemannChallengeAdapter.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__RiemannChallengeAdapter.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__RiemannChallengeAdapter.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`RiemannChallengeAdapter`](../../eigen/riemann/replay/src/RiemannChallengeAdapter.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/RiemannChallengeAdapter.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`RiemannChallengeAdapter`](../../eigen/riemann/replay/src/RiemannChallengeAdapter.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/RiemannChallengeAdapter.log) |

## Fachliche Einordnung

Beweist zunächst Gleichheit der Funktionen, nicht nur dieselben Nullstellen. Transportiert dann die festgelegte Aussage über die Gleichheit, ohne die Nichtverschwindungsseite selbst zu liefern.

## Einzelaussagen

### `literal_mellin_eq_halfXi` · theorem

[Original, Zeile 15](../../eigen/riemann/replay/src/RiemannChallengeAdapter.lean#L15). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem literal_mellin_eq_halfXi : mellin thetaSeries = halfXi
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `rh_iff_halfXi_above_one_fifth` · theorem

[Original, Zeile 19](../../eigen/riemann/replay/src/RiemannChallengeAdapter.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_halfXi_above_one_fifth : Statement
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
