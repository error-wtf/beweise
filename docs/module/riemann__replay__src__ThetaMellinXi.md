# ThetaMellinXi.lean

- Quelle: [eigen/riemann/replay/src/ThetaMellinXi.lean](../../eigen/riemann/replay/src/ThetaMellinXi.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaMellinXi.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `384f9ec43b0a08895e20a6c79a43f670391eda8df9e80684f84ca1b5e6f58592`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaMellinConvergence`, `ThetaXiContinuation`
- Namespace-Zeilen: `ThetaMellinXi`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`ThetaMellinXi`](../../eigen/riemann/replay/src/ThetaMellinXi.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__ThetaMellinXi.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__ThetaMellinXi.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`ThetaMellinXi`](../../eigen/riemann/replay/src/ThetaMellinXi.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaMellinXi.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`ThetaMellinXi`](../../eigen/riemann/replay/src/ThetaMellinXi.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaMellinXi.log) |

## Fachliche Einordnung

Verknüpft das Integral mit der ganzen Fortsetzung und klärt die auf der neuen Domäne zulässige Gleichheit. Ganze Fortsetzbarkeit allein schließt keine Nullstellen aus.

## Einzelaussagen

### `thetaSeries_mellin_entire` · theorem

[Original, Zeile 20](../../eigen/riemann/replay/src/ThetaMellinXi.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellin_entire : Differentiable ℂ (mellin thetaSeries)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

### `thetaSeries_mellin_eq_extension` · theorem

[Original, Zeile 28](../../eigen/riemann/replay/src/ThetaMellinXi.lean#L28). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellin_eq_extension : mellin thetaSeries = mellinExtension
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `rfl` (nutzt definitorische Gleichheit).

### `thetaSeries_hasMellin_all` · theorem

[Original, Zeile 35](../../eigen/riemann/replay/src/ThetaMellinXi.lean#L35). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_hasMellin_all (s : ℂ) : HasMellin thetaSeries s (mellinExtension s)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
