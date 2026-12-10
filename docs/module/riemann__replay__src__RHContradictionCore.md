# RHContradictionCore.lean

- Quelle: [eigen/riemann/replay/src/RHContradictionCore.lean](../../eigen/riemann/replay/src/RHContradictionCore.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/RHContradictionCore.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `0749b678a4691d764ab98df99d211d5ac56a15fdf9ea43f9763e833eb5bcce73`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`, `GreenOrientation`
- Namespace-Zeilen: `RHContradictionCore`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`RHContradictionCore`](../../eigen/riemann/replay/src/RHContradictionCore.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__RHContradictionCore.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__RHContradictionCore.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`RHContradictionCore`](../../eigen/riemann/replay/src/RHContradictionCore.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/RHContradictionCore.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`RHContradictionCore`](../../eigen/riemann/replay/src/RHContradictionCore.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/RHContradictionCore.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHContradictionCore.matched_positive_outward`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHContradictionCore.monotonicity_alone_insufficient`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Besitzt eine bewusste Gegenkontrolle: Aus positiver Auswärts-Orientierung bzw. Monotonie allein kommt kein Widerspruch. Das ist keine Aussage gegen ein stärkeres Argument mit zusätzlichen Voraussetzungen.

## Einzelaussagen

### `matched_positive_outward` · theorem

[Original, Zeile 10](../../eigen/riemann/replay/src/RHContradictionCore.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem matched_positive_outward {ML MR EL ER : ℝ → ℝ} {l r : ℝ}
    (hl : ∀ x ≥ 0, EL x = ML x - ML 0) (hr : ∀ x ≥ 0, ER x = MR x - MR 0)
    (hL : Tendsto ML atTop (𝓝 0)) (hR : Tendsto MR atTop (𝓝 0))
    (hEl : Tendsto EL atTop (𝓝 l)) (hEr : Tendsto ER atTop (𝓝 r))
    (hseam : ML 0 = MR 0) (hpos : 0 < r) : l = r ∧ 0 < l+r
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `monotonicity_alone_insufficient` · theorem

[Original, Zeile 18](../../eigen/riemann/replay/src/RHContradictionCore.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem monotonicity_alone_insufficient : ∃ M : ℝ → ℝ,
    StrictMonoOn M (Ici 0) ∧ Tendsto M atTop (𝓝 0) ∧ M 0 = -1
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
