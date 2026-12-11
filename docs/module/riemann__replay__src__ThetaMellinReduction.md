# ThetaMellinReduction.lean

- Quelle: [eigen/riemann/replay/src/ThetaMellinReduction.lean](../../eigen/riemann/replay/src/ThetaMellinReduction.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaMellinReduction.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `4b9f50418a65d7ba859f4c24196f88964046cf6a869871eb86617d6ab9d3b179`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `RiemannReduction`, `ThetaMellinXi`, `Mathlib.Tactic.NormNum`
- Namespace-Zeilen: `ThetaMellinReduction`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`ThetaMellinReduction`](../../eigen/riemann/replay/src/ThetaMellinReduction.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__ThetaMellinReduction.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__ThetaMellinReduction.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`ThetaMellinReduction`](../../eigen/riemann/replay/src/ThetaMellinReduction.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaMellinReduction.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`ThetaMellinReduction`](../../eigen/riemann/replay/src/ThetaMellinReduction.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaMellinReduction.log) |

## Fachliche Einordnung

Verwendet die explizite Verbindung zwischen Theta-Mellin und ζ, um die Nullstellenform zu wechseln. Eine Äquivalenz bewahrt offene Hypothesen.

## Einzelaussagen

### `thetaSeries_mellin_zero_iff_zeta` · theorem

[Original, Zeile 21](../../eigen/riemann/replay/src/ThetaMellinReduction.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellin_zero_iff_zeta (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellin thetaSeries s = 0 ↔ riemannZeta s = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `rh_iff_theta_mellin_nonvanishing` · theorem

[Original, Zeile 28](../../eigen/riemann/replay/src/ThetaMellinReduction.lean#L28). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_theta_mellin_nonvanishing : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → mellin thetaSeries s ≠ 0)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
