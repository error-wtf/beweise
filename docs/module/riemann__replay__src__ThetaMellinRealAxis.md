# ThetaMellinRealAxis.lean

- Quelle: [eigen/riemann/replay/src/ThetaMellinRealAxis.lean](../../eigen/riemann/replay/src/ThetaMellinRealAxis.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaMellinRealAxis.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `cfc76260fd0f4a503debeefcf386fb0321130e1925bd9243c89e58f047981fe9`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaMellinHeight`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap`, `Mathlib.MeasureTheory.Measure.Lebesgue.Basic`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `ThetaMellinRealAxis`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 5 Theorem-Einträge | [`ThetaMellinRealAxis`](../../eigen/riemann/replay/src/ThetaMellinRealAxis.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaMellinRealAxis.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaMellinRealAxis.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`ThetaMellinRealAxis`](../../eigen/riemann/replay/src/ThetaMellinRealAxis.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaMellinRealAxis.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`ThetaMellinRealAxis`](../../eigen/riemann/replay/src/ThetaMellinRealAxis.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaMellinRealAxis.log) |

## Fachliche Einordnung

Faktorisiert reale Moden und überträgt deren Positivität auf die reelle Mellin-Achse. Beweist nicht dieselbe Positivität für komplexe Argumente mit beliebiger Höhe.

## Einzelaussagen

### `thetaMode_factor` · theorem

[Original, Zeile 23](../../eigen/riemann/replay/src/ThetaMellinRealAxis.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem thetaMode_factor (c t : ℝ) :
    thetaMode c t = ((c * t ^ 2 * (2 * (c * t ^ 2) - 3) * Real.exp (-(c * t ^ 2)) : ℝ) : ℂ)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `thetaSeries_re_pos_large` · theorem

[Original, Zeile 30](../../eigen/riemann/replay/src/ThetaMellinRealAxis.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem thetaSeries_re_pos_large (t : ℝ) (ht : 1 ≤ t) : 0 < (thetaSeries t).re
```

Im Beweisskript sichtbar: `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `thetaSeries_re_pos` · theorem

[Original, Zeile 59](../../eigen/riemann/replay/src/ThetaMellinRealAxis.lean#L59). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_re_pos (t : ℝ) (ht : 0 < t) : 0 < (thetaSeries t).re
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um).

### `thetaSeries_mellin_re_pos_ofReal` · theorem

[Original, Zeile 70](../../eigen/riemann/replay/src/ThetaMellinRealAxis.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellin_re_pos_ofReal (x : ℝ) : 0 < (mellin thetaSeries (x : ℂ)).re
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `rh_iff_theta_mellin_positive_im` · theorem

[Original, Zeile 94](../../eigen/riemann/replay/src/ThetaMellinRealAxis.lean#L94). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_theta_mellin_positive_im : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 < s.im → mellin thetaSeries s ≠ 0)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `by_cases` (führt eine Fallunterscheidung durch); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
