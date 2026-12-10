# ThetaMellinHeight.lean

- Quelle: [eigen/riemann/replay/src/ThetaMellinHeight.lean](../../eigen/riemann/replay/src/ThetaMellinHeight.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaMellinHeight.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `745bf2206659ae9572619c531151d1c064c7df282bf5d0c8e0ceb54a34eb9a20`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaMellinReduction`, `Mathlib.Analysis.SpecialFunctions.Pow.Complex`, `Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap`
- Namespace-Zeilen: `ThetaMellinHeight`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`ThetaMellinHeight`](../../eigen/riemann/replay/src/ThetaMellinHeight.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaMellinHeight.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaMellinHeight.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`ThetaMellinHeight`](../../eigen/riemann/replay/src/ThetaMellinHeight.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaMellinHeight.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`ThetaMellinHeight`](../../eigen/riemann/replay/src/ThetaMellinHeight.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaMellinHeight.log) |

## Fachliche Einordnung

Konjugationssymmetrie erlaubt die Reduktion der Höhe auf die nichtnegative Hälfte. Das spätere Abtrennen der Höhe null ist ein separater Reellachsenschritt.

## Einzelaussagen

### `thetaSeries_conj` · theorem

[Original, Zeile 21](../../eigen/riemann/replay/src/ThetaMellinHeight.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_conj (t : ℝ) : conj (thetaSeries t) = thetaSeries t
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `thetaSeries_mellin_conj` · theorem

[Original, Zeile 29](../../eigen/riemann/replay/src/ThetaMellinHeight.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellin_conj (s : ℂ) :
    mellin thetaSeries (conj s) = conj (mellin thetaSeries s)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `rh_iff_theta_mellin_nonnegative_im` · theorem

[Original, Zeile 44](../../eigen/riemann/replay/src/ThetaMellinHeight.lean#L44). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_theta_mellin_nonnegative_im : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im → mellin thetaSeries s ≠ 0)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `by_cases` (führt eine Fallunterscheidung durch); `exact` (übergibt einen expliziten Beweisterm); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms).

### `rh_iff_theta_mellin_height_split` · theorem

[Original, Zeile 62](../../eigen/riemann/replay/src/ThetaMellinHeight.lean#L62). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_theta_mellin_height_split (T : ℝ) (hT : 0 ≤ T) : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im → s.im ≤ T →
      mellin thetaSeries s ≠ 0) ∧
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → T < s.im → mellin thetaSeries s ≠ 0)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `by_cases` (führt eine Fallunterscheidung durch).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
