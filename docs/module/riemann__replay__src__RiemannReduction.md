# RiemannReduction.lean

- Quelle: [eigen/riemann/replay/src/RiemannReduction.lean](../../eigen/riemann/replay/src/RiemannReduction.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/RiemannReduction.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `b80d09c21cb980940e6a47e602c76006a1f853d057fe5b2af57645f5cc772883`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.NumberTheory.LSeries.Nonvanishing`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `RiemannReduction`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`RiemannReduction`](../../eigen/riemann/replay/src/RiemannReduction.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__RiemannReduction.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__RiemannReduction.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`RiemannReduction`](../../eigen/riemann/replay/src/RiemannReduction.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/RiemannReduction.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`RiemannReduction`](../../eigen/riemann/replay/src/RiemannReduction.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/RiemannReduction.log) |

## Fachliche Einordnung

Transportiert zwischen der kritischen Linie und rechter Streifen-Nichtverschwindung; zeigt getrennt, warum der verwendete Gammafaktor nicht null ist. Rand- und Polfälle bleiben in der formalen Aussage sichtbar.

## Einzelaussagen

### `gammaReal_ne_zero` · theorem

[Original, Zeile 21](../../eigen/riemann/replay/src/RiemannReduction.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem gammaReal_ne_zero {s : ℂ} (hs0 : s ≠ 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) : Gammaℝ s ≠ 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `rh_iff_right_strip_nonvanishing` · theorem

[Original, Zeile 35](../../eigen/riemann/replay/src/RiemannReduction.lean#L35). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_right_strip_nonvanishing : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → riemannZeta s ≠ 0)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rfl` (nutzt definitorische Gleichheit); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm); `by_cases` (führt eine Fallunterscheidung durch); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
