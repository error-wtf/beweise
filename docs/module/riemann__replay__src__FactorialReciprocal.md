# FactorialReciprocal.lean

- Quelle: [eigen/riemann/replay/src/FactorialReciprocal.lean](../../eigen/riemann/replay/src/FactorialReciprocal.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/FactorialReciprocal.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `c9195042ee4f5c0c2b2684ced329c95aff9c676e369698785f5e3eb38ebf21e3`; Arbeitsstand (mtime, UTC): `2026-12-02T12:05:35+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `LaguerrePringsheimBridge`, `RiemannReduction`
- Namespace-Zeilen: `RHResearch.FactorialKernel`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 19 Theorem-Einträge | [`FactorialReciprocal`](../../eigen/riemann/replay/src/FactorialReciprocal.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__FactorialReciprocal.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__FactorialReciprocal.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 8 Axiomabfragen | [`FactorialReciprocal`](../../eigen/riemann/replay/src/FactorialReciprocal.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/FactorialReciprocal.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 8 Axiomabfragen | [`FactorialReciprocal`](../../eigen/riemann/replay/src/FactorialReciprocal.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/FactorialReciprocal.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.FactorialKernel.diskFunction_analytic`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.regularized_analytic`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.regularized_eq`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.regularized_one`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.regularized_zero_iff`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.rh_iff_analytic_disk_reciprocal`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.rh_iff_disk_nonvanishing`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.xi_product`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Die Regularisierung gestaltet den Zähler so um, dass Pol- und Nullstellenstellen unterschieden werden. Die Diskabbildung transportiert die Nichtverschwindungsfrage; die Äquivalenz zum analytischen Kehrwert liefert noch keine entsprechende uniforme Schranke.

## Einzelaussagen

### `regularized_eq` · theorem

[Original, Zeile 16](../../eigen/riemann/replay/src/FactorialReciprocal.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem regularized_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    regularized s = (s-1) * riemannZeta s / s^2
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `regularized_analytic` · theorem

[Original, Zeile 26](../../eigen/riemann/replay/src/FactorialReciprocal.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem regularized_analytic {s : ℂ} (h0 : s ≠ 0) : AnalyticAt ℂ regularized s
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `regularized_zero_iff` · theorem

[Original, Zeile 32](../../eigen/riemann/replay/src/FactorialReciprocal.lean#L32). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem regularized_zero_iff {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    regularized s = 0 ↔ riemannZeta s = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `xi_product` · theorem

[Original, Zeile 37](../../eigen/riemann/replay/src/FactorialReciprocal.lean#L37). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem xi_product {s : ℂ} (hs : 0 < s.re) :
    JumpTransfer.J s = s^3 / 4 * Gammaℝ s * regularized s
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `one_sub_ne_zero_of_norm` · theorem

[Original, Zeile 46](../../eigen/riemann/replay/src/FactorialReciprocal.lean#L46). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem one_sub_ne_zero_of_norm {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `diskFunction_analytic` · theorem

[Original, Zeile 51](../../eigen/riemann/replay/src/FactorialReciprocal.lean#L51). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem diskFunction_analytic {w : ℂ} (hw : ‖w‖ < 1) : AnalyticAt ℂ diskFunction w
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

### `rh_iff_disk_nonvanishing` · theorem

[Original, Zeile 63](../../eigen/riemann/replay/src/FactorialReciprocal.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_disk_nonvanishing : RiemannHypothesis ↔ ∀ w : ℂ, ‖w‖ < 1 → diskFunction w ≠ 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `by_cases` (führt eine Fallunterscheidung durch); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

### `rh_iff_analytic_disk_reciprocal` · theorem

[Original, Zeile 84](../../eigen/riemann/replay/src/FactorialReciprocal.lean#L84). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_analytic_disk_reciprocal : RiemannHypothesis ↔
    ∃ D : ℂ → ℂ, AnalyticOnNhd ℂ D (Metric.ball 0 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, diskFunction w * D w = 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
