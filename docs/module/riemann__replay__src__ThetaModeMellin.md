# ThetaModeMellin.lean

- Quelle: [eigen/riemann/replay/src/ThetaModeMellin.lean](../../eigen/riemann/replay/src/ThetaModeMellin.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaModeMellin.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `1e3bd39eebbe4f74c2c6209339b5a838ced65fdb67fe1f8a1be8c20d8dd3d063`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.SpecialFunctions.Gamma.Deriv`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `ThetaModeMellin`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 22 Theorem-Einträge | [`ThetaModeMellin`](../../eigen/riemann/replay/src/ThetaModeMellin.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaModeMellin.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaModeMellin.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`ThetaModeMellin`](../../eigen/riemann/replay/src/ThetaModeMellin.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaModeMellin.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`ThetaModeMellin`](../../eigen/riemann/replay/src/ThetaModeMellin.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaModeMellin.log) |

## Fachliche Einordnung

Integriert die einzelne exponentielle/Gauß-Mode mittels Gamma-Ausdrücken; Skalierungen und Potenzen sind vor dem Übergang zur Summe festgelegt.

## Einzelaussagen

### `negExp_hasMellin` · theorem

[Original, Zeile 35](../../eigen/riemann/replay/src/ThetaModeMellin.lean#L35). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem negExp_hasMellin {s : ℂ} (hs : 0 < s.re) : HasMellin negExp s (Gamma s)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `rfl` (nutzt definitorische Gleichheit).

### `gaussian_hasMellin` · theorem

[Original, Zeile 41](../../eigen/riemann/replay/src/ThetaModeMellin.lean#L41). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem gaussian_hasMellin {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (gaussian c) s ((c : ℂ) ^ (-(s / 2)) * Gamma (s / 2) / 2)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `constructor` (zerlegt das Ziel über seine Konstruktoren); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `weightedGaussian_hasMellin` · theorem

[Original, Zeile 66](../../eigen/riemann/replay/src/ThetaModeMellin.lean#L66). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem weightedGaussian_hasMellin {c : ℝ} (hc : 0 < c) {s a : ℂ}
    (hs : 0 < (s + a).re) : HasMellin (weightedGaussian c a) s
      ((c : ℂ) ^ (-((s + a) / 2)) * Gamma ((s + a) / 2) / 2)
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `thetaMode_hasMellin` · theorem

[Original, Zeile 73](../../eigen/riemann/replay/src/ThetaModeMellin.lean#L73). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaMode_hasMellin {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (thetaMode c) s (s * (s - 1) / 4 * (c : ℂ) ^ (-(s / 2)) * Gamma (s / 2))
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
