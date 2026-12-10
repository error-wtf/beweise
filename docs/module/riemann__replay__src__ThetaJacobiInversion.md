# ThetaJacobiInversion.lean

- Quelle: [eigen/riemann/replay/src/ThetaJacobiInversion.lean](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaJacobiInversion.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `d47b50e5ead48e2f906eb64da11558f9822661ecc02a8d265938c9ed521c08eb`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaMellinExchange`, `Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable`, `Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.Positivity`
- Namespace-Zeilen: `ThetaJacobiInversion`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 9 Theorem-Einträge | [`ThetaJacobiInversion`](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaJacobiInversion.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaJacobiInversion.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`ThetaJacobiInversion`](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaJacobiInversion.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`ThetaJacobiInversion`](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaJacobiInversion.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `ThetaJacobiInversion.jacobiTheta_axis_eq_gaussian`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaJacobiInversion.jacobiTheta_axis_inv`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaJacobiInversion.logThetaDifferential_even`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaJacobiInversion.weightedLogTheta_even`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaJacobiInversion.weightedLogTheta_second_even`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Transportiert die Jacobi-Inversion auf der reellen Achse in logarithmische Variablen und hält Parität des gewichteten Terms und seiner Ableitungen auseinander.

## Einzelaussagen

### `jacobiTheta_axis_inv` · theorem

[Original, Zeile 25](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem jacobiTheta_axis_inv (t : ℝ) (ht : 0 < t) :
    jacobiTheta (I * (↑(t⁻¹) : ℂ) ^ 2) = (t : ℂ) * jacobiTheta (I * (↑t : ℂ) ^ 2)
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `calc` (verkettet Gleichheiten oder Ungleichungen); `ring` (normalisiert Polynomidentitäten); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

### `jacobiTheta_axis_eq_gaussian` · theorem

[Original, Zeile 53](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean#L53). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem jacobiTheta_axis_eq_gaussian (t : ℝ) (ht : 0 < t) :
    jacobiTheta (I * (↑t : ℂ) ^ 2) =
      1 + 2 * ∑' n : ℕ, gaussian (modeParameter n) t
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `calc` (verkettet Gleichheiten oder Ungleichungen); `ring` (normalisiert Polynomidentitäten).

### `weightedLogTheta_even` · theorem

[Original, Zeile 74](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean#L74). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weightedLogTheta_even (x : ℝ) : weightedLogTheta (-x) = weightedLogTheta x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `weightedLogTheta_second_even` · theorem

[Original, Zeile 85](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean#L85). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weightedLogTheta_second_even (x : ℝ) :
    iteratedDeriv 2 weightedLogTheta (-x) = iteratedDeriv 2 weightedLogTheta x
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `logThetaDifferential_even` · theorem

[Original, Zeile 92](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean#L92). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem logThetaDifferential_even (x : ℝ) :
    iteratedDeriv 2 weightedLogTheta (-x) - weightedLogTheta (-x) / 4 =
      iteratedDeriv 2 weightedLogTheta x - weightedLogTheta x / 4
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
