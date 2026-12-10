# RindlerFrequencyCounterexample.lean

- Quelle: [eigen/ssz-verwandt/uhren-frequenz/d1f4a3907a7b/RindlerFrequencyCounterexample.lean](../../eigen/ssz-verwandt/uhren-frequenz/d1f4a3907a7b/RindlerFrequencyCounterexample.lean)
- Herkunft im Arbeitsbestand: `physics/math-revision.TiPD2jlh/freq/RindlerFrequencyCounterexample.lean`; Zuordnung: SSZ-Bezug: uhren-frequenz.
- SHA-256: `d1f4a3907a7b131169482a4cf25e9c22756b8e47f610df5e30ef17ea5ac81300`; Arbeitsstand (mtime, UTC): `2026-11-24T13:38:04.079644+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `RindlerFrequencyCounterexample`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`RindlerFrequencyCounterexample`](../../eigen/ssz-verwandt/uhren-frequenz/d1f4a3907a7b/RindlerFrequencyCounterexample.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Verwandt__RindlerFrequencyCounterexample.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Verwandt__RindlerFrequencyCounterexample.json) |
| SSZ-verwandter Quellreplay | `SSZ_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`RindlerFrequencyCounterexample`](../../eigen/ssz-verwandt/uhren-frequenz/d1f4a3907a7b/RindlerFrequencyCounterexample.lean) | [Quittung](../../evidence/ssz-verwandt/receipt.json) · [Rohlog](../../evidence/ssz-verwandt/RindlerFrequencyCounterexample.log) |

Benannte transitive Axiome im Replay der SSZ-verwandten Quellen (kein Ersatz für die Signaturprüfung):

- `RindlerFrequencyCounterexample.minkowski_pullback_coefficients`: `propext`, `Classical.choice`, `Quot.sound`.
- `RindlerFrequencyCounterexample.redshift_nontrivial`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Algebraische Pullback- und Rotverschiebungs-Gegenkontrolle: Eine nichttriviale Frequenzrelation verlangt keine gekrümmte Raumzeit. Das Modul formalisiert nicht den gesamten Tensor-Audit.

## Einzelaussagen

### `minkowski_pullback_coefficients` · theorem

[Original, Zeile 9](../../eigen/ssz-verwandt/uhren-frequenz/d1f4a3907a7b/RindlerFrequencyCounterexample.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem minkowski_pullback_coefficients (u c N dt dx : ℝ) :
    -(c*N*Real.cosh u*dt + Real.sinh u*dx)^2 +
      (c*N*Real.sinh u*dt + Real.cosh u*dx)^2 = -(c*N)^2*dt^2+dx^2
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `redshift_nontrivial` · theorem

[Original, Zeile 14](../../eigen/ssz-verwandt/uhren-frequenz/d1f4a3907a7b/RindlerFrequencyCounterexample.lean#L14). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem redshift_nontrivial (a c x y : ℝ) (ha : 0 < a) (hc : 0 < c)
    (hx : 0 < lapse a c x) (hxy : x < y) :
    0 < lapse a c x / lapse a c y ∧ lapse a c x / lapse a c y < 1
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
