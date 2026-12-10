# ArithmeticFrequencyCore.lean

- Quelle: [eigen/riemann/replay/src/ArithmeticFrequencyCore.lean](../../eigen/riemann/replay/src/ArithmeticFrequencyCore.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/ArithmeticFrequencyCore.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `294dbd4f7a20b5b1e094713c94e8450bcd249c918e0dc8a5d96b61392bd641f0`; Arbeitsstand (mtime, UTC): `2026-12-02T13:44:38+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Algebra.Order.Chebyshev`, `Mathlib.Algebra.Order.BigOperators.Ring.Finset`, `Mathlib.Analysis.Normed.Group.Basic`
- Namespace-Zeilen: `RHResearch.ArithmeticFrequency`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`ArithmeticFrequencyCore`](../../eigen/riemann/replay/src/ArithmeticFrequencyCore.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ArithmeticFrequencyCore.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ArithmeticFrequencyCore.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`ArithmeticFrequencyCore`](../../eigen/riemann/replay/src/ArithmeticFrequencyCore.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ArithmeticFrequencyCore.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`ArithmeticFrequencyCore`](../../eigen/riemann/replay/src/ArithmeticFrequencyCore.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ArithmeticFrequencyCore.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.ArithmeticFrequency.levelEnvelope`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.ArithmeticFrequency.prefixBlockBound`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Endliche Blockungleichungen bündeln Beitragshüllen. Sie formalisieren nicht die arithmetischen Hypothesen über die echten hoch- oder niederfrequenten Koeffizienten.

## Einzelaussagen

### `levelEnvelope` · theorem

[Original, Zeile 11](../../eigen/riemann/replay/src/ArithmeticFrequencyCore.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem levelEnvelope {ι : Type*} (blocks : Finset ι) (c : ι → ℝ) (v : ι → ℝ)
    (H : ℝ) (h : ∀ i ∈ blocks, |c i| ≤ v i) (hH : ∑ i ∈ blocks, v i ≤ H) :
    ∑ i ∈ blocks, (c i)^2 ≤ H^2
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `prefixBlockBound` · theorem

[Original, Zeile 22](../../eigen/riemann/replay/src/ArithmeticFrequencyCore.lean#L22). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem prefixBlockBound {ι : Type*} (blocks : Finset ι) (w : ι → ℝ) (L : ℕ)
    (hL : blocks.card ≤ L) :
    (∑ i ∈ blocks, w i)^2 ≤ (L : ℝ) * ∑ i ∈ blocks, (w i)^2
```

Im Beweisskript sichtbar: `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
