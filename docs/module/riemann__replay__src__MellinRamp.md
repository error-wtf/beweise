# MellinRamp.lean

- Quelle: [eigen/riemann/replay/src/MellinRamp.lean](../../eigen/riemann/replay/src/MellinRamp.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/MellinRamp.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `eae0b350c0eef38250c42ebc92f342b7224be8f5329abd051d8208c361ced0f5`; Arbeitsstand (mtime, UTC): `2026-12-02T08:46:55+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.SpecialFunctions.ImproperIntegrals`
- Namespace-Zeilen: `RHResearch`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 8 Theorem-Einträge | [`MellinRamp`](../../eigen/riemann/replay/src/MellinRamp.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__MellinRamp.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__MellinRamp.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 1 Axiomabfragen | [`MellinRamp`](../../eigen/riemann/replay/src/MellinRamp.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/MellinRamp.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 1 Axiomabfragen | [`MellinRamp`](../../eigen/riemann/replay/src/MellinRamp.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/MellinRamp.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.mellinRamp`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Für eine einzelne geglättete Rampe wird das gewichtete Integral auf ein elementares exponentielles Moment zurückgeführt. Die Konvergenzvoraussetzung liefert die nötige Abnahme des Integranden.

## Einzelaussagen

### `mellinRamp` · theorem

[Original, Zeile 9](../../eigen/riemann/replay/src/MellinRamp.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinRamp {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    let f
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `calc` (verkettet Gleichheiten oder Ungleichungen); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
