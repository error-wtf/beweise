# JumpLog.lean

- Quelle: [eigen/riemann/replay/src/JumpLog.lean](../../eigen/riemann/replay/src/JumpLog.lean)
- Herkunft im Arbeitsbestand: `beweise/Master-V1.L18crv8C/JumpLog.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `0da58301e64871ff9ced7eba8479383dd6830d03ea7a20d4a6072cdba45401da`; Arbeitsstand (mtime, UTC): `2026-11-25T16:16:50+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `JumpTransport`, `Mathlib.Analysis.SpecialFunctions.Gamma.Digamma`, `Mathlib.NumberTheory.LSeries.Dirichlet`
- Namespace-Zeilen: `JumpLog`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 1 Theorem-Einträge | [`JumpLog`](../../eigen/riemann/replay/src/JumpLog.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__JumpLog.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__JumpLog.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 1 Axiomabfragen | [`JumpLog`](../../eigen/riemann/replay/src/JumpLog.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/JumpLog.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 1 Axiomabfragen | [`JumpLog`](../../eigen/riemann/replay/src/JumpLog.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/JumpLog.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `JumpLog.expanded`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Ordnet logarithmische Ableitung und die Korrekturterme derselben expliziten Normalisierung zu. Nenner und Nichtnullbedingungen im Satz sind wesentlich; außerhalb der angegebenen Domäne gilt daraus nichts automatisch.

## Einzelaussagen

### `expanded` · theorem

[Original, Zeile 9](../../eigen/riemann/replay/src/JumpLog.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem expanded {s : ℂ} (hs : 1 < s.re) : J s ≠ 0 ∧ LSeriesSummable Λc s ∧
    deriv J s / J s = 1/s + 1/(s-1) - (Real.log Real.pi : ℂ)/2 + digamma (s/2)/2 - LSeries Λc s
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
