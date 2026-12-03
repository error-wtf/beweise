# JumpLog.lean

- Quelle: [eigen/riemann/replay/src/JumpLog.lean](../../eigen/riemann/replay/src/JumpLog.lean)
- Herkunft im Arbeitsbestand: `beweise/Master-V1.L18crv8C/JumpLog.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `0da58301e64871ff9ced7eba8479383dd6830d03ea7a20d4a6072cdba45401da`; Arbeitsstand (mtime, UTC): `2026-11-25T16:16:50+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `JumpTransport`, `Mathlib.Analysis.SpecialFunctions.Gamma.Digamma`, `Mathlib.NumberTheory.LSeries.Dirichlet`
- Namespace-Zeilen: `JumpLog`
- Kompilierungs- und Axiomstatus: [Replay](../REPRODUZIEREN.md); nur die exakte Quittung ist Evidenz.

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
