# SSZCanonicalModel.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/SSZCanonicalModel.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `117ae9cd8523689747d029fa7b9d3ef0930b8f21ba2eb748eba1725a6a9d703b`; Arbeitsstand (mtime, UTC): `2026-11-24T12:25:03.741070+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `HermiteBridgeExact`
- Namespace-Zeilen: `SSZCanonicalModel`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 14 Theorem-Einträge | [`SSZCanonicalModel`](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Portal__SSZCanonicalModel.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Portal__SSZCanonicalModel.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`SSZCanonicalModel`](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/SSZCanonicalModel.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `SSZCanonicalModel.branch_exhaustive`: `propext`, `Classical.choice`, `Quot.sound`.
- `SSZCanonicalModel.only_bridge`: `propext`, `Classical.choice`, `Quot.sound`.
- `SSZCanonicalModel.strong_factor_ge_one`: `propext`, `Classical.choice`, `Quot.sound`.
- `SSZCanonicalModel.strong_impact_derivative`: `propext`, `Classical.choice`, `Quot.sound`.
- `SSZCanonicalModel.strong_positive`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Definiert die drei kanonischen Profilzweige und ihre Fallgrenzen. Die im Modul bewiesene Zweigabdeckung und Strong-Positivität tragen keine globale dynamische Herleitung.

## Einzelaussagen

### `branch_exhaustive` · theorem

[Original, Zeile 23](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem branch_exhaustive (x : ℝ) : x < x0 ∨ (x0 ≤ x ∧ x ≤ x1) ∨ x1 < x
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `exact` (übergibt einen expliziten Beweisterm).

### `strong_positive` · theorem

[Original, Zeile 30](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem strong_positive {x : ℝ} (hx : 0 < x) : 0 < strong x
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `strong_factor_ge_one` · theorem

[Original, Zeile 36](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean#L36). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem strong_factor_ge_one (y : ℝ) : 1 ≤ 2-(1+y)*Real.exp (-y)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `strong_impact_derivative` · theorem

[Original, Zeile 41](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean#L41). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem strong_impact_derivative {x : ℝ} (hx : 0 < x) :
    HasDerivAt strongImpact (2-(1+phi/x)*Real.exp (-phi/x)) x
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `only_bridge` · theorem

[Original, Zeile 52](../../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean#L52). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem only_bridge {x : ℝ} (hx : 0 < x) (hstat : deriv impact x = 0) : x0 ≤ x ∧ x ≤ x1
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
