# ConditionalConsumer.lean

- Quelle: [eigen/riemann/replay/src/ConditionalConsumer.lean](../../eigen/riemann/replay/src/ConditionalConsumer.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/ConditionalConsumer.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `712cca85bad06728bd127bd51b37d2cefa91c5226fd3059546a2936ce7b1103d`; Arbeitsstand (mtime, UTC): `2026-12-02T09:02:01+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `LogPole`, `TraceCriterion`, `JumpLog`
- Namespace-Zeilen: `RHResearch`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 12 Theorem-Einträge | [`ConditionalConsumer`](../../eigen/riemann/replay/src/ConditionalConsumer.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ConditionalConsumer.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ConditionalConsumer.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`ConditionalConsumer`](../../eigen/riemann/replay/src/ConditionalConsumer.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ConditionalConsumer.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`ConditionalConsumer`](../../eigen/riemann/replay/src/ConditionalConsumer.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ConditionalConsumer.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.rhOfRightLocalFloor`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.rightLocalFloorOfRH`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.rightLocalFloor_iff_RH`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Das lokale Mindestniveau von Re(J′/J) neben hypothetischen Nullstellen ist genau der tragende offene Input. Die Vorwärtsrichtung kombiniert das Pollemma mit dem Jump-Kriterium; die Rückwärtsrichtung benutzt die Nichtverschwindung und Stetigkeit. Beweist eine Äquivalenz, nicht eine Seite bedingungslos.

## Einzelaussagen

### `rhOfRightLocalFloor` · theorem

[Original, Zeile 16](../../eigen/riemann/replay/src/ConditionalConsumer.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rhOfRightLocalFloor (H : RightLocalFloor) : RiemannHypothesis
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `rightLocalFloorOfRH` · theorem

[Original, Zeile 38](../../eigen/riemann/replay/src/ConditionalConsumer.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rightLocalFloorOfRH (h : RiemannHypothesis) : RightLocalFloor
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `exact` (übergibt einen expliziten Beweisterm); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter).

### `rightLocalFloor_iff_RH` · theorem

[Original, Zeile 60](../../eigen/riemann/replay/src/ConditionalConsumer.lean#L60). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rightLocalFloor_iff_RH : RightLocalFloor ↔ RiemannHypothesis
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
