# ExpectedFailureSemantics.lean

- Quelle: [eigen/ssz-verwandt/abnahme-und-negativtests/d777470ce32d/ExpectedFailureSemantics.lean](../../eigen/ssz-verwandt/abnahme-und-negativtests/d777470ce32d/ExpectedFailureSemantics.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/ExpectedFailureSemantics.lean`; Zuordnung: SSZ-Bezug: abnahme-und-negativtests.
- SHA-256: `d777470ce32de349312a98e707868b6b77fb3034ba32d97f2633d279229ff89f`; Arbeitsstand (mtime, UTC): `2026-11-25T03:35:27.221144+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Lean`
- Namespace-Zeilen: `Audit`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 10 Theorem-Einträge | [`ExpectedFailureSemantics`](../../eigen/ssz-verwandt/abnahme-und-negativtests/d777470ce32d/ExpectedFailureSemantics.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-AbnahmeNegativ__ExpectedFailureSemantics.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-AbnahmeNegativ__ExpectedFailureSemantics.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `unexpected_green_rejected` · theorem

[Original, Zeile 5](../../eigen/ssz-verwandt/abnahme-und-negativtests/d777470ce32d/ExpectedFailureSemantics.lean#L5). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem unexpected_green_rejected : matchOutcome true .green = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

### `unrelated_failure_rejected` · theorem

[Original, Zeile 6](../../eigen/ssz-verwandt/abnahme-und-negativtests/d777470ce32d/ExpectedFailureSemantics.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem unrelated_failure_rejected : matchOutcome true .otherFailure = false
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

### `expected_failure_accepted` · theorem

[Original, Zeile 7](../../eigen/ssz-verwandt/abnahme-und-negativtests/d777470ce32d/ExpectedFailureSemantics.lean#L7). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem expected_failure_accepted : matchOutcome true .designatedRed = true
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
