# GoalTest.lean

- Quelle: [eigen/methodik/math-verify/Mathverify/GoalTest.lean](../../eigen/methodik/math-verify/Mathverify/GoalTest.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/GoalTest.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `126570b6297ca55593a83749ed8bc143b3836ee919eb4ddc64df2fa172ee41dc`; Arbeitsstand (mtime, UTC): `2026-11-26T06:03:56+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: keine expliziten Treffer; Lean kann implizit `Init` laden.
- Namespace-Zeilen: keine expliziten Treffer.
- Historischer oder separater Arbeitsstand; ein namensgleicher Replay aus einem anderen Verzeichnis bestätigt diese Fassung nicht.

## Fachliche Einordnung

Testdatei mit absichtlich unvollständiger `sorry`-Kontrolle. Nicht in die Menge der verifizierten Forschungstheoreme aufnehmen.

## Einzelaussagen

### `<anonym:1>` · example

[Original, Zeile 1](../../eigen/methodik/math-verify/Mathverify/GoalTest.lean#L1). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (n m : Nat) : n + m = m + n
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `huir_add_comm_test` · theorem

[Original, Zeile 4](../../eigen/methodik/math-verify/Mathverify/GoalTest.lean#L4). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem huir_add_comm_test (n m : Nat) : n + m = m + n
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `huir_sorry_test` · theorem

[Original, Zeile 6](../../eigen/methodik/math-verify/Mathverify/GoalTest.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem huir_sorry_test : 1 = 2
```

Das Skript enthält einen möglichen offenen Schritt oder eine Negativkontrolle; nicht als abgeschlossener Beweis werten.
Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
