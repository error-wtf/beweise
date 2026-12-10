# E067A2Kinetic.lean

- Quelle: [eigen/ssz/Mathverify/E067A2Kinetic.lean](../../eigen/ssz/Mathverify/E067A2Kinetic.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/E067A2Kinetic.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `1f40195756999a7ffcb3548bcc98462e7fa3e677c29fc3697e13b16e3737177c`; Arbeitsstand (mtime, UTC): `2026-11-23T01:00:20+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 5 Theorem-Einträge | [`Mathverify.E067A2Kinetic`](../../projekte/mathverify/Mathverify/E067A2Kinetic.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_E067A2Kinetic.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_E067A2Kinetic.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 5 Theorem-Einträge | [`Mathverify.E067A2Kinetic`](../../projekte/mathverify/Mathverify/E067A2Kinetic.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.E067A2Kinetic.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.E067A2Kinetic.json) |

## Fachliche Einordnung

Die definierte kinetische Größe Z ist für F > 0 positiv. Der ausgewertete rationale Beispielwert ist eine exakte Instanz, keine globale Gültigkeitsaussage ohne die Vorzeichenhypothese.

## Einzelaussagen

### `Z_pos_of_pos` · theorem

[Original, Zeile 20](../../eigen/ssz/Mathverify/E067A2Kinetic.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Z_pos_of_pos (F : ℝ) (hF : 0 < F) : 0 < ZFactor F
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

### `Z_at_10024` · theorem

[Original, Zeile 31](../../eigen/ssz/Mathverify/E067A2Kinetic.lean#L31). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Z_at_10024 : ZFactor (10024 / 10000) = 1 / (10024 / 10000) + 3 / (2 * (10024 / 10000) ^ 2)
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

### `Z_pos_at_domain` · theorem

[Original, Zeile 34](../../eigen/ssz/Mathverify/E067A2Kinetic.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Z_pos_at_domain : 0 < ZFactor (10024 / 10000)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
