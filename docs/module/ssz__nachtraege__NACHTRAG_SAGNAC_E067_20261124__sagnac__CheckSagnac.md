# CheckSagnac.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/CheckSagnac.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/CheckSagnac.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/sagnac/CheckSagnac.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `7d2b99535266259b4947cab0f678e58e2483d80f7823b78d83531bea55526622`; Arbeitsstand (mtime, UTC): `2026-11-24T05:50:09+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Sagnac_Emitter_Receiver_Kinematics`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckSagnac`](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/CheckSagnac.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragSagnac__CheckSagnac.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragSagnac__CheckSagnac.json) |

## Fachliche Einordnung

Importiert das Kinematikmodul zur expliziten Untersuchung seiner endlichen Aussagen. Keine neue Modellannahme und kein eigener Messnachweis.

## Einzelaussagen

### `<anonym:6>` · example

[Original, Zeile 6](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/CheckSagnac.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : FirstReturn 12 (5 - 3) 6 ∧ FirstReturn 12 (5 + 3) (3 / 2)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

### `<anonym:11>` · example

[Original, Zeile 11](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/CheckSagnac.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (6 : ℝ) - 3 / 2 = 2 * 12 * 3 / (5^2 - 3^2)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:13>` · example

[Original, Zeile 13](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/CheckSagnac.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : detectorFactor 5 3 * ((6 : ℝ) - 3 / 2) = 18 / 5
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
