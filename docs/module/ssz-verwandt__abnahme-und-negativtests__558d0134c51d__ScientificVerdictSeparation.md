# ScientificVerdictSeparation.lean

- Quelle: [eigen/ssz-verwandt/abnahme-und-negativtests/558d0134c51d/ScientificVerdictSeparation.lean](../../eigen/ssz-verwandt/abnahme-und-negativtests/558d0134c51d/ScientificVerdictSeparation.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/ScientificVerdictSeparation.lean`; Zuordnung: SSZ-Bezug: abnahme-und-negativtests.
- SHA-256: `558d0134c51d5d109bf040fbd38e0da5b2e5a39cdad1753836f2efca062e4a1b`; Arbeitsstand (mtime, UTC): `2026-11-25T03:35:27.226699+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ExpectedFailureSemantics`
- Namespace-Zeilen: `Audit`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 10 Theorem-Einträge | [`ScientificVerdictSeparation`](../../eigen/ssz-verwandt/abnahme-und-negativtests/558d0134c51d/ScientificVerdictSeparation.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-AbnahmeNegativ__ScientificVerdictSeparation.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-AbnahmeNegativ__ScientificVerdictSeparation.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `successful_refutation` · theorem

[Original, Zeile 10](../../eigen/ssz-verwandt/abnahme-und-negativtests/558d0134c51d/ScientificVerdictSeparation.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem successful_refutation : ∃ v : Verdict, replay v = true ∧ v.theoremState = .refuted
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
