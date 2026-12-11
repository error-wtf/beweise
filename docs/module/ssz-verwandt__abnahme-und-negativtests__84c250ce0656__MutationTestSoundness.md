# MutationTestSoundness.lean

- Quelle: [eigen/ssz-verwandt/abnahme-und-negativtests/84c250ce0656/MutationTestSoundness.lean](../../eigen/ssz-verwandt/abnahme-und-negativtests/84c250ce0656/MutationTestSoundness.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/MutationTestSoundness.lean`; Zuordnung: SSZ-Bezug: abnahme-und-negativtests.
- SHA-256: `84c250ce0656c90cae9e753c260eaba55812dda3cd9996e774fb302cf3cbea04`; Arbeitsstand (mtime, UTC): `2026-11-25T03:33:52.512696+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Lean`
- Namespace-Zeilen: `Audit`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`MutationTestSoundness`](../../eigen/ssz-verwandt/abnahme-und-negativtests/84c250ce0656/MutationTestSoundness.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-AbnahmeNegativ__MutationTestSoundness.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-AbnahmeNegativ__MutationTestSoundness.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `detection_has_witness` · theorem

[Original, Zeile 4](../../eigen/ssz-verwandt/abnahme-und-negativtests/84c250ce0656/MutationTestSoundness.lean#L4). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem detection_has_witness {α : Type} (f m : α → Bool) (xs : List α) (h : detects f m xs = true) : ∃ x ∈ xs, f x ≠ m x
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
