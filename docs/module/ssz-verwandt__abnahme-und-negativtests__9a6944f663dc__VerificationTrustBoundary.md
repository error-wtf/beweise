# VerificationTrustBoundary.lean

- Quelle: [eigen/ssz-verwandt/abnahme-und-negativtests/9a6944f663dc/VerificationTrustBoundary.lean](../../eigen/ssz-verwandt/abnahme-und-negativtests/9a6944f663dc/VerificationTrustBoundary.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/VerificationTrustBoundary.lean`; Zuordnung: SSZ-Bezug: abnahme-und-negativtests.
- SHA-256: `9a6944f663dc6986411c45310acf0cbc5d6ce7e0d0f83f30f24fdca69e1e4da4`; Arbeitsstand (mtime, UTC): `2026-11-25T03:33:52.521558+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `SourceArtifactBinding`
- Namespace-Zeilen: `Audit`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 1 Theorem-Einträge | [`VerificationTrustBoundary`](../../eigen/ssz-verwandt/abnahme-und-negativtests/9a6944f663dc/VerificationTrustBoundary.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-AbnahmeNegativ__VerificationTrustBoundary.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-AbnahmeNegativ__VerificationTrustBoundary.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `hash_match_not_truth` · theorem

[Original, Zeile 3](../../eigen/ssz-verwandt/abnahme-und-negativtests/9a6944f663dc/VerificationTrustBoundary.lean#L3). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hash_match_not_truth {α β : Type} (hash : α → β) (e : α) : ¬ (∀ Q : Prop, hash e = hash e → Q)
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
