# SourceArtifactBinding.lean

- Quelle: [eigen/ssz-verwandt/abnahme-und-negativtests/c4dc8d2306b1/SourceArtifactBinding.lean](../../eigen/ssz-verwandt/abnahme-und-negativtests/c4dc8d2306b1/SourceArtifactBinding.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/SourceArtifactBinding.lean`; Zuordnung: SSZ-Bezug: abnahme-und-negativtests.
- SHA-256: `c4dc8d2306b10ff059cfe565f7746e7ee1207c0fe1c7cceeba2589b5a3e0c7c7`; Arbeitsstand (mtime, UTC): `2026-11-25T03:35:27.238856+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Lean`
- Namespace-Zeilen: `Audit`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 9 Theorem-Einträge | [`SourceArtifactBinding`](../../eigen/ssz-verwandt/abnahme-und-negativtests/c4dc8d2306b1/SourceArtifactBinding.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-AbnahmeNegativ__SourceArtifactBinding.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-AbnahmeNegativ__SourceArtifactBinding.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `bound_same` · theorem

[Original, Zeile 10](../../eigen/ssz-verwandt/abnahme-und-negativtests/c4dc8d2306b1/SourceArtifactBinding.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bound_same {r a : Lock} (h : bound r a = true) : r = a
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
