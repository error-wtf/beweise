# DirtyBase.lean

- Quelle: [eigen/ssz-verwandt/abnahme-und-negativtests/6f4ec5a70cf3/DirtyBase.lean](../../eigen/ssz-verwandt/abnahme-und-negativtests/6f4ec5a70cf3/DirtyBase.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/DirtyBase.lean`; Zuordnung: SSZ-Bezug: abnahme-und-negativtests.
- SHA-256: `6f4ec5a70cf3e38c444deac5178672e73cafe075edcdf71748544f1f501eecbb`; Arbeitsstand (mtime, UTC): `2026-11-25T03:36:17.942501+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: keine expliziten Treffer; Lean kann implizit `Init` laden.
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `OFFEN_ERWARTET_ROT` | [`DirtyBase`](../../eigen/ssz-verwandt/abnahme-und-negativtests/6f4ec5a70cf3/DirtyBase.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-AbnahmeNegativ__DirtyBase.compile.log) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `tainted` · theorem

[Original, Zeile 1](../../eigen/ssz-verwandt/abnahme-und-negativtests/6f4ec5a70cf3/DirtyBase.lean#L1). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem tainted : False
```

Das Skript enthält einen möglichen offenen Schritt oder eine Negativkontrolle; nicht als abgeschlossener Beweis werten.
Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `privateOracle` · axiom

[Original, Zeile 2](../../eigen/ssz-verwandt/abnahme-und-negativtests/6f4ec5a70cf3/DirtyBase.lean#L2). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
axiom privateOracle : False
```

Postulat, kein erbrachter Beweis.

### `illicit` · theorem

[Original, Zeile 3](../../eigen/ssz-verwandt/abnahme-und-negativtests/6f4ec5a70cf3/DirtyBase.lean#L3). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem illicit : False
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
