# CheckMultiField.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/2832fca2757d/CheckMultiField.lean](../../eigen/ssz/ergaenzungen/operatoren/2832fca2757d/CheckMultiField.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-round3.9ts40r61/ssz-multifield/CheckMultiField.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `2832fca2757df1c5925f4a7883439e7a6aafd3b35a1c1ee15b873e002c3aedb9`; Arbeitsstand (mtime, UTC): `2026-11-24T11:33:14.387537+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `SSZMultiFieldSpectral`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckMultiField`](../../eigen/ssz/ergaenzungen/operatoren/2832fca2757d/CheckMultiField.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Operatoren__CheckMultiField.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Operatoren__CheckMultiField.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:6>` · example

[Original, Zeile 6](../../eigen/ssz/ergaenzungen/operatoren/2832fca2757d/CheckMultiField.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example {ι : Type*} [Fintype ι] (T S : Matrix ι ι ℝ) (x : ι → ℝ) (t : ℝ)
    (hS : 0 < x ⬝ᵥ (S *ᵥ x)) (hST : x ⬝ᵥ (S *ᵥ x) ≤ x ⬝ᵥ (T *ᵥ x))
    (hx : S *ᵥ x = t • (T *ᵥ x)) :
    t = (x ⬝ᵥ (S *ᵥ x)) / (x ⬝ᵥ (T *ᵥ x)) ∧ 0 < t ∧ t ≤ 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
