# Sylvester3x3.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `43934630b7660d109fa9b760c78a1efda372f2b49217b225415cdf49c7a08b03`; Arbeitsstand (mtime, UTC): `2026-11-24T05:51:11+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`, `Mathverify.SSZKineticPos`
- Namespace-Zeilen: `Sylvester3x3`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Sylvester3x3`](../../eigen/ssz/Mathverify/Sylvester3x3.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Sylvester3x3`](../../projekte/mathverify/Mathverify/Sylvester3x3.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Sylvester3x3`](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 14 Theorem-Einträge | [`Mathverify.Sylvester3x3`](../../projekte/mathverify/Mathverify/Sylvester3x3.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.Sylvester3x3.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.Sylvester3x3.json) |

## Fachliche Einordnung

Benutzt quadratische Ergänzung und Determinantenbeziehungen, um ein dreidimensionales Matrixkriterium auf kleinere Blöcke zurückzuführen. Vorzeichen der Pivots sind Bestandteil der Aussage.

## Einzelaussagen

### `q3_decomp` · theorem

[Original, Zeile 43](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean#L43). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem q3_decomp (a b c d e f x y z : ℝ) (ha : a ≠ 0) (hp : a * c - b * b ≠ 0) :
    q3 a b c d e f x y z
      = a * (x + (b * y + d * z) / a) ^ 2
        + ((a * c - b * b) / a)
          * (y + (a * e - b * d) / (a * c - b * b) * z) ^ 2
        + det3 a b c d e f / (a * c - b * b) * z ^ 2
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `sylvester_3x3` · theorem

[Original, Zeile 68](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean#L68). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sylvester_3x3 (a b c d e f x y z : ℝ)
    (ha : 0 < a) (hd2 : 0 < a * c - b * b) (hd3 : 0 < det3 a b c d e f)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < q3 a b c d e f x y z
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `by_cases` (führt eine Fallunterscheidung durch); `subst` (eliminiert eine Variable über eine Gleichheit); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm); `rfl` (nutzt definitorische Gleichheit); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms).

### `det3_block` · theorem

[Original, Zeile 114](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean#L114). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem det3_block (a b c f : ℝ) : det3 a b c 0 0 f = (a * c - b * b) * f
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `sylvester_3x3_block` · theorem

[Original, Zeile 119](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean#L119). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sylvester_3x3_block (a b c f x y z : ℝ)
    (ha : 0 < a) (hd2 : 0 < a * c - b * b) (hf : 0 < f)
    (hne : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) :
    0 < q3 a b c 0 0 f x y z
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
