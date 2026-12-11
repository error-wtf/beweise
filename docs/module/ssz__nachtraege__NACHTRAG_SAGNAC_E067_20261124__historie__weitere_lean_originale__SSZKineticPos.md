# SSZKineticPos.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SSZKineticPos.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SSZKineticPos.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SSZKineticPos.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `c36c6eca0ccb30a952df682c338017a4bb4d29dc9c6fdd004bc028994e1ee95f`; Arbeitsstand (mtime, UTC): `2026-11-24T05:51:11+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SSZKineticPos`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`Mathverify.SSZKineticPos`](../../projekte/mathverify/Mathverify/SSZKineticPos.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_SSZKineticPos.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_SSZKineticPos.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 2 Theorem-Einträge | [`Mathverify.SSZKineticPos`](../../projekte/mathverify/Mathverify/SSZKineticPos.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SSZKineticPos.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.SSZKineticPos.json) |

## Fachliche Einordnung

Kontrolliert Positivität einer kleinen quadratischen Form über Diagonalen oder Determinante. Die Geltung für eine konkrete Wirkung setzt die Bindung der Matrixeinträge an diese Wirkung voraus.

## Einzelaussagen

### `quadForm_2x2_pos` · theorem

[Original, Zeile 20](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SSZKineticPos.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem quadForm_2x2_pos (a b c u v : ℝ) (ha : 0 < a) (hdet : b * b < a * c)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < a * u * u + 2 * b * u * v + c * v * v
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `subst` (eliminiert eine Variable über eine Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `rwa` (schreibt um und benutzt eine passende Annahme); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `det_of_row_dominance` · theorem

[Original, Zeile 55](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SSZKineticPos.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem det_of_row_dominance (a b c : ℝ) (_ha : 0 < a) (_hc : 0 < c)
    (hdom : |b| < a ∧ |b| < c) :
    b * b < a * c
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
