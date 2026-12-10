# SSZKineticPos.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/4c43ac909cc1/SSZKineticPos.lean](../../eigen/ssz/ergaenzungen/operatoren/4c43ac909cc1/SSZKineticPos.lean)
- Herkunft im Arbeitsbestand: `beweise/lean_extractor/src/Mathverify/SSZKineticPos.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `4c43ac909cc1ce716f64896cbe4cc85dc020dc4b95fc5c5365b7cfb50b78a878`; Arbeitsstand (mtime, UTC): `nicht belegt`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SSZKineticPos`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`SSZKineticPos`](../../eigen/ssz/ergaenzungen/operatoren/4c43ac909cc1/SSZKineticPos.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Operatoren__SSZKineticPos.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Operatoren__SSZKineticPos.json) |

## Fachliche Einordnung

Kontrolliert Positivität einer kleinen quadratischen Form über Diagonalen oder Determinante. Die Geltung für eine konkrete Wirkung setzt die Bindung der Matrixeinträge an diese Wirkung voraus.

## Einzelaussagen

### `quadForm_2x2_pos` · theorem

[Original, Zeile 20](../../eigen/ssz/ergaenzungen/operatoren/4c43ac909cc1/SSZKineticPos.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem quadForm_2x2_pos (a b c u v : ℝ) (ha : 0 < a) (hdet : b * b < a * c)
    (huv : u ≠ 0 ∨ v ≠ 0) :
    0 < a * u * u + 2 * b * u * v + c * v * v
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `subst` (eliminiert eine Variable über eine Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `rwa` (schreibt um und benutzt eine passende Annahme); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `det_of_row_dominance` · theorem

[Original, Zeile 55](../../eigen/ssz/ergaenzungen/operatoren/4c43ac909cc1/SSZKineticPos.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem det_of_row_dominance (a b c : ℝ) (_ha : 0 < a) (_hc : 0 < c)
    (hdom : |b| < a ∧ |b| < c) :
    b * b < a * c
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
