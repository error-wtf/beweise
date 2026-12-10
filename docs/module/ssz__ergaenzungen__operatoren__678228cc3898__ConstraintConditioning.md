# ConstraintConditioning.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/678228cc3898/ConstraintConditioning.lean](../../eigen/ssz/ergaenzungen/operatoren/678228cc3898/ConstraintConditioning.lean)
- Herkunft im Arbeitsbestand: `beweise/review/portal/assets/proofs/ssz/ConstraintConditioning.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `678228cc3898fa4b3e4e950f3cfb0957c9aa5cd9f6b759af333f0b42bd010d22`; Arbeitsstand (mtime, UTC): `2026-11-25T02:32:25.120426+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.SpecificLimits.Normed`, `Mathlib.Tactic.Abel`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `ConstraintConditioning`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`ConstraintConditioning`](../../eigen/ssz/ergaenzungen/operatoren/678228cc3898/ConstraintConditioning.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Operatoren__ConstraintConditioning.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Operatoren__ConstraintConditioning.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `inverse_perturbation` · theorem

[Original, Zeile 10](../../eigen/ssz/ergaenzungen/operatoren/678228cc3898/ConstraintConditioning.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem inverse_perturbation {R : Type*} [NormedRing R] [CompleteSpace R]
    (u : Rˣ) (e : R) (h : ‖(↑u⁻¹ : R) * e‖ < 1) :
    ∃ v : Rˣ, (↑v : R) = ↑u + e ∧
      ‖(↑v⁻¹ : R) - (↑u⁻¹ : R)‖ ≤
        ‖(↑u⁻¹ : R) * e‖ * ‖(↑u⁻¹ : R)‖ / (1 - ‖(↑u⁻¹ : R) * e‖)
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `inverse_perturbation_product` · theorem

[Original, Zeile 47](../../eigen/ssz/ergaenzungen/operatoren/678228cc3898/ConstraintConditioning.lean#L47). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem inverse_perturbation_product {R : Type*} [NormedRing R] [CompleteSpace R]
    (u : Rˣ) (e : R) (h : ‖(↑u⁻¹ : R)‖ * ‖e‖ < 1) :
    ∃ v : Rˣ, (↑v : R) = ↑u + e ∧
      ‖(↑v⁻¹ : R) - (↑u⁻¹ : R)‖ ≤
        ‖(↑u⁻¹ : R)‖ ^ 2 * ‖e‖ / (1 - ‖(↑u⁻¹ : R)‖ * ‖e‖)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
