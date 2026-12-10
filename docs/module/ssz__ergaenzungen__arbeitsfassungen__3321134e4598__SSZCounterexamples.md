# SSZCounterexamples.lean

- Quelle: [eigen/ssz/ergaenzungen/arbeitsfassungen/3321134e4598/SSZCounterexamples.lean](../../eigen/ssz/ergaenzungen/arbeitsfassungen/3321134e4598/SSZCounterexamples.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-physics-scope.t81uujdg/diagnostics/SSZCounterexamples.lean`; Zuordnung: SSZ-Ergänzung: arbeitsfassungen.
- SHA-256: `3321134e4598de89b3557e14b3f9692850ff6415184a0e022f802df13d8a17ae`; Arbeitsstand (mtime, UTC): `2026-11-24T10:54:04.467323+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SSZCounterexamples`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 9 Theorem-Einträge | [`SSZCounterexamples`](../../eigen/ssz/ergaenzungen/arbeitsfassungen/3321134e4598/SSZCounterexamples.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-ArbeitsFassungen__SSZCounterexamples.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-ArbeitsFassungen__SSZCounterexamples.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `radial_not_full_cone` · theorem

[Original, Zeile 9](../../eigen/ssz/ergaenzungen/arbeitsfassungen/3321134e4598/SSZCounterexamples.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem radial_not_full_cone : (∀ w kr : ℝ, anisotropic w kr 0 0 = metric w kr 0 0) ∧
    metric 1 0 1 0 = 0 ∧ anisotropic 1 0 1 0 ≠ 0
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `diagonal_is_not_dof_count` · theorem

[Original, Zeile 19](../../eigen/ssz/ergaenzungen/arbeitsfassungen/3321134e4598/SSZCounterexamples.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem diagonal_is_not_dof_count : (∀ x y t : ℝ, coupledForm (x+t) (y-t) = coupledForm x y) ∧
    coupledForm 0 1 ≠ coupledForm 0 0
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `ring` (normalisiert Polynomidentitäten); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `positive_diagonal_indefinite` · theorem

[Original, Zeile 29](../../eigen/ssz/ergaenzungen/arbeitsfassungen/3321134e4598/SSZCounterexamples.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem positive_diagonal_indefinite : 0 < kinetic 1 0 ∧ 0 < kinetic 0 1 ∧ kinetic 1 (-1) < 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `real_root_defective` · theorem

[Original, Zeile 33](../../eigen/ssz/ergaenzungen/arbeitsfassungen/3321134e4598/SSZCounterexamples.lean#L33). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem real_root_defective :
    (∀ l : ℝ, (1-l)^2 = 0 ↔ l = 1) ∧
    (∀ l x y : ℝ, (x,y) ≠ (0,0) → x+y = l*x → y = l*y → l = 1 ∧ y = 0)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `by_cases` (führt eine Fallunterscheidung durch); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
