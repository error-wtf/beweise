# TraversalRecurrenceScope.lean

- Quelle: [eigen/ssz/ergaenzungen/traversal-segmente/a06ffca716ac/TraversalRecurrenceScope.lean](../../eigen/ssz/ergaenzungen/traversal-segmente/a06ffca716ac/TraversalRecurrenceScope.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-physics-scope.t81uujdg/diagnostics/TraversalRecurrenceScope.lean`; Zuordnung: SSZ-Ergänzung: traversal-segmente.
- SHA-256: `a06ffca716ace5a9c2bbeb34a9442ee254b3a5e259f4c15205d0e5582aee7d48`; Arbeitsstand (mtime, UTC): `2026-11-24T10:54:04.580009+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `TraversalRecurrenceScope`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 8 Theorem-Einträge | [`TraversalRecurrenceScope`](../../eigen/ssz/ergaenzungen/traversal-segmente/a06ffca716ac/TraversalRecurrenceScope.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Traversalsegmente__TraversalRecurrenceScope.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Traversalsegmente__TraversalRecurrenceScope.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `step_is_euclidean_iff` · theorem

[Original, Zeile 11](../../eigen/ssz/ergaenzungen/traversal-segmente/a06ffca716ac/TraversalRecurrenceScope.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem step_is_euclidean_iff (a : ℝ) :
    (∀ x y : ℝ, sqNorm (step a (x,y)) = sqNorm (x,y)) ↔ a = 0
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `exact` (übergibt einen expliziten Beweisterm); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `conserved_form` · theorem

[Original, Zeile 22](../../eigen/ssz/ergaenzungen/traversal-segmente/a06ffca716ac/TraversalRecurrenceScope.lean#L22). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem conserved_form (a x y : ℝ) : form a (step a (x,y)) = form a (x,y)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `form_pos` · theorem

[Original, Zeile 26](../../eigen/ssz/ergaenzungen/traversal-segmente/a06ffca716ac/TraversalRecurrenceScope.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem form_pos {a x y : ℝ} (ha : |a| < 1) (hxy : (x,y) ≠ (0,0)) :
    0 < form a (x,y)
```

Im Beweisskript sichtbar: `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `by_cases` (führt eine Fallunterscheidung durch); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm).

### `endpoint_growth` · theorem

[Original, Zeile 39](../../eigen/ssz/ergaenzungen/traversal-segmente/a06ffca716ac/TraversalRecurrenceScope.lean#L39). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem endpoint_growth (n : ℕ) :
    (step 1)^[n] ((1,0) : ℝ × ℝ) = ((n : ℝ)+1, (n : ℝ))
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
