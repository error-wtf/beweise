# TraversalKernel.lean

- Quelle: [eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean](../../eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_FULL_AUDIT_20261105/extensions/traversal_kernel_20261106/lean/TraversalKernel.lean`; Zuordnung: SSZ: Traversal-Kernel und Kontrollen.
- SHA-256: `f21cb00fc224602ac878fbcd2d69820dc146936b75b475ee522105ae135425b2`; Arbeitsstand (mtime, UTC): `2026-11-06T18:39:20+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Std`
- Namespace-Zeilen: `TraversalKernel`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 12 Theorem-Einträge | [`lean.TraversalKernel`](../../eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-TraversalKernel__lean_TraversalKernel.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-TraversalKernel__lean_TraversalKernel.json) |

## Fachliche Einordnung

Beweist Gleichheit expliziter Pfadenumeration und dynamischer Zählrekursion; Konkatenation addiert den Phasenindex. Ein Rückkehrpunkt im Graphen erzwingt nicht die Phasenbedingung. Der Modulo-Satz liefert ein konstruktives Gegenbeispiel zur stärkeren Gleichsetzung.

## Einzelaussagen

### `enumeration_eq_recurrence` · theorem

[Original, Zeile 21](../../eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem enumeration_eq_recurrence {State : Type} (next : State → List State)
    (accept : State → Bool) (n : Nat) (state : State) :
    ((endpoints next n state).filter accept).length = countDP next accept n state
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `phase_concatenation` · theorem

[Original, Zeile 31](../../eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean#L31). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem phase_concatenation (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `vertex_closure_not_phase_closure` · theorem

[Original, Zeile 38](../../eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem vertex_closure_not_phase_closure :
    (0 : Nat) = 0 ∧ ¬ phaseClosed 1 2
```

Im Beweisskript sichtbar: `decide` (wertet eine entscheidbare Proposition aus).

### `integer_cycle_not_zero` · theorem

[Original, Zeile 44](../../eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean#L44). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem integer_cycle_not_zero : phaseClosed 2 2 ∧ (2 : Int) ≠ 0
```

Im Beweisskript sichtbar: `decide` (wertet eine entscheidbare Proposition aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
