# TraversalKernelV1.lean

- Quelle: [eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean](../../eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_FULL_AUDIT_20261105/extensions/traversal_kernel_v1_20261106/bingsi_replication/lean/TraversalKernelV1.lean`; Zuordnung: SSZ-Ergänzung: traversal-segmente.
- SHA-256: `643f7519fabcfead197f6e30aa7387fd9195267528c50a056c2d21e1a7de3e71`; Arbeitsstand (mtime, UTC): `2026-11-06T22:27:48.215479+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: keine expliziten Treffer; Lean kann implizit `Init` laden.
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`TraversalKernelV1`](../../eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `mono_iterate` · theorem

[Original, Zeile 25](../../eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mono_iterate {S : Type} (card : S → Nat) (step : S → S)
    (h_mono : ∀ s, card (step s) ≥ card s) :
    ∀ (t : Nat) (s : S), card (iterateStep step t s) ≥ card s
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

### `closure_forbidden` · theorem

[Original, Zeile 39](../../eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean#L39). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem closure_forbidden
    {S : Type} (Iso : S → S → Prop) (card : S → Nat)
    (h_iso : ∀ a b : S, Iso a b → card a = card b)
    (step : S → S)
    (h_mono : ∀ s, card (step s) ≥ card s)
    (s0 : S) (N : Nat)
    (h_grew : card (iterateStep step N s0) > card s0) :
    ¬ Iso (iterateStep step N s0) s0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

### `reversible_return` · theorem

[Original, Zeile 56](../../eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reversible_return : removeEdge (addEdge 1) = 1
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

### `reversible_cycle_exists` · theorem

[Original, Zeile 58](../../eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean#L58). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reversible_cycle_exists :
    ∃ a b : Nat, a ≠ b ∧ removeEdge (addEdge a) = a ∧ addEdge a ≠ a
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
