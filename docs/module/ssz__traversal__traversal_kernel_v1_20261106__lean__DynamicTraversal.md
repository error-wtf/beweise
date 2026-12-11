# DynamicTraversal.lean

- Quelle: [eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_FULL_AUDIT_20261105/extensions/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean`; Zuordnung: SSZ: Traversal-Kernel und Kontrollen.
- SHA-256: `96cb427d3c3f010bc7d9226d9db85932c385467c9ed00cfe3a80531e6450f002`; Arbeitsstand (mtime, UTC): `2026-11-06T20:34:20+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Std`
- Namespace-Zeilen: `DynamicTraversal`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`lean.DynamicTraversal`](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Modelliert validierte Geschichten und beweist Invarianz der Kardinalität sowie Ausschluss bestimmter Strukturzyklen. Beim reversiblen Update ist die volle Zustandsbeschreibung entscheidend; Phasenrest und Strukturzyklus sind unterschiedliche Bedingungen.

## Einzelaussagen

### `cardinality_along_valid_history` · theorem

[Original, Zeile 12](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cardinality_along_valid_history {Graph : Type}
    (size : Graph → Nat) (step : State Graph → State Graph → Prop)
    (growth : ∀ s t, step s t → size t.graph = size s.graph + 1)
    (history : Nat → State Graph) (n : Nat)
    (valid : ∀ i, i < n → step (history i) (history (i + 1))) :
    size (history n).graph = size (history 0).graph + n
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

### `persistent_no_structure_cycle` · theorem

[Original, Zeile 29](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem persistent_no_structure_cycle {Graph : Type}
    (size : Graph → Nat) (step : State Graph → State Graph → Prop)
    (growth : ∀ s t, step s t → size t.graph = size s.graph + 1)
    (Equivalent : Graph → Graph → Prop)
    (preserves : ∀ g h, Equivalent g h → size g = size h)
    (history : Nat → State Graph) (n : Nat) (positive : 0 < n)
    (valid : ∀ i, i < n → step (history i) (history (i + 1))) :
    ¬ Equivalent (history n).graph (history 0).graph
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

### `reversible_full_state_involution` · theorem

[Original, Zeile 53](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean#L53). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reversible_full_state_involution (s : TwoSite) :
    reversibleUpdate (reversibleUpdate s) = s
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

### `reversible_has_no_fixed_state` · theorem

[Original, Zeile 59](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean#L59). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem reversible_has_no_fixed_state (s : TwoSite) : reversibleUpdate s ≠ s
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `phase_residue_future_congruence` · theorem

[Original, Zeile 65](../../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean#L65). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem phase_residue_future_congruence (p q sigma : Int) (same : p % 4 = q % 4) :
    (p + sigma) % 4 = (q + sigma) % 4
```

Im Beweisskript sichtbar: `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
