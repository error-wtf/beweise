# CheckReferenceWalk.lean

- Quelle: [eigen/ssz/ergaenzungen/traversal-segmente/7d3a3c79199b/CheckReferenceWalk.lean](../../eigen/ssz/ergaenzungen/traversal-segmente/7d3a3c79199b/CheckReferenceWalk.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-physics-scope.t81uujdg/diagnostics/CheckReferenceWalk.lean`; Zuordnung: SSZ-Ergänzung: traversal-segmente.
- SHA-256: `7d3a3c79199b94defa0dcb759223012e7f0f2966575c821e6647641b269fa125`; Arbeitsstand (mtime, UTC): `2026-11-24T11:06:18.794659+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ReferenceQuantumWalk`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckReferenceWalk`](../../eigen/ssz/ergaenzungen/traversal-segmente/7d3a3c79199b/CheckReferenceWalk.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Traversalsegmente__CheckReferenceWalk.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Traversalsegmente__CheckReferenceWalk.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:6>` · example

[Original, Zeile 6](../../eigen/ssz/ergaenzungen/traversal-segmente/7d3a3c79199b/CheckReferenceWalk.lean#L6). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (θ : ℝ) : (coin θ)ᴴ * coin θ = 1 ∧ coin θ * (coin θ)ᴴ = 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:9>` · example

[Original, Zeile 9](../../eigen/ssz/ergaenzungen/traversal-segmente/7d3a3c79199b/CheckReferenceWalk.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example {X : Type} [Fintype X] (left right : X ≃ X) (θ : X → ℝ) (ψ : State X) :
    probability (update left right θ ψ) = probability ψ
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
