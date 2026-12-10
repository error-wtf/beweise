# ResearchClaimRegistry.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/ResearchClaimRegistry.lean](../../eigen/ssz/ergaenzungen/portal-v2/ResearchClaimRegistry.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/ResearchClaimRegistry.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `b8066dc1f6b094ee74fff7d404075339d794500996b172ed43a8a5c220bd4202`; Arbeitsstand (mtime, UTC): `2026-11-24T12:34:37.442018+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `ResearchClaimRegistry`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 22 Theorem-Einträge | [`ResearchClaimRegistry`](../../eigen/ssz/ergaenzungen/portal-v2/ResearchClaimRegistry.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Portal__ResearchClaimRegistry.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Portal__ResearchClaimRegistry.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`ResearchClaimRegistry`](../../eigen/ssz/ergaenzungen/portal-v2/ResearchClaimRegistry.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/ResearchClaimRegistry.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `ResearchClaimRegistry.dependency_graph_acyclic`: `propext`, `Classical.choice`, `Quot.sound`.
- `ResearchClaimRegistry.no_implicit_model_transfer`: `propext`, `Classical.choice`, `Quot.sound`.
- `ResearchClaimRegistry.transport_verified`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Typisierte Claim-Knoten und streng abnehmende Ränge schließen Zyklen für die modellgebundenen Kanten aus. Der Transfer verlangt Domäneninklusion und eine punktweise Implikation, nicht bloß ein Evidenzlabel.

## Einzelaussagen

### `transport_verified` · theorem

[Original, Zeile 23](../../eigen/ssz/ergaenzungen/portal-v2/ResearchClaimRegistry.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem transport_verified {s t : Claim} (h : ScopeTransport s t) (hs : Verified s) : Verified t
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `dependency_graph_acyclic` · theorem

[Original, Zeile 34](../../eigen/ssz/ergaenzungen/portal-v2/ResearchClaimRegistry.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem dependency_graph_acyclic {ι : Type} (r : Registry ι) (a : ι) :
    ¬ Relation.TransGen r.direct a a
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

### `no_implicit_model_transfer` · theorem

[Original, Zeile 43](../../eigen/ssz/ergaenzungen/portal-v2/ResearchClaimRegistry.lean#L43). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem no_implicit_model_transfer {ι : Type} (r : Registry ι) {a b : ι}
    (hne : (r.claim a).lock ≠ (r.claim b).lock) : ¬ Relation.TransGen r.direct a b
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
