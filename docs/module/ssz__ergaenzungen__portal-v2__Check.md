# Check.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/Check.lean](../../eigen/ssz/ergaenzungen/portal-v2/Check.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/Check.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `62b0820a18e69091fe5a2fbbcfe2008fdb3b61d16d19bd1b156b0dc7a9f818c7`; Arbeitsstand (mtime, UTC): `2026-11-24T12:37:44.461540+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `CanonicalRegistryBinding`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`Check`](../../eigen/ssz/ergaenzungen/portal-v2/Check.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Portal__Check.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Portal__Check.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`Check`](../../eigen/ssz/ergaenzungen/portal-v2/Check.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/Check.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `CanonicalRegistryBinding.canonical_exterior_positive`: `propext`, `Classical.choice`, `Quot.sound`.
- `ResearchClaimRegistry.dependency_graph_acyclic`: `propext`, `Classical.choice`, `Quot.sound`.
- `ResearchClaimRegistry.no_implicit_model_transfer`: `propext`, `Classical.choice`, `Quot.sound`.
- `SSZCanonicalRegularity.canonical_derivatives`: `propext`, `Classical.choice`, `Quot.sound`.
- `SSZCanonicalRegularity.canonical_xi_C2`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

Kein eindeutiger Treffer für `theorem`, `lemma`, `example` oder `axiom`. Das Modul kann Definitionen, Reexporte, Prüfkommandos oder generierte Deklarationen enthalten.
## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
