# LocalDeclarationAudit.lean

- Quelle: [eigen/riemann/replay/src/LocalDeclarationAudit.lean](../../eigen/riemann/replay/src/LocalDeclarationAudit.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/LocalDeclarationAudit.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `be95fbf7eaa528467471b506ec34e08d4b7a80bd4614faaad2052a00e533853f`; Arbeitsstand (mtime, UTC): `2026-12-02T09:25:30+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Lean`, `ConditionalConsumer`, `MellinRamp`, `MellinPrime`, `JumpMoment`, `JumpDecay`, `Envelope`
- Namespace-Zeilen: keine expliziten Treffer.
- Kompilierungs- und Axiomstatus: [Replay](../REPRODUZIEREN.md); nur die exakte Quittung ist Evidenz.

## Fachliche Einordnung

Technischer Audit, keine mathematische Hauptbehauptung: liest getrennt Konstanten des Satztyps und des tatsächlichen Beweiskörpers, sowie transitive Axiome. Ein Typverweis ist nicht automatisch ein Beweisverweis.

## Einzelaussagen

Kein eindeutiger Treffer für `theorem`, `lemma`, `example` oder `axiom`. Das Modul kann Definitionen, Reexporte, Prüfkommandos oder generierte Deklarationen enthalten.
## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
