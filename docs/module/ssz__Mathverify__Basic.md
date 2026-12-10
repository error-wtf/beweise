# Basic.lean

- Quelle: [eigen/ssz/Mathverify/Basic.lean](../../eigen/ssz/Mathverify/Basic.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/Basic.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `a88fef4d3efa63c9f9f5c948dd5ba1de3ea09d828ce8388ee83fa3d039e734a4`; Arbeitsstand (mtime, UTC): `2026-10-11T01:32:46+00:00`.
- Git-Metadaten für die exakten Bytes: `3a4547750e1ff35553f09b3eac7a877ac92680fc`; `error-wtf` am `2026-10-11T12:18:25+02:00`.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: keine expliziten Treffer; Lean kann implizit `Init` laden.
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`Mathverify.Basic`](../../projekte/mathverify/Mathverify/Basic.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_Basic.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_Basic.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 0 Theorem-Einträge | [`Mathverify.Basic`](../../projekte/mathverify/Mathverify/Basic.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.Basic.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.Basic.json) |

## Fachliche Einordnung

Hilfsmodul. Die eingebundenen Fassungen unterscheiden sich: Der Mathverify-Startwert ist eine Demonstrationsdefinition; Neumann/Basic formuliert dagegen die Normkontraktion, unter der sich die geometrische Reihe summieren lässt, und beweist die Inversion von beiden Seiten. Die Ungleichung ‖a‖ < 1 ist nicht für beliebige SSZ-Operatoren gegeben.

## Einzelaussagen

Kein eindeutiger Treffer für `theorem`, `lemma`, `example` oder `axiom`. Das Modul kann Definitionen, Reexporte, Prüfkommandos oder generierte Deklarationen enthalten.
## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
