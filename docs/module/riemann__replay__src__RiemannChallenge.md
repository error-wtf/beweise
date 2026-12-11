# RiemannChallenge.lean

- Quelle: [eigen/riemann/replay/src/RiemannChallenge.lean](../../eigen/riemann/replay/src/RiemannChallenge.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/RiemannChallenge.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `511879a65bf1def202373611b949dec273a0c41569e18a607cd82fa5e9f08ef4`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.NumberTheory.LSeries.RiemannZeta`
- Namespace-Zeilen: `RiemannChallenge`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`RiemannChallenge`](../../eigen/riemann/replay/src/RiemannChallenge.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__RiemannChallenge.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__RiemannChallenge.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`RiemannChallenge`](../../eigen/riemann/replay/src/RiemannChallenge.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/RiemannChallenge.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`RiemannChallenge`](../../eigen/riemann/replay/src/RiemannChallenge.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/RiemannChallenge.log) |

## Fachliche Einordnung

Eigenständige Spezifikation gegen Mathlib, ohne Import der Beweiskette. Definiert halbes Xi und fordert lediglich die Äquivalenz zum Nichtverschwinden über Höhe 1/5; die unbeschränkte Oberseite wird nicht als gelöst behandelt.

## Einzelaussagen

Kein eindeutiger Treffer für `theorem`, `lemma`, `example` oder `axiom`. Das Modul kann Definitionen, Reexporte, Prüfkommandos oder generierte Deklarationen enthalten.
## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
