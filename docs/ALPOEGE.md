# Levent Alpöge: RH und GRH für Dirichlet-L-Funktionen

## Drei Stände, drei verschiedene Arten von Evidenz

1. **20.11.2026 – Erstveröffentlichung.** Alpöge berichtet, dass er die Arbeit mit Claude entwickelt hat [1]. Die 14 in der Fußnote verlinkten Teile ergeben `lean.tar.gz`, SHA-256 `9631b4f020199e580ba86178cb56c6e9b09f690c2369a80dc4334aa93f49c7fc` [3]. Der vollständige [Archivindex](../register/alpoge-original.tsv.gz) ist lokal am Originalarchiv erstellt. Der ursprüngliche Quelltext wird nicht weiterverteilt: Upstream sagt ausdrücklich, dass dieses Werk zuerst ohne Lizenz veröffentlicht wurde [6]. Die [ursprüngliche Git-Spiegelung](https://github.com/leanprover-community/riemann-hypothesis/tree/40e56bab026552e089d7afcfeff08d2defb9c005) dient zum Navigieren, nicht als Lizenzspender.
2. **25.11.2026 – Überarbeitung.** Luke Sernau, Kollegen bei Anthropic und Claude; Quellenstand 25.11.2026, 20:38:07 UTC laut Git-Autorzeit, vollständiger Commit `72fead102f663d5c7a407964a13dc0cf9d977207`. Beide Editionen sind im [Fremdverzeichnis](../third-party/alpoge-sernau-20261125/README.md) unverändert enthalten. Copyright laut NOTICE: Anthropic, PBC; Apache 2.0 mit Mathlib-Einzelattributionen, getrennt von unserem Lizenztext [4]. Die Editionen haben dieselben fünf Zielsätze, aber sind **nicht** das unveränderte Erstarchiv [5].
3. **Community-Wartung.** `original` hält die Erstfassung; `alpoge` konserviert die erste Bereinigung; `main` basiert seit der Umstellung auf der lesbaren Sernau-Fassung. Wer zitiert, nennt Branch **und** Commit; `main` ist kein unveränderlicher Beleg [6].

## Die fünf Sätze einzeln

Die folgenden Erläuterungen beziehen sich auf die exakten [Aussagen](../third-party/alpoge-sernau-20261125/grh/src/Statements.lean) und ihre [Beweiseinstiege](../third-party/alpoge-sernau-20261125/grh/src/Main.lean). Die Domain-Aussagen sind Teil des Satzes, keine technischen Nebensachen [3][4].

1. **`riemannHypothesis`.** Mathlibs `RiemannHypothesis`: Eine ζ-Nullstelle, die weder eine negative gerade ganze Zahl noch der Polpunkt `1` ist, hat Realteil `1/2`. `New.zeta_zeros_on_line New.grh` spezialisiert den allgemeinen Halbraumsatz auf ζ und bindet die Aussage an Mathlib. Die ausgeschlossenen trivialen Nullstellen werden nicht fälschlich auf die kritische Linie gezwungen.
2. **`riemannZeta_eq_zero_re`.** Dieselbe Proposition, ausgeschrieben als `RiemannZetaZerosOnLine`, nicht ein zweiter unabhängiger ζ-Beweis. Der Beweis terminiert mit `riemannHypothesis` unmittelbar, weil Lean seine Zielproposition definitorisch abgleicht.
3. **`LFunction_ne_zero_of_half_lt_re`.** Jeder Dirichlet-Charakter modulo einem von null verschiedenen natürlichen `N`, nicht nur primitive, liefert Nichtverschwindung bei `Re(s) > 1/2`. Das Paar trivialer Charakter und `s = 1` ist ausgenommen. `New.grh` ist der tragende Produzent; die publizierte Reduktion geht über eine einseitige arithmetische Schranke.
4. **`LFunction_eq_zero_re`.** Bei `0 < Re(s) < 1` liegt jede Nullstelle auf der Linie. Die vorangehende Nichtverschwindung schließt die rechte Hälfte aus; der Übergang zur linken ist in `New.zeros_on_line` formalisiert. Die offenen Randgeraden sind nicht Bestandteil dieser Aussage.
5. **`LFunction_eq_zero_re_of_isPrimitive`.** Der primitive Spezialfall. Die zusätzliche Primitivitätsprämisse wird beim Anwenden des stärkeren Satzes nicht benötigt. Der Beweisterm reicht `N` und `χ` an Satz 4 weiter; kein zusätzlicher unabhängiger Beweis.

„GRH“ bezieht sich hier auf Dirichlet-L-Funktionen. Eine Behauptung über alle Dedekind-Zetafunktionen, alle Hecke-L-Funktionen oder automorphe L-Funktionen wäre wesentlich stärker und folgt nicht aus dieser Liste [3]. Rohbewertungen zu den Folgerungen von Robin/Lagarias sind auf [3] separat verlinkt; deren Formalisierung ist nicht einfach ein weiterer unabhängiger RH-Beweis. [5] enthält zusätzlich die geprüfte Schoenfeld-Folgerung aus der kompakten Fassung.

## Die Beweiskette lesen

Der [lesbare Leitfaden](../third-party/alpoge-sernau-20261125/grh/GUIDE.md) trennt Hilfssätze in `Lib` von neuen Bausteinen in `New`. Für einen ersten Durchgang: die Zieltypen lesen, dann `New/Reduction/Data` für Zulässigkeit und Größenwahl, danach die Gitter- und Höhenabschätzungen. Satz A gibt kurze Formen und Kontrolle des Indexes, Satz B genügend Formen, Satz C eine untere Längenschranke für die integralen Formen. `star_inequality` setzt diese Aussagen zusammen; `OneSidedBound` reicht die arithmetische Ungleichung weiter bis zu `grh`. Diese Reihenfolge ist eine Orientierung, kein Ersatz für die in Lean überprüften Abhängigkeiten. [4][7]

Für fachliche Details: [Dateiübersicht](../third-party/alpoge-sernau-20261125/grh/CONTENTS.md), [Ergebnisindex](../third-party/alpoge-sernau-20261125/grh/INDEX.md), [Bibliografie](../third-party/alpoge-sernau-20261125/grh/REFERENCES.md), Mathlib-Zuordnung für [lesbar](../third-party/alpoge-sernau-20261125/grh/ATTRIBUTION.md) und [kompakt](../third-party/alpoge-sernau-20261125/grh-compact/ATTRIBUTION.md). Rubinsteins Begleittexte unterscheiden selbst ausführlich nachgewiesene Schritte von skizzierten oder aus Lean übernommenen Zulieferern [7]. Dieses Archiv liefert **keine eigene fachliche Einzelprüfung aller 175.187 Originalmodule**.

## Was nachgeprüft wurde

Eigene Prüfung in diesem Archiv: SHA-256 des Originalcontainers, Zulässigkeit und Digest aller Archivmitglieder, exakte Git-Tree-Kopie der beiden Kurzfassungen. Extern berichtet: kompletter Build, Vergleich der Zielsätze gegen die isolierten Mathlib-Statements, Prüfung der drei Standardaxiome sowie mehrere Kernel-Replays [2][3][5]. Die externe Prüfung ist nicht unser lokaler Vollbuild, und ein Maschinencheck ist keine vollständige menschliche Lektüre.

Abruf mit Python ≥3.11: `python3 tools/alpoge_original.py download lean.tar.gz`. Bereits vorhandene Datei prüfen: `python3 tools/alpoge_original.py verify lean.tar.gz`. Vollständigen Index neu berechnen: `python3 tools/alpoge_original.py index lean.tar.gz /pfad/neu.tsv.gz`. Herunterladen und Inventarisieren führen keinen Lean-Code aus. Mit dem Internetabruf werden die veröffentlichten Original-URLs benutzt; unfertige Downloads enden auf `.partial` und werden nicht als Archiv bestätigt.

Die Nummern führen zum [Quellenregister](QUELLEN.md).
