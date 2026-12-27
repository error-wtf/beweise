# Autorenschaft, Rollen und Datierung

Dieses Archiv wird für Carmen Casu und Lino Casu zusammengestellt. Die beiden stehen im Copyright-Hinweis für ihre eigenen Anteile und die neue Sammlung. Bingsi (Hermes Agent; beim Aufbau dieses Stands gpt-6.2-sol) hat als KI-Assistenz inventarisiert, dokumentiert und Replays ausgeführt. Eine Assistenzrolle ist keine Zuschreibung fremder Mathematik und begründet hier keinen Copyright-Anspruch.

Die ursprüngliche RH-Suite nennt **Carmen Wrede und Lino Casu** als menschliche Projekturheber und Rechteinhaber sowie Bingsi AI als Forschungskollaboration. Ihre [ursprüngliche AUTHORS-Datei](quellen/riemann-suite/AUTHORS.md) und die Lizenzhinweise bleiben unverändert. Die Namensform im neuen Copyright-Hinweis ändert keine historische Quellenzeile.

**Levent Alpöge** stellte am 20. November 2026 seine mit Claude entwickelte Formalisierung von RH und GRH für Dirichlet-L-Funktionen vor. **Luke Sernau** veröffentlichte am 25. November 2026 mit Kolleginnen und Kollegen von Anthropic und Claude die lesbare und die kompakte Überarbeitung; upstream lautet der Rechtehinweis „Copyright 2026 Anthropic, PBC“. Für die Mathlib-Übernahmen gelten die datei- und satzgenauen Angaben in den beiden `ATTRIBUTION.md`. Das Archiv beansprucht keine Urheberschaft an diesen Materialien.

## SSZ-bezogene Lean-Arbeiten (Angabe von Lino Casu, 10. Dezember 2026)

Lino Casu hat am 10. Dezember 2026 im Chat angegeben: **Die SSZ-bezogenen Lean-Arbeiten wurden alle von Lino Casu und
Carmen Casu mit Hilfe von Hermes, ZCode und Codex erstellt.** Hermes, ZCode und Codex sind dabei KI-Assistenz; eine
Assistenzrolle begründet keinen Urheberschaftsanspruch. Diese Angabe ist eine Erklärung des Nutzers und nicht das
Ergebnis einer dateiweisen Herkunftsprüfung; wo eine Datei eine abweichende, belegte Herkunft hat, gilt die belegte
Herkunft (siehe [Provenienztabelle](register/eigene-lean-dateien.json)).

Zum Umfang: Von der Angabe erfasst sind nach Zuordnung von ZCode vom 10.12.2026 die SSZ-Bestände des Repos:
`forschung/ssz/` (Gesamtmanuskript V1–V12, Carmen Core, Phasenmodelle V16–V24, Traversal-Uhr), `eigen/ssz/`,
`eigen/ssz-verwandt/`, `forschung/mathverify-korrektur/` und die Vorlagen unter `quellen/ssz-vorlagen/`.
Die RH-Bestände (`eigen/riemann/`, `forschung/riemann/`, `quellen/riemann-forschung/`, `quellen/riemann-suite/`)
sind von dieser Angabe nicht erfasst; für sie gilt Absatz 2 oben.

## Nachtrag 19. Dezember 2026: Phasenmodell V25 und PTATG

Die Module unter `forschung/ssz/phasemodelle/v25/` (26 Dateien) und `forschung/riemann/ptatg/` (3 Dateien) sind am 18. bis
19. Dezember 2026 neu entstanden: Aussagen und Beweise wurden im Cross-Agent-Audit formalisiert – Orchestrierung,
Skelette und eigene Beweise durch ZCode, Beweisarbeit durch Unteragenten derselben Modellfamilie. Sie fallen nicht unter
die Angabe vom 10. Dezember 2026 (sie entstand später); eine Angabe der menschlichen Urheber gerade zu diesen Dateien liegt
nicht vor. Eine Assistenzrolle begründet keinen Urheberschaftsanspruch. Was den Beweisen vertraut, ist allein der
Kernel-Check (Lean, leanchecker, Nanoda) im [strengen Replay](forschung/belege/quittung.json); siehe die Grenzen in der
[V25-Übersicht](forschung/ssz/phasemodelle/v25/README.md) und in [riemann/ptatg](forschung/riemann/ptatg/README.md).

Nachtrag 19.12.2026, Nachmittag: `SpiralScalingBounds.lean` (31 Aussagen) und `SpiralScalingBoundsErratum.lean` sind am 19.12.2026 bewiesen worden (ZCode: Orchestrierung und eigene Beweise; ein nicht kompilierender Agentenentwurf war Ausgangspunkt, ohne dass ein Schluss daraus unverändert blieb). Die Vorlage `quellen/ssz-vorlagen/SSZ_V25/skelett/SpiralScalingBounds.lean` ist das am 18.12.2026 eingefrorene Aussagenskelett.

Nachtrag 19.12.2026, eigener konformer Lauf: `SegmentationReconstruction2.lean` (22 Zielaussagen), `CatMapErgodicity.lean` (10 Zielaussagen) und `CatMapDynamicsErgodicErratum.lean` sind am 19.12.2026 bewiesen beziehungsweise formal widerlegend geprüft worden (ZCode: Orchestrierung und eigene Beweise; die Typen und Axiombasen stehen in der neuen Quittung). Die Tordateien bleiben im Git-Verlauf.

- Veröffentlichungsdatum: separate externe Quelle oder datierter Upstream-Commit.
- Git-Autor und Git-Autorzeit: überlieferte Metadaten des Commit-Objekts, sofern der Blob exakt mit der aufgenommenen Datei übereinstimmt. Labels wie `root` oder `error-wtf` sind keine Personenidentifikation. Eine Dateipfadhistorie beweist nicht den Entstehungstag jedes Satzes.
- Dateisystem-`mtime` und TAR-Zeitstempel: Indiz für den vorliegenden Stand, weder Schöpfungsdatum noch Veröffentlichungsdatum. Ohne belastbaren Einzelbeleg bleibt die individuelle Urheberschaft offen.
- Wissenschaftliche Herkunft: Eine zitierte mathematische Idee, eine modernisierte Formalisierung, eine technische Git-Übernahme und eine unabhängige Prüfung sind unterschiedliche Beiträge.

Die [Provenienztabelle](register/eigene-lean-dateien.json) ordnet Dateien anhand ihres SHA-256 und ihrer konkreten Herkunft zu. Originale Dateiköpfe haben Vorrang. [Quellenregister](docs/QUELLEN.md) und [Lizenzübersicht](docs/LIZENZEN.md) ergänzen die Zuordnung.

## Nachtrag 27. Dezember 2026: Revision 11 (B1–B10) & menschliche Urheberschaft

**Carmen Casu** und **Lino Casu** sind die dokumentierten menschlichen Ideengeber ihrer jeweiligen eigenen Forschungsansätze — insbesondere zu *Prime Torus Arithmetic Tensor Geometry (PTATG)*, Primzahlphasen und logarithmischen Primzahlfrequenzen, gerichteten und alternierenden Korrelationsstrukturen, signierten Primzahltensoren, Möbius-Inversion und exakter Producer-Reduktion, geometrischer Interpretation der kritischen Geraden, Fourier-/Mellin-/Landau-Beweisketten, Frobenius-Packungen und arithmetischen Höhen sowie den quantitativen Tensorenergien und höheren Momenten aus Revision 11 (B10).

- **KI-Assistenzrollen (begründen keinen Urheberschafts- oder Copyright-Anspruch):** ChatGPT, Antigravity, ZCode, Hermes/Bingsi, Codex und Mistral Vibe (Forschungsassistenz, Ausarbeitung, Strukturierung, Programmierung, Formalisierung, Audit und Replay).
  - *Hinweis zur GitHub-Contributors-Box:* GitHub wertet automatisch Commit-Autorenzeilen und `Co-Authored-By:`-Trailer aus. Deshalb erscheinen in der Historie u. a. `codex` (aus lokalen Git-Metadaten) und `mistral-vibe` (aus Trailern wie in `0bf3722`, `2dc7467`, `e033990`, `1de3149`). Dies begründet weder Repo-Zugriff noch Urheberschaft; Antigravity, ZCode, Hermes/Bingsi und ChatGPT wurden ebenfalls als Werkzeuge eingesetzt, ohne hierfür künstliche E-Mail-Trailer zu erfinden.
- **Wahrung älterer Zuordnungen:** Alle oben stehenden historischen Absätze (einschließlich der Datei- und Satz-Zuordnungen vom 10. und 19. Dezember 2026 sowie der unveränderten [Suite-AUTHORS.md](quellen/riemann-suite/AUTHORS.md)) bleiben unangetastet erhalten.
- **Externe Referenzen & Hybridabgrenzung:** Alpöge (20.11.2026), Sernau / Anthropic (`lsernau/grh-lean@72fead1`, 25.11.2026, „Copyright 2026 Anthropic, PBC“) sowie `openai/math` (ab 24.11.2026) sind strikt getrennt dokumentiert. Siehe [PROVENANCE_AND_AUTHORSHIP.md](PROVENANCE_AND_AUTHORSHIP.md), [RESEARCH_CHRONOLOGY.md](RESEARCH_CHRONOLOGY.md), [PRIORITY_AND_ORIGINALITY.md](PRIORITY_AND_ORIGINALITY.md) und [OPENAI_MATH_COMPARISON.md](OPENAI_MATH_COMPARISON.md).
- **Offener RH-Status:** Der Hybridbeweis (`55e7c15`, `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis`) baut gültig auf `grh-compact@72fead1` auf. Ein eigenständiger RH-Beweis (sowohl `(PT)` am Ursprung `z = 1` im PTATG-Weg als auch die konkrete CM-Realisierung) bleibt weiterhin **streng offen**.
