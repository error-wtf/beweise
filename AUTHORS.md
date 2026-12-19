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
