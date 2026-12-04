# Änderungen am Archiv

## 04.12.2026 – Forschungszweig Primzahlinversion und Traversal (research/prime-inversion-traversal)

- Neunzehn Forschungsmodule mit 82 kernel-geprüften Deklarationen (Nanoda-Replay, nur propext, Classical.choice, Quot.sound): exakte Transport-, Rechteck- und Stützenidentitäten, ggT-Zerlegung samt endlicher Summenbijektion, Koeffizientenstruktur von μ∗μ, Paritäts- und Vaughan-Identität, Diagonal/Rest-Faktorisierung, Fourier-Walk, Traversal-Uhr, Erst- und Zweite-Ordnungs-Kegelgesetze. Prüfstand, Kontrollprotokoll und die Nanoda-Quittung liegen unter `forschung/`. Die vollständige Faltungs- und Producerfrage (RH) und die Herkunft der Ξ-Wirkung (SSZ) bleiben offen; kein Vollbeweis beansprucht.
- Quellenkontrolle gegen die archivierten Definitionen mit dokumentierten Korrekturen: Region der früheren Boxwerte, kubikfreier Träger von μ∗μ (n = 4 trägt +1), Mellin-Konvention und Koeffizient K̂(ρ−1)/ζ′(ρ)², Schrittreihenfolge des Referenz-Walks (S∘C) mit korrigiertem Vorzeichen der Korrektur zweiter Ordnung, Energie-Impuls-Tensor-T₀₀ mit ω²f². Historische Läufe bleiben in `forschung/belege/kontrollen.txt` und sind als überholt markiert.
- Maschinell erzeugtes Modulregister `forschung/REGISTER.md` aus Quittung und Replay-Liste (`tools/build_research_register.py --check` im Release-Tor) mit Gegenprobentests (`tests/test_research_register.py`): geänderte Quellbytes, Replay-/Quittungs-Drift, veraltete Zählung im Prüfstand und veraltete Registerseite werden abgewiesen.
- Manifestgenerator `tools/build_manifest.py` mit den Ausschlussregeln des Prüfers und Read-back; README verlinkt das Register.

## Öffentliche Forschungsübersicht

- README stellt sechs eigene Beiträge von Carmen Casu und Lino Casu vor. Die neue Beitragsseite verbindet eigene Aussagen mit Satzsignaturen, Axiomen, Replays oder den Intervallprotokollen und zeigt ihre Grenzen. Fremde Arbeit bleibt getrennt.
- Der Archivcheck verlangt die Übereinstimmung der Beitragsseite mit den ausgewählten Quellen und Belegen. Dazu gehören die Bindung an die exakte Quellfassung und der Nachweis der angegebenen Axiomabfrage.

## 03.12.2026 – SSZ-verwandte Beweise und Archivnachtrag

- SSZ-verwandte Mathematik, fachliche Gegenproben sowie Prüf- und Abschlusslogik nach dokumentiertem Bezug erschlossen. Dieselben Bytes werden verknüpft; historische Varianten bleiben getrennt.
- Vier Quellreplays und 15 transitive Axiomabfragen belegt. Der erste Rindler-Readback hatte einen Parserfehler bei einem mehrzeiligen Axiomblock; korrigiert an den unveränderten Logs, ohne Quell- oder Buildänderung.
- Zuvor ausgesparten großen SSZ-TAR und eine zusätzliche Ebene in den TAR-Eltern geprüft. Keine neue Lean-Bytefassung innerhalb dieser TAR-Nachprüfung.

## 03.12.2026 – SSZ-Quellen und Beweise

- SSZ-Systematik mit Leseführung, Einzelnachweisen und Hashregister für aktuelle und historische Lean-Fassungen ergänzt. Keine Vermengung mit RH und keine Änderung der SSZ-Originaldateien.
- Historische D/N-/Rang-Ausgaben und den neuen, separat quittierten Portal-V2-Lauf hinzugefügt. Nicht erneut gerechnete Fassungen, offene Aussagen und Kontrollen sind getrennt ausgewiesen.

## 03.12.2026 – Dokumentation, Belegzuordnung und Archivcheck

- Prüfstatus je Dateifassung mit direkten Links zu Quittungen, Rohlogs und vorhandenen Theorem-Typen. Derselbe Dateiname genügt nicht zur Zuordnung; übereinstimmende Bytes übertragen nicht automatisch den Build-Kontext.
- Leseführung für RH/Volterra, Mellin/arithmetische Produzenten, Green-Gegenbeispiele, SSZ/Mathverify und externe RH/GRH-Arbeit. Der lesbare Forschungsindex gibt den eingefrorenen RH-Graphen wieder; er entscheidet nicht über offene Aussagen.
- Historisches Green-Paket samt Belegskripten ergänzt. Die Wiederholung der beiden Skripte ergibt bytegleiche Rohlogs. Zwölf weitere historische Kontrollprotokolle mit Herkunft und Beleggrenzen dokumentiert; dadurch sind sämtliche Quellen-/Belegangaben des RH-Graphen aufgelöst. Kein neuer RH-Beweis, keine neue physikalische Modellbehauptung.
- Gemeinsamer schreibfreier Archivcheck. Ein Wegfall der verpflichtenden RH-Quittung oder einer Modulzeile kann nicht mehr als grüne Teilmenge durchgehen. Kontrollen mit manipulierten Quittungen bleiben auf temporäre Kopien beschränkt.

## 03.12.2026 – Status und Mathverify-Spiegel

- Archiv und eigene Forschung als „Under construction“ gekennzeichnet. Vollständigkeit des Mathverify-Quellspiegels bedeutet keinen Abschluss der Beweise.
- Aktuellen Mathverify-Projektbaum mit Einstiegsdateien, ursprünglichen Pins, älterer ZIP-Fassung und getrennten Build-/Axiomstatus aufgenommen. Fehlerhafte Fassungen blieben unverändert.

## 03.12.2026 – Erster Archivstand

- Eigenes Material nach Forschungssträngen geordnet, Historieregister, SHA-Manifest und Reproduktionsquittungen aufgenommen.
- Lizenzierte Alpöge-/Sernau-Überarbeitungen unverändert mit Upstream-Lizenzhinweisen übernommen. Das unlizenzierte Erstarchiv bleibt eine mit SHA-256 gebundene externe Quelle.
