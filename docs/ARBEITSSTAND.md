# Aufbau und Abnahmekriterien

Stand der Sammlung: 03.12.2026. Abgrenzung: private GitHub-Sammlung, keine Änderung der Originalrepositorien, keine Neuinterpretation eingefrorener SSZ-Forschung.

| Ziel | Prüfbarkeit |
|---|---|
| Lokale Fundstellen ohne Zusammenwerfen verschiedener Fassungen | `register/historische-fundstellen.tsv`: Fundstelle plus SHA-256, separat vom Quelltext; Summenabgleich gegen `register/abdeckung.json`. |
| Herkunft, Prüfstatus und Originaldateien | `register/eigene-lean-dateien.json` + Einzelnachweise unter `docs/module/`; nachvollziehbare Trennung von Urheberschaft, Git-Label, mtime und Veröffentlichungsdatum. |
| Alpöge vollständig referenziert, zulässige Texte enthalten | Erstarchiv mit Digest und Register; GNU-TAR-Mitglieder nicht als Quelltext gespiegelt; zulässige Kurzfassungen bytegenau gegen den Upstream-Commit. |
| Wissenschaftliche Grenzen statt „grün“ als Sammelaussage | RH-Replay prüft eingefrorene eigene Quellen gegen gepinnte Bibliotheks-Caches; keine Ableitung einer RH-Lösung, kein SSZ-Physikbeweis. Externe Nachweise separat. |
| Geheimnisse und Privatheit | Privatheit per GitHub API gelesen; keine `.env` im Tree; Gitleaks vor Push; Remote-Ref muss lokalem Commit entsprechen. |

## Gemessene Abdeckung und offene Übergänge

- 138 eigene Lean-Dateien im Repo, 109 byteverschiedene Fassungen. Die fachliche Einordnung und der syntaktische Index erfassen 631 Deklarationen einschließlich Beispielen, Postulaten und Kontrollen. Keine Gleichsetzung mit 631 kernelgeprüften Beweisen.
- 7.921 historische Fundstellen ergeben 2.754 Inhalte. Davon sind 1.707 anhand gleicher Bytes in diesem Repo (109 eigene, 1.598 Kurzfassung einschließlich Dateien außerhalb `src/`). Weitere 5 sind im verlinkten Originalarchiv identifiziert. 1.042 Inhalte bleiben nur lokal: 595 als ausgelagerte Bibliothekskopien anhand des Pfads und 447 wegen nicht geklärter Zuordnung oder Rechte.
- Der lokale Inhaltsspeicher ist ein bytegebundener Arbeitsstand mit allen 2.754 aufgeführten Hashes; nicht Bestandteil der Git-Historie. Einzelne Fußnoten und externe Literatur der ausgewählten Quelltexte bleiben im Original erhalten. Keine Aussage über ungeöffnete verschachtelte Archive, andere Datenträger oder eine abgeschlossene manuelle Lektüre unklassifizierter Sätze.
- Das Erstarchiv von Alpöge enthält 175.187 Lean-Dateien. Der separate indexierte Fremdstand hat keine Zählbeziehung zu den eigenen 138 Dateien. Zwei Apache-Kurzfassungen mit 803 + 794 `src/`-Modulen sind die konkret kopierten anwenderseitigen Quellen.

Bei historischem Material ohne Zuordnungs- oder Lizenzfreigabe bleibt die Originaldatei lokal. Das Register weist die Lücke ausdrücklich aus; sie zählt nicht als veröffentlicht oder inhaltlich erklärt.
