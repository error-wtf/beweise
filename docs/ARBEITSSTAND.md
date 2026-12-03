# Aufbau und Abnahmekriterien

Stand der Sammlung: 03.12.2026. Diese öffentliche GitHub-Sammlung zeigt [unsere eigenen Beiträge mit direkten Belegen](BEITRAEGE.md). Sie ändert keine Originalrepositorien und deutet eingefrorene SSZ-Forschung nicht um.

**Under construction.** Die Abnahmekriterien unten beschreiben das Archiv und die bisherigen Prüfungen, keinen Abschluss der Forschung. Eine vollständige Quellenkopie kann offene, bedingte oder fehlerhafte Beweisversuche enthalten. Für offene Aussagen folgen Beweise oder Widerlegungen als nachvollziehbare Nachträge, wenn die Belege dafür vorliegen. Ein nicht bestandener Lean-Lauf allein ist keine Widerlegung; eine bedingte Reduktion allein kein Beweis der Zielaussage.

| Ziel | Prüfbarkeit |
|---|---|
| Lokale Fundstellen ohne Zusammenwerfen verschiedener Fassungen | `register/historische-fundstellen.tsv`: Fundstelle plus SHA-256, separat vom Quelltext; Summenabgleich gegen `register/abdeckung.json`. |
| Herkunft, Prüfstatus und Originaldateien | `register/eigene-lean-dateien.json` + Einzelnachweise unter `docs/module/`; nachvollziehbare Trennung von Urheberschaft, Git-Label, mtime und Veröffentlichungsdatum. |
| Alpöge vollständig referenziert, zulässige Texte enthalten | Erstarchiv mit Digest und Register; GNU-TAR-Mitglieder nicht als Quelltext gespiegelt; zulässige Kurzfassungen bytegenau gegen den Upstream-Commit. |
| Wissenschaftliche Grenzen statt „grün“ als Sammelaussage | RH-Replay prüft eingefrorene eigene Quellen gegen gepinnte Bibliotheks-Caches; keine Ableitung einer RH-Lösung, kein SSZ-Physikbeweis. Externe Nachweise separat. |
| Forschungsübersicht und Rohbelege | Der [RH-Forschungsindex](RH-FORSCHUNGSINDEX.md) löst die Verweise des eingefrorenen Graphen auf. [Prüfstatus](PRUEFSTATUS.md) und [historische Kontrollen](RH-KONTROLLEN.md) unterscheiden belegte Typen, alte Ausgaben und neue Replays. |
| Geheimnisse und Privatheit | Privatheit per GitHub API gelesen; keine `.env` im Tree; Gitleaks vor Push; Remote-Ref muss lokalem Commit entsprechen. |

## Gemessene Abdeckung und offene Übergänge

- 299 eigene Lean-Dateien in der thematischen Ablage `eigen/`, 270 byteverschiedene Fassungen. Die fachliche Einordnung und der syntaktische Index erfassen dort 1.104 Deklarationen einschließlich Beispielen, Postulaten und Kontrollen. Das ist keine Zahl kernelgeprüfter Beweise. Der [SSZ-Dateiindex](SSZ-REGISTER.md) und die [verwandten Fassungen](SSZ-VERWANDT-REGISTER.md) schlüsseln die Ergänzungen separat auf.
- Der separate [vollständige Mathverify-Spiegel](MATHVERIFY.md) ergänzt zwei Projekteinstiegsdateien und eine abweichende historische ZIP-Fassung. Die anderen dort enthaltenen 34 Lean-Dateien des aktuellen Projektbaums sind bereits bytegleich in `eigen/` vertreten und keine neuen Beweise.
- 7.921 historische Fundstellen ergeben 2.754 Inhalte. Davon sind 1.871 anhand gleicher Bytes in diesem Repo (273 eigene, 1.598 Kurzfassung einschließlich Dateien außerhalb `src/`). Weitere 5 sind im verlinkten Originalarchiv identifiziert. 878 Inhalte dieser historischen Basis bleiben nur lokal: 595 als ausgelagerte Bibliothekskopien anhand des Pfads und 283 mit offener Zuordnung oder Rechten. Neue Fundstellen außerhalb dieser Basis stehen in den getrennten Registern des [SSZ-Kerns](../register/ssz-provenienz.json) und der [verwandten Quellen](../register/ssz-verwandt.json).
- Der lokale Inhaltsspeicher ist ein bytegebundener Arbeitsstand mit allen 2.754 aufgeführten Hashes; nicht Bestandteil der Git-Historie. Einzelne Fußnoten und externe Literatur der ausgewählten Quelltexte bleiben im Original erhalten. Keine Aussage über ungeöffnete verschachtelte Archive, andere Datenträger oder eine abgeschlossene manuelle Lektüre unklassifizierter Sätze.
- Das Erstarchiv von Alpöge enthält 175.187 Lean-Dateien. Der separate indexierte Fremdstand hat keine Zählbeziehung zu den eigenen Lean-Dateien. Zwei Apache-Kurzfassungen mit 803 + 794 `src/`-Modulen sind die konkret kopierten anwenderseitigen Quellen.

Bei historischem Material ohne Zuordnungs- oder Lizenzfreigabe bleibt die Originaldatei lokal. Das Register weist die Lücke ausdrücklich aus; sie zählt nicht als veröffentlicht oder inhaltlich erklärt.
