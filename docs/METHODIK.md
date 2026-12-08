# Beweise und Grenzen lesen

## Eigene Riemann-Linie

Bei der eigenen Volterra-Forschung ist die offene Aussage die analytische Kontrolle des konkreten Xi- bzw. Jump-Produzenten im ganzen relevanten Gebiet. Eine Lean-Implikation `P → RiemannHypothesis` beweist RH nicht ohne `P`. Eine Äquivalenz kann sogar zeigen, warum `P` ebenso schwer ist; `rightLocalFloor_iff_RH` ist ein solcher Wegweiser. Das `LogPole`-Argument schließt eine lokale Untergrenze am Nullstellen-Pol aus, setzt die Untergrenze für den echten Produzenten aber nicht selbst durch. Dieser Befund ist logisch unabhängig davon, dass die externe Alpöge-Linie andere Methoden erfolgreich formalisiert hat.

Bei Mellin-Beweisen zuerst die Konvergenzdomäne lesen. Absolute Summierbarkeit erlaubt wohldefinierte Summen-/Integralwechsel. Die Identität für das Eulergebiet und ihre analytische Fortsetzung in eine größere Domäne sind zwei Schritte. Die Theta-Mellin-Beweise kontrollieren Endpunkte und Fortsetzung, wobei Äquivalenzen zur Nichtverschwindung keine globale Nichtverschwindung liefern. Bei der kausalen Faltung dürfen Paare außerhalb der Stütze nur aufgrund der konkreten Indikatorfunktion verschwinden, nicht indem man ein rückwärts orientiertes Intervall integral mit Null identifiziert.

Bei Haar-, Laguerre- und Fourier-Zusammenhängen sind endliche algebraische Identitäten, metrische Normschranken und Grenzübergänge getrennt. Das Parseval-Lemma ist keine Auslöschungsschätzung für Möbius-Gewichte. Eine über ein langes Fenster gemittelte Größe liefert ohne zusätzlichen Transfer kein kurzes Fensterbudget. [Forschungsstand](../quellen/riemann-forschung/CURRENT_STATE.md), [Beweisgraph](../quellen/riemann-forschung/PROOF_GRAPH.json), [offene Verpflichtungen](../quellen/riemann-forschung/PROOF_OBLIGATIONS.yaml).

## Separat: SSZ und mathematische Hilfsresultate

Schur- und Sylvester-Identitäten reduzieren quadratische Formen unter exakt angegebenen Vorzeichen- und Invertibilitäts-Voraussetzungen. Eine Modellidentität sagt nichts über die Einsetzung eines bestimmten physikalischen Hintergrunds, wenn die Bindung an dessen Wirkung fehlt. Formalisierte Koeffizienten eines Ansatzes sind nicht automatisch eine empirische Messung; verschiedene Entwicklungsstände werden nicht vereinheitlicht. Ein nicht verschwindender algebraischer Term kann eine spezielle Gleichsetzung widerlegen, aber nicht aus sich heraus eine neue Dynamik bestimmen. Entsprechend gelten für die neuere SSZ-Forschungslinie ([Innere Segmentierung](../forschung/ssz/traversal-uhr/INNERE_SEGMENTIERUNG.md)) explizite Gegenkontrollen: Eine algebraische Lorentzfaktor-Faktorisierung von Sagnac-Umlaufzeiten schließt die Galilei-Akustik nicht aus; am endlichen Referenzwalk sind Stromrate ($D_{\text{Strom}}$), transversale Kohärenz gemischter Zustände ($D_\perp$), Massenkopplungs-Frequenzrate ($D_{\text{gap}}$) und integrierte mitbewegte Phase ($\mathcal{L}/\theta$) getrennte mathematische Größen; und bedingte Eindeutigkeitssätze (wie $dE = v\,dp \Rightarrow S=\gamma$) belegen nicht die physikalische Herkunft ihrer Prämissen. Die SSZ-Bibliothek liefert keine Prämissen für die RH-Linie; gleichnamige algebraische Methoden werden nicht als geteilte Beweisabhängigkeit behandelt.

## Status lesen

| Status | Konkrete Bedeutung |
|---|---|
| `BUILT` / frischer Replay | Gepinnter Lean hat die jeweilige kopierte Quelldatei neu elaboriert. Die ausgegebenen transitiven Axiome und die Quelle stehen in der Quittung; die Bibliotheken wurden aus vorhandenen gepinnten Caches geladen. |
| Nanoda-Kernelprüfung (`forschung/`) | Jedes Modul des Forschungszweigs wird mit Lean `v4.35.0-rc4` gegen gepinnte Mathlib-Oleans gebaut, per `leanexport` exportiert und vom unabhängigen Kernel `nanoda_bin` mit `unpermitted_axiom_hard_error` ausschließlich auf `propext`, `Classical.choice` und `Quot.sound` geprüft ([Quittung](../forschung/belege/nanoda.json), [Register](../forschung/REGISTER.md)). |
| Negativkontrolle | Ein absichtlich eingeführtes Axiom hinter einer Zwischen-Deklaration muss im Axiom-Audit auftauchen. Lean darf es als Postulat akzeptieren; das Archiv darf es nicht als erbrachten Satz anerkennen. |
| Bedingt / historisch | Die Lean-Signatur begrenzt, worüber gesprochen wird. Historische Nachweise werden nicht automatisch auf gleiche Dateinamen oder leicht geänderte Bytes übertragen. |
| Nicht neu geprüft | Quelle oder Register vorhanden, kein frischer `BUILT`-Nachweis dieser Datei. „Noch nicht geprüft“ ist keine mathematische Widerlegung. |
| Extern nachgeprüft | Ein benannter Dritter hat die referenzierte Edition mit dokumentierten Werkzeugen geprüft. Dieser Befund ist nicht unser eigener Lauf. |

Die Modulseiten zitieren exakte Dateistände und geben zu jeder erkannten Deklaration eine Fundstelle, Signatur und Hinweise zum Beweisskript. Der syntaktische Index erkennt nicht alle über Makros erzeugten oder anonymen Deklarationen und ersetzt keine Lean-Umgebungsabfrage oder ausführliche mathematische Einzelbegutachtung.
