# Leitfaden für den semantischen Abdeckungsaudit

Stand 10. Dezember 2026. Werkzeug: [tools/check_coverage.py](../../tools/check_coverage.py). Einheiten:
[EINHEITEN.json](EINHEITEN.json).

## Worum es geht

Für jede Aussage (Claim) eines Manuskripts wird festgehalten, was das Manuskript mathematisch behauptet, ob der
Beweis im Manuskript trägt, und ob dafür ein formaler Beweis in Lean existiert, der **dieselbe Aussage in derselben
Stärke** beweist. Eine Zahlengleichheit, ein Spezialfall, eine schwächere Folgerung oder ein Zwischenschritt ist kein
formaler Beweis der Manuskriptaussage.

Verbindliche Weisungen des Nutzers (10.12.2026): keine trivialen Ersatztheoreme; keine abgeschwächten Aussagen als
Beweis; keine Umbenennung offener Probleme in bewiesene Resultate; keine künstlichen Erfolgszahlen; offene und
widerlegte Aussagen bleiben als solche registriert; Carmens ursprüngliche SSZ, ihre Urheberschaft und ihre
wissenschaftliche Intuition sind zu bewahren.

## Verbindliches Integritätsgate

Jede neue oder geänderte Audit-Einheit wird zusätzlich gegen das [achtteilige Integritätsregelwerk](../../docs/SCIENTIFIC_INTEGRITY.md) geprüft. Das Review-Dokument und das maschinenlesbare Goldset enthalten für jedes Prinzip Status, Severity P0–P2, Evidenzstufe L0/L1/L2, konkrete Fundstelle und Maßnahme. Offene P0/P1-Befunde blockieren `verified`; begründete Nichtanwendbarkeit wird als solche dokumentiert und nicht als empirischer Erfolg gezählt.

## Rollen

| Rolle | Wer | Aufgabe | Schreibt |
|---|---|---|---|
| Auditor | ein frischer, eigenständiger Arbeiter je Einheit | liest Manuskript und Beweise vollständig, erfasst jede Aussage, ordnet Lean-Sätze zu | `forschung/abdeckung/claims/<EINHEIT>.json` |
| Gegenprüfer | ein anderer frischer Arbeiter | prüft jede Aussage nach, sucht übersehene Sätze, beurteilt jede Zuordnung selbst; verändert die Auditdatei nicht | `forschung/abdeckung/gegenpruefung/<EINHEIT>.json` |
| Werkzeug | `tools/check_coverage.py` | löst jede Lean-Angabe im Typprotokoll des strikten Replays auf, belegt die Verifikation, erzwingt widerspruchsfreie Angaben, erzeugt die Berichte | `forschung/abdeckung/geprueft/` und die Berichte |

Der Auditor und der Gegenprüfer dürfen einander Ergebnisse nicht abschreiben. Der Gegenprüfer bildet sein Urteil
aus Manuskript und Lean-Quellen selbst und nennt bei jeder Abweichung die Stelle.

## Was zu erfassen ist

1. Jede Definition eines mathematischen Objekts, die später in Aussagen verwendet wird.
2. Jeden Satz, jedes Lemma, jede Proposition, jedes Korollar – auch wenn der Beweis fehlt oder falsch ist.
3. Jede nummerierte oder unnummerierte Behauptung im Fließtext mit mathematischem Inhalt.
4. Gegenmodelle und Ausschlusssätze.
5. Vermutungen, offene Fragen, „nächste Auswahlfragen".
6. Physikalische Annahmen und Postulate (zum Beispiel Messgewichtung, Randbedingungen).
7. Interpretationen und Zahlenrechnungen, sofern sie eine mathematische Aussage stützen; reine Erzählung nicht.

Nicht erfasst werden: Titel, Literaturverzeichnisse, Danksagungen, reine Verweise auf andere Manuskripte ohne eigene
Aussage, Abbildungsbeschriftungen ohne eigenen Inhalt.

## Aufbau der Auditdatei

`forschung/abdeckung/claims/<EINHEIT>.json`, UTF-8, gültiges JSON:

```json
{
  "schema_version": 1,
  "einheit": "D016",
  "titel": "<Titel aus EINHEITEN.json>",
  "quelle": {"text": "<text.pfad aus EINHEITEN.json>", "sha256": "<text.sha256 aus EINHEITEN.json>"},
  "auditor": {"roll": "Auditor", "arbeitszeit": "2026-12-10T13:00:00Z", "bemerkung": ""},
  "claims": [ ],
  "vollstaendigkeit": {"saetze_gezaehlt": 0, "erfassungsregel": "", "begruendung": ""},
  "offene_fragen": [ ],
  "nachtraege_koordination": [ ]
}
```

Freiwillig ist `nachtraege_koordination`: eine Liste von `{"datum": "…", "art": "…", "text": "…"}` für Änderungen, die die
Koordination nach dem Audit an der Datei vorgenommen hat (zum Beispiel die Umstellung der Zeilenzählung am 10.12.2026).
Inhaltliche Berichtigungen gehören dagegen in `aenderungen` der Aussage, mit Herkunft.

Je Aussage ein Eintrag in `claims`, in der Reihenfolge des Manuskripts, mit fortlaufender Nummer
`<EINHEIT>-C001`, `-C002` … (Nummern bleiben für immer stabil und werden nie wiederverwendet):

| Feld | Inhalt |
|---|---|
| `id` | `<EINHEIT>-Cnnn` |
| `art` | `DEFINITION`, `THEOREM`, `LEMMA`, `COROLLARY`, `PROPOSITION`, `CLAIM` (Behauptung im Text), `COUNTERMODEL`, `CONJECTURE`, `QUESTION`, `PHYSICAL_ASSUMPTION`, `INTERPRETATION`, `NUMERICS`, `NOTATION`, `EXAMPLE`, `OTHER` |
| `fundstelle` | `{"zeile_von": 20, "zeile_bis": 22, "marke": "Abschnitt 4, Satz 3"}` – Zeilen der Textgrundlage, gezählt wie in Editoren und `grep -n` (Zeilenumbrüche; bei pdftotext-Auszügen zählt das Seitentrennzeichen am Kopf einer neuen Seite nicht mit) und wie `zeilen` in EINHEITEN.json |
| `zitat` | zusammenhängender, wörtlicher Ausschnitt aus der Textgrundlage (20 bis 600 Zeichen), innerhalb der genannten Zeilen |
| `aussage` | präzise Wiedergabe dessen, was behauptet wird: Objekte, Voraussetzungen, Aussage in voller Stärke |
| `status_mathematik` | siehe unten |
| `beleg_mathematik` | bei `PROVEN_ANALYTIC`: wo der Beweis steht und warum er trägt; bei `REFUTED`: das Gegenargument oder Gegenmodell; bei `CONDITIONAL`: die Bedingung; bei `OPEN`: warum offen |
| `abdeckung` | `FULLY_FORMALIZED`, `PARTIALLY_FORMALIZED`, `NOT_FORMALIZED`, `NOT_APPLICABLE` |
| `lean` | Liste von `{"name": "<vollständiger Lean-Name>", "beziehung": "<Beziehung>", "erklaerung": "<Begründung>"}`; leer, wenn kein Bezug |
| `luecke` | bei `PARTIALLY_FORMALIZED` und `NOT_FORMALIZED`: was ein formaler Beweis zusätzlich leisten müsste (Objekte, Schritte, Stärke) |
| `status_physik` | `REFERENCE_MODEL`, `CONSISTENT`, `TENSION`, `CONTRADICTION`, `UNTESTED`, `NOT_APPLICABLE` |
| `beleg_physik` | bei jedem Status außer `NOT_APPLICABLE` und `UNTESTED`: Vergleich mit der etablierten Physik, mit Bezugsgröße |
| `haengt_ab` | Liste von Aussagenummern derselben Einheit, auf denen die Aussage aufbaut (optional) |
| `seite` | Seitenzahl im Dokument bei PDF-Grundlagen (optional, ganze Zahl) |
| `gleichung` | Nummer oder kurze Wiedergabe der Gleichung, falls die Aussage eine ist (optional) |
| `voraussetzungen` | Liste der Voraussetzungen der Aussage, einzeln (optional; die Angabe dient der Coverage-Zeile und ersetzt nicht `aussage`) |

Aufbau und Wertebereiche sind zusätzlich in [CLAIM_SCHEMA.json](CLAIM_SCHEMA.json) festgehalten (JSON Schema 2020-12 für
Auditdatei, Gegenprüfungsdatei und Coverage-Zeile); `tests/test_claim_schema.py` gleicht die Wertebereiche mit dem Werkzeug ab.

### Mathematischer Status (unabhängig von Lean)

| Wert | Bedeutung |
|---|---|
| `PROVEN_ANALYTIC` | Das Manuskript enthält einen Beweis, den der Auditor Schritt für Schritt nachvollzogen hat. Eine Behauptung ohne Beweis ist nie `PROVEN_ANALYTIC`. |
| `OPEN` | als offen, Vermutung oder Frage dargestellt, oder ohne Beweis behauptet |
| `REFUTED` | widerlegt (durch Gegenmodell im Manuskript oder durch ein vom Auditor geprüftes Gegenargument in `beleg_mathematik`) |
| `CONDITIONAL` | gilt nur unter einer im Manuskript genannten, aber nicht bewiesenen Voraussetzung |
| `NUMERICAL_ONLY` | nur numerisch oder für endlich viele Fälle geprüft |
| `PHYSICAL_POSTULATE` | physikalische Annahme, kein mathematischer Satz |
| `DEFINITION` | definiert ein Objekt, bedarf keines Beweises |
| `UNKLAR` | der Auditor konnte es nach ehrlicher Prüfung nicht entscheiden; Grund in `beleg_mathematik` |
| `NOT_APPLICABLE` | keine mathematische Aussage, die eines Beweises fähig ist; nur zulässig bei `INTERPRETATION`, `NOTATION`, `QUESTION`, `PHYSICAL_ASSUMPTION` |

`PROVEN_ANALYTIC` bezieht sich auf die Tragfähigkeit des Arguments im Manuskript, nicht auf die formale
Verifikation. Ein „folgt“, „damit“, „daher“ oder „gilt“ ohne ausgeführte Schritte ist keine Herleitung: Die Aussage
ist dann nicht `PROVEN_ANALYTIC`, sondern `OPEN` (oder `CONDITIONAL`, wenn sie von einer anderen unbewiesenen Aussage
abhängt). Ob der Auditor die Behauptung für sich als zutreffend nachgerechnet hat, gehört in `beleg_mathematik` und
ändert den Status nicht. Ob die Aussage außerdem formal bewiesen ist, zeigt allein die Abdeckung.

**Erfahrung aus den Gegenprüfungen vom 10.12.2026 (V15-Kapitel, V16, V19, V20, V22, V23, V24).** Die Auditoren dieser sieben Einheiten führten
64 Aussagen als `PROVEN_ANALYTIC` (V15-Kapitel: 6, V16: 19, V19: 7, V20: 9, V22: 11, V23: 10, V24: 2); die Gegenprüfer stuften 45 davon zurück
(19 auf `OPEN`, 26 auf `CONDITIONAL`). In V16 trug keine dieser 19 Aussagen im Manuskript eine ausgeführte Herleitung. In V20 führte der Auditor außerdem
17 Abgrenzungs- und Deutungssätze als `PHYSICAL_POSTULATE`; sie sind `NOT_APPLICABLE`. In V16, V20 und V23 fanden die Gegenprüfer vier Aussagen mit
eigenem mathematischem Gehalt, die kein Eintrag erfasste (ein Integralwert, ein „denn”-Satz, eine Identität, eine Tabellenbeobachtung). Typische
Muster, die keine Herleitung sind:
- Eine Ergebnisgleichung steht im Text, die Substitutionen oder Zwischenschritte aber nur in der Nachrechnung des
  Auditors („ergibt … und daher“).
- „Somit genau bei“ nach einer Rechnung, die nur die Hinrichtung trägt; die Rückrichtung braucht einen nicht
  genannten Schritt.
- Eine Abschätzung mit einer Ungleichung, die das Manuskript nirgends nennt (zum Beispiel arithmetisch-geometrisches
  Mittel).
- Eine Herleitung, die auf einer anderen Aussage desselben Manuskripts steht, die dort nur behauptet ist
  (dann `CONDITIONAL` für die abhängige Aussage).
- Ein begründender Nebensatz („denn …“, „denn … heben … exakt auf“) mit eigenem mathematischen Gehalt ist eine eigene Aussage und
  kein Anhang des Satzes, den er begründet.
Keine Herleitung ist auch eine Abgrenzung: Einordnungs- und Deutungssätze sind `NOT_APPLICABLE`, nicht `PHYSICAL_POSTULATE`;
`PHYSICAL_POSTULATE` bleibt für Annahmen, die das Modell setzen (Metrik, Sättigungsprinzip).
Eine Aussage ist nur dann `PROVEN_ANALYTIC`, wenn jeder Schritt im Manuskript steht oder eine unmittelbare
Buchführung ist (Einsetzen, Zusammenfassen, Umstellen). Rechne zur Probe umgekehrt: Welchen Schritt müsste ein
Lesender selbst finden? Findet er einen, ist die Aussage nicht bewiesen.
**Der Beleg muss zum Status passen.** Bei `OPEN` nennt `beleg_mathematik` den Grund (und welche Herleitung im Manuskript
fehlt), bei `CONDITIONAL` die Bedingung. Wird eine Aussage in der Gegenprüfung herabgestuft, ist der Beleg mitzufassen;
`check_coverage.py` weist seit dem 10.12.2026 einen Eintrag ab, der nach der Herabstufung noch den Beleg eines geführten
Beweises trägt. Solche Einträge werden in eigener Nacharbeit gefasst; die Fassung steht in `aenderungen` mit der
Herkunft der Nacharbeit.

**Die Achsen sind getrennt.** Der mathematische Status sagt, ob das *Manuskript* beweist; die Abdeckung sagt, ob *Lean*
beweist. Eine im Manuskript nur behauptete Aussage (`OPEN`), für die ein exakter, kernelgeprüfter Lean-Satz existiert,
ist daher `FULLY_FORMALIZED` – die formale Beweisführung schließt dann eine Lücke des Manuskripts. Der Auditor darf den
mathematischen Status nicht anheben, um die Abdeckung zu rechtfertigen, und nicht senken, um eine exakte Zuordnung zu
vermeiden. Die Berichte zählen die Fälle „nur in Lean bewiesen“ gesondert aus.

### Beziehung zwischen Manuskriptaussage und Lean-Satz

Der zitierte Name muss vollständig sein und genau so im Typprotokoll des strikten Replays stehen
(`forschung/belege/replay-20261211/typen/`, lesbar aufbereitet je Gruppe im Arbeitsbereich unter `lean/typen/`).
Der Auditor liest den Lean-Quelltext (`forschung/ssz/…`) und die dortigen Definitionen, nicht nur den Typ.

Definitionen (`def`, `structure`, `abbrev`, `class`, `inductive`, `instance`) stehen nicht im Typprotokoll, das nur
Theoreme führt. Sie sind gleichwohl zitierbar: mit ihrem vollständigen Namen (Namensraum plus Name, aus dem Quelltext
abzulesen). Das Werkzeug belegt sie über die strikt kompilierte Quelldatei (Zeile und Hash); Nanoda ist auf sie nicht
anwendbar. Für eine Aussage mit `art` `DEFINITION` heißt `EXACT`: Lean definiert dasselbe Objekt auf dieselbe Weise;
weicht die Definition ab, ist die Beziehung `DIFFERENT` mit Angabe der Abweichung.

| Wert | Bedeutung |
|---|---|
| `EXACT` | Der Lean-Satz sagt in gleicher Stärke und gleichem Inhalt dasselbe wie die Manuskriptaussage, und die Lean-Definitionen der beteiligten Objekte geben die Definitionen des Manuskripts wieder. |
| `WEAKER` | Der Lean-Satz ist schwächer: Spezialfall, schwächere Folgerung, zusätzliche Voraussetzungen, nur eine Zahlengleichheit oder ein Instanzbeispiel. |
| `STRONGER` | Der Lean-Satz beweist mehr als die Manuskriptaussage. |
| `PART` | Der Lean-Satz deckt einen Schritt oder ein Hilfsresultat des Manuskriptarguments, nicht die Aussage selbst. |
| `DEFINITION_ONLY` | Lean definiert die Objekte, beweist aber nichts über die Aussage. |
| `PREREQUISITE_ONLY` | Lean beweist eine Vorüberlegung (etwa eine allgemeine Mathlib-Aussage), aus der die Aussage im Manuskript gefolgert wird. |
| `NOTATION_ONLY` | Nur Schreibweise oder Nummerierung ist formalisiert. |

**Eine konkrete Zahlengleichheit ist nie `EXACT` für einen allgemeinen Satz.** Sie heißt `WEAKER` oder `PART`.
Ist unklar, ob die Lean-Objekte die Manuskriptobjekte sind, ist die Beziehung nicht `EXACT`; die Abweichung steht in
`erklaerung`.

### Abdeckung

| Wert | Regel |
|---|---|
| `FULLY_FORMALIZED` | mindestens ein `EXACT`-Satz, der kernelgeprüft ist. Das Werkzeug prüft das nach. Zulässig bei `PROVEN_ANALYTIC`, `DEFINITION`, `OPEN`, `CONDITIONAL` und `NUMERICAL_ONLY`; nicht bei `REFUTED`, `UNKLAR`, `PHYSICAL_POSTULATE`, `NOT_APPLICABLE`. Eine `EXACT`-Zuordnung mit kernelgeprüftem Satz erzwingt diesen Wert. |
| `PARTIALLY_FORMALIZED` | Lean-Bezug vorhanden, aber kein `EXACT`. `luecke` ist Pflicht. |
| `NOT_FORMALIZED` | kein Lean-Bezug. `luecke` ist Pflicht. |
| `NOT_APPLICABLE` | keine mathematische Aussage, die eines Beweises fähig ist (Interpretation, physikalische Erzählung, Frage, Notation). Für `DEFINITION` nicht zulässig: Eine Definition ist formalisierbar, sobald ihre Objekte in Lean definiert sind (`FULLY_FORMALIZED`), andernfalls `NOT_FORMALIZED` (mit der Lücke, welche Objekte fehlen). |

### Physikalischer Status

`REFERENCE_MODEL` (in etablierten Referenzmodellen genau so verwirklicht), `CONSISTENT` (damit verträglich),
`TENSION` (weicht ab oder ist spannungsgeladen), `CONTRADICTION` (widerspricht), `UNTESTED` (keine Vergleichsgrundlage
im Manuskript und vom Auditor nicht geprüft), `NOT_APPLICABLE` (reine Mathematik). Keine Behauptung über die
Physik ohne benannte Vergleichsgröße.

## Pflichten des Auditors

- Manuskript vom ersten bis zum letzten Satz lesen, einschließlich der Beweise und Anhänge.
- Zitate wörtlich aus der Textgrundlage übernehmen (bei TeX: aus der TeX-Datei; bei PDF: aus der extrahierten
  Textdatei, die Mathematik selbst anhand des PDFs prüfen).
- Keinen Lean-Namen aus dem Gedächtnis angeben: jeden Namen aus dem Typprotokoll abschreiben.
- Unsicherheit offen als `UNKLAR` kennzeichnen und den Grund nennen. Niemals raten.
- Keine Aussage weglassen, weil sie unbequem ist; keine Aussage aufwerten.
- In `vollstaendigkeit` angeben, wie gezählt wurde und warum keine Aussage fehlt. `saetze_gezaehlt` muss der Zahl der
  Einträge mit Satzart (`THEOREM`, `LEMMA`, `COROLLARY`, `PROPOSITION`, `CLAIM`) entsprechen.
- Keine privaten Dateien öffnen; nur die Textgrundlage, die Lean-Quellen und Quellen im Repo `beweise` verwenden.
- Vor dem Ende: `cd /home/error/Dokumente/beweise && python3 -IB tools/check_coverage.py <EINHEIT>` muss
  `COVERAGE_OK` melden. Dieser Aufruf schreibt nur die geprüfte Fassung `forschung/abdeckung/geprueft/<EINHEIT>.json`;
  die Gesamtberichte erzeugt der Koordinator aus allen Einheiten.

## Pflichten des Gegenprüfers

`forschung/abdeckung/gegenpruefung/<EINHEIT>.json`:

```json
{
  "einheit": "D016",
  "pruefer": {"roll": "Gegenprüfer", "arbeitszeit": "2026-12-10T14:00:00Z"},
  "gesamteurteil": "VOLLSTAENDIG",
  "urteil": {"D016-C001": {"entscheidung": "BESTAETIGT", "kommentar": ""}},
  "saetze_uebersehen": [ ],
  "offene_punkte": [ ]
}
```

- Der Gegenprüfer **verändert die Auditdatei nicht**. Seine Erkenntnisse stehen allein in der Gegenprüfungsdatei;
    Berichtigungen trägt die Koordination in die Auditdatei ein, mit Herkunft. So bleibt nachvollziehbar, wer was
    geändert hat.
- `entscheidung` je Aussage: `BESTAETIGT` (Zitat, Fundstelle, Art, mathematischer Status, Abdeckung und jede
  Lean-Zuordnung sind beim eigenen Nachlesen bestätigt), `KORRIGIERT` (eine Angabe ist zu berichtigen; Feld
  `korrektur`: Liste von `{"feld": "abdeckung", "bisher": "…", "berichtigt": "…", "quelle": "…stelle"}`) oder
  `WIDERSPRUCHEN` (kann eine Angabe nicht bestätigen und nicht eindeutig berichtigen; Grund im `kommentar`).
  `berichtigt` ist immer der vollständige neue Wert des Feldes; bei `fundstelle` und `lean` als Objekt beziehungsweise
  Liste (zum Beispiel `{"zeile_von": 305, "zeile_bis": 313, "marke": "…"}` oder die ganze Lean-Liste mit geänderter
  `beziehung` des einen Eintrags), nicht eine Beschreibung in Worten. Ändert der Gegenprüfer den mathematischen Status,
  führt er `beleg_mathematik` mit (bei `OPEN` die im Manuskript fehlende Herleitung, bei `CONDITIONAL` die Bedingung).
- `saetze_uebersehen`: Aussagen des Manuskripts ohne Eintrag, jeweils mit `fundstelle`, `zitat` und einem Vorschlag
  (`vorschlag`: Objekt mit `art`, `aussage`, `status_mathematik`, `beleg_mathematik`, `abdeckung`, `luecke`, `haengt_ab`,
  `lean`, `status_physik`). Die Koordination trägt sie mit fortlaufender Nummer nach.
- `gesamteurteil`: `VOLLSTAENDIG` (keine Lücke, keine Unstimmigkeit), `LUECKENHAFT`, `FEHLERHAFT`.
- Jede `EXACT`-Zuordnung selbstständig am Lean-Quelltext und an den Definitionen nachprüfen; jede als bewiesen
  (`PROVEN_ANALYTIC`) geführte Aussage am Beweis im Manuskript.
- Vor dem Ende: `cd /home/error/Dokumente/beweise && python3 -IB tools/check_coverage.py --check <EINHEIT>` muss
  `COVERAGE_OK` melden.

## Was das Werkzeug prüft

Aufbau und Wertebereiche aller Felder; lückenlose, geordnete Nummern; Zitat Wort für Wort in der Textgrundlage und
innerhalb der genannten Zeilen (wo die Textgrundlage vorhanden ist); jede Lean-Angabe im Typprotokoll des strikten
Replays; Widerspruchsfreiheit von Abdeckung und Lean-Angaben; Zählung in `vollstaendigkeit`; vollständige Urteile der
Gegenprüfung. Die Verifikationsachse (`LEAN_OK`, `NANODA_OK`) belegt das Werkzeug aus Quittung und Typprotokoll; der
Auditor kann sie nicht beeinflussen. Dazu zählt das Werkzeug je Einheit die Lean-Sätze ihrer Gruppen, die von keiner
Aussage genannt werden (`lean_ohne_claim`).

## Coverage-Zeile

Jede Zeile von `MANUSCRIPT_PROOF_COVERAGE.json` ist eine Coverage-Zeile mit der Feldliste des Auftrags: `claim_id`,
`source_id`, `source_sha256`, `archive_chain`, `version`, `page`, `section`, `equation`, `original_statement`,
`assumptions`, `domains`, `claim_kind`, `dependencies`, `lean_module`, `lean_name`, `elaborated_type`,
`semantic_equivalence_evidence`, `differences`, `proof_status`, `lean_status`, `nanoda_status`, `physical_status`,
`reviewer`, `evidence_paths`, `blockers`. Das Werkzeug leitet sie aus der geprüften Aussage, der Einheitentabelle und dem
Replay-Beleg her. `lean_module`, `lean_name` und `elaborated_type` nennen den stärksten zugeordneten Satz (EXACT vor
STRONGER), die übrigen Zuordnungen stehen in `lean`. Ein `null` heißt: nicht angegeben oder nicht vorhanden.
