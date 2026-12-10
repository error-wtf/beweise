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

## Rollen

| Rolle | Wer | Aufgabe | Schreibt |
|---|---|---|---|
| Auditor | ein frischer, eigenständiger Arbeiter je Einheit | liest Manuskript und Beweise vollständig, erfasst jede Aussage, ordnet Lean-Sätze zu | `forschung/abdeckung/claims/<EINHEIT>.json` |
| Gegenprüfer | ein anderer frischer Arbeiter, kennt nur die Auditdatei | prüft jede Aussage nach, sucht übersehene Sätze, beurteilt jede Zuordnung neu | `forschung/abdeckung/gegenpruefung/<EINHEIT>.json` |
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
  "offene_fragen": [ ]
}
```

Je Aussage ein Eintrag in `claims`, in der Reihenfolge des Manuskripts, mit fortlaufender Nummer
`<EINHEIT>-C001`, `-C002` … (Nummern bleiben für immer stabil und werden nie wiederverwendet):

| Feld | Inhalt |
|---|---|
| `id` | `<EINHEIT>-Cnnn` |
| `art` | `DEFINITION`, `THEOREM`, `LEMMA`, `COROLLARY`, `PROPOSITION`, `CLAIM` (Behauptung im Text), `COUNTERMODEL`, `CONJECTURE`, `QUESTION`, `PHYSICAL_ASSUMPTION`, `INTERPRETATION`, `NUMERICS`, `NOTATION`, `EXAMPLE`, `OTHER` |
| `fundstelle` | `{"zeile_von": 20, "zeile_bis": 22, "marke": "Abschnitt 4, Satz 3"}` – Zeilen der Textgrundlage |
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

`PROVEN_ANALYTIC` bezieht sich auf die Tragfähigkeit des Arguments im Manuskript, nicht auf die formale
Verifikation. Ob die Aussage außerdem formal bewiesen ist, zeigt allein die Abdeckung.

### Beziehung zwischen Manuskriptaussage und Lean-Satz

Der zitierte Name muss vollständig sein und genau so im Typprotokoll des strikten Replays stehen
(`forschung/belege/replay-20261210/typen/`, lesbar aufbereitet je Gruppe im Arbeitsbereich unter `lean/typen/`).
Der Auditor liest den Lean-Quelltext (`forschung/ssz/…`) und die dortigen Definitionen, nicht nur den Typ.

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
| `FULLY_FORMALIZED` | mindestens ein `EXACT`-Satz, der kernelgeprüft ist. Das Werkzeug prüft das nach. |
| `PARTIALLY_FORMALIZED` | Lean-Bezug vorhanden, aber kein `EXACT`. `luecke` ist Pflicht. |
| `NOT_FORMALIZED` | kein Lean-Bezug. `luecke` ist Pflicht. |
| `NOT_APPLICABLE` | keine mathematische Aussage, die eines Beweises fähig ist (Interpretation, physikalische Erzählung, Frage, Notation). |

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
- Vor dem Ende: `python3 -IB tools/check_coverage.py <EINHEIT>` muss `COVERAGE_OK` melden.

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

- `entscheidung` je Aussage: `BESTAETIGT` (Zitat, Fundstelle, Art, mathematischer Status, Abdeckung und jede
  Lean-Zuordnung sind beim eigenen Nachlesen bestätigt), `KORRIGIERT` (der Gegenprüfer hat die Angabe in der
  Auditdatei berichtigt und nennt die Änderung und die Stelle) oder `WIDERSPRUCHEN` (kann eine Angabe nicht
  bestätigen und nicht eindeutig korrigieren; der Grund steht im Kommentar).
- `saetze_uebersehen`: Aussagen des Manuskripts ohne Eintrag, jeweils mit Fundstelle und Zitat. Gefundene Lücken
  werden als neue Aussagen mit fortlaufender Nummer in die Auditdatei eingetragen.
- `gesamteurteil`: `VOLLSTAENDIG` (keine Lücke, keine Unstimmigkeit), `LUECKENHAFT`, `FEHLERHAFT`.
- Jede `EXACT`-Zuordnung selbstständig am Lean-Quelltext und an den Definitionen nachprüfen.

## Was das Werkzeug prüft

Aufbau und Wertebereiche aller Felder; lückenlose, geordnete Nummern; Zitat Wort für Wort in der Textgrundlage und
innerhalb der genannten Zeilen (wo die Textgrundlage vorhanden ist); jede Lean-Angabe im Typprotokoll des strikten
Replays; Widerspruchsfreiheit von Abdeckung und Lean-Angaben; Zählung in `vollstaendigkeit`; vollständige Urteile der
Gegenprüfung. Die Verifikationsachse (`LEAN_OK`, `NANODA_OK`) belegt das Werkzeug aus Quittung und Typprotokoll; der
Auditor kann sie nicht beeinflussen. Dazu zählt das Werkzeug je Einheit die Lean-Sätze ihrer Gruppen, die von keiner
Aussage genannt werden (`lean_ohne_claim`).
