# Originalarbeiten · Gegenprüfung der ersten Erfassung vom 13. Dezember 2026

KI-assistierter Arbeitsstand. Die ursprüngliche Fassung 64961f9 bleibt lokal.
Die Zahlen dokumentieren ihre Klassifikationen. Die Beweislage ist separat zu prüfen.

## Warum die Summen auseinanderlaufen

Die Summenzeile nennt 108 und verteilt 98 auf vier Kategorien (15, 26, 16, 41).
Die 17 Übersichtszeilen liefern dagegen 112 und verteilen 99 (15, 27, 16, 41),
wenn bei D042 die 3 aus „3 (+1)“ gelesen wird. Sie nennen 17 Markierungen.
Zwei unabhängige Auswertungen der C-Zeilen ergeben die folgende Rekonstruktion.
Die Kategorien weichen in D038, D042, D046, D052, D053, D064 und D065 von der Übersicht ab.

| ID | Seiten | Zeilen | formal alt | teilweise alt | ohne alt | N/A alt | nur Flag | alle markiert | Zuordnung |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|
| D035 | 11 | 7 | 2 | 2 | 1 | 2 | 0 | 1 | C1→F1 |
| D038 | 12 | 6 | 3 | 0 | 3 | 0 | 0 | 0 | – |
| D040 | 11 | 7 | 0 | 5 | 2 | 0 | 0 | 0 | – |
| D042 | 6 | 4 | 0 | 0 | 0 | 4 | 0 | 1 | C1→F8 |
| D044 | 34 | 11 | 3 | 4 | 1 | 2 | 1 | 2 | C1→F10, C6→F1 |
| D046 | 9 | 8 | 0 | 1 | 0 | 1 | 6 | 6 | C2→F11, C3→F1, C4→F12, C5→F12, C6→F13, C8→F1 |
| D047 | 6 | 4 | 1 | 2 | 0 | 1 | 0 | 0 | – |
| D048 | 24 | 9 | 0 | 1 | 1 | 5 | 2 | 3 | C1→F1, C5→F2, C9→F3 |
| D052 | 14 | 9 | 2 | 5 | 0 | 2 | 0 | 1 | C2→F7 |
| D053 | 27 | 11 | 0 | 1 | 4 | 4 | 2 | 2 | C4→F5, C5→F6 |
| D054 | 11 | 5 | 1 | 0 | 2 | 1 | 1 | 1 | C2→F9 |
| D055 | 4 | 4 | 1 | 1 | 0 | 2 | 0 | 0 | – |
| D056 | 4 | 5 | 0 | 1 | 1 | 3 | 0 | 0 | – |
| D064 | 4 | 4 | 0 | 0 | 2 | 2 | 0 | 1 | C2→F4 |
| D065 | 11 | 6 | 2 | 1 | 1 | 2 | 0 | 0 | – |
| D066 | 12 | 7 | 0 | 1 | 0 | 6 | 0 | 0 | – |
| D068 | 11 | 5 | 1 | 0 | 1 | 3 | 0 | 0 | – |
| Gesamt | 211 | 112 | 16 | 25 | 19 | 40 | 12 | 18 | 13 Themen |

100 Zeilen haben eine Grundkategorie. 12 enthalten nur einen Prüfhinweis und bleiben
hinsichtlich der ursprünglichen Kategorie unbestimmt. Sechs tragen beides (D035 C1,
D042 C1, D044 C1, D048 C5, D052 C2, D064 C2). Die 13 Themen betreffen 16 Paare aus
Dokument und Thema. In D046 betreffen F1 und F12 jeweils zwei Zeilen. Der Schreibfehler
in D056 C2 ist separat. Zehn eindeutig fehlende Sätze lassen sich aus diesen Daten
nicht bestimmen.

## Prüfgrenzen und Korrekturen

Der Hashabgleich aller 17 PDF-Dateien und aller 17 Extrakte sowie die seitenweise
Suche nach Gleichungen sichern die Quellenzuordnung. Eine Sammelzeile kann mehrere
Behauptungen enthalten. Ein Suchtreffer kann auch bloß eine Definition sein. Die 112
Zeilen sind weder eine vollständige Extraktion noch mit den 252 Einträgen der
ersten sieben Arbeiten als Abdeckungsquote vergleichbar. Die 16 alten Zuordnungen
gelten bis zur Einzelprüfung der Zieltypen ausschließlich als historische Angaben.

- F1, F3, F10–F13 werden im [Winkelabgleich](../../ssz/originale/Winkel.md) geprüft.
  In D035 S. 1 ist der Winkel π/2. Die reziproken Verhältnisse in D044 S. 10
  sind bei positiven Größen kompatibel. Ein Widerspruch erfordert weitere Prämissen.
- F2 wird in [D048](../../ssz/originale/Spirale.md) mit beiden Normierungen behandelt.
- F4–F8 werden im [Gleichungsabgleich](../../ssz/originale/P3_Originalpruefung.md) geprüft.
- F9 betrifft D054 S. 1, 3, 7–9. Für positive Knotenfrequenzen ist
  log(A/B)+log(B/C)+log(C/A) = log(1) = 0. Der Beweis
  [closed_chain](../../../eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean)
  gilt für beliebige geschlossene Folgen mit denselben Knotenwerten.
  Unabhängige Messungen pro Kante müssen diese Voraussetzung nicht erfüllen.
  Ein Residuum allein identifiziert keine Krümmung. Die Verbindung von Messprotokoll,
  Fehlergrenzen und geometrischem Transport bleibt offen.

Die [neuen Module](../../ssz/originale/README.md) unterscheiden Beweise, Gegenbeispiele
und verbleibende Modellannahmen. Die Vollständigkeit aller 24 Arbeiten bleibt offen.

## Zeilenschlüssel zur Nachzählung

Je Dokument in der Reihenfolge C1, C2, … stehen F, T, O, N, X für formal, teilweise, ohne, N/A und nur Hinweis. Die F-Nummern der Themen stehen getrennt in der Übersicht.

- D035 `TFTFONN`
- D038 `FFFOOO`
- D040 `TOTOTTT`
- D042 `NNNN`
- D044 `FFTTNXTFOTN`
- D046 `TXXXXXNX`
- D047 `FTTN`
- D048 `XONNTNNNX`
- D052 `FFTTTTTNN`
- D053 `OOOXXONTNNN`
- D054 `FXOON`
- D055 `FTNN`
- D056 `NTNON`
- D064 `OONN`
- D065 `FONNFT`
- D066 `NNNTNNN`
- D068 `NFONN`

Siehe auch: [Erster Erfassungslauf (64961f9)](ORIGINAL_AUDIT_BATCH1_ERSTER_LAUF_20261213.md).
