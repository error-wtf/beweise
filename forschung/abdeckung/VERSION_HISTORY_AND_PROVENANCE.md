# Versionsgraph und Herkunft der Forschungsquellen

Stand 2026-12-10. Erzeugt von `tools/build_version_graph.py` aus der gepflegten Eingabe [VERSIONSGRAPH_EINGABE.json](VERSIONSGRAPH_EINGABE.json); die Maschinenfassung ist [SOURCE_VERSION_GRAPH.json](SOURCE_VERSION_GRAPH.json). Der Graph umfasst alle 80 Einheiten (D001–D080) aus EINHEITEN.json und die Lean-Gruppen aus forschung/module.json. Jede Kante trägt einen Beleg (Datei und Zeile, wörtliches Zitat oder Inventarfundort); was sich nicht belegen lässt, steht unten unter „Ungeklärte Punkte" – nicht als Kante.

Autoren- und Urheberangaben sind unverändert übernommen; die Weisung vom 10.12.2026 steht in [AUTHORS.md](../../AUTHORS.md). Datumsangaben sind getrennt geführt: `datum` nennt die Angabe im Dokument selbst (mit Quelle), die Dateidaten stehen in der Inventur.

**101 Knoten, 91 Kanten, 12 ungeklärte Punkte.**

## Kantenarten

| Art | Kanten | Bedeutung |
|---|---:|---|
| `vorgaenger_fassung` | 32 | ältere Fassung desselben Textes |
| `fassung_in_gesamtmanuskript` | 24 | eine Fassung ist Teil eines Gesamtmanuskripts |
| `formalisiert_durch` | 24 | Manuskript ↔ Lean-Modul oder -Gruppe |
| `vorlage_von` | 0 | Datei ist bytegleiche oder korrigierte Vorlage einer anderen |
| `kopie_von` | 0 | bytegleiches Exemplar |
| `originalarbeit_zu` | 11 | Originalarbeit, zu der eine Fassung oder ein Lean-Modul gehört |
| `bericht_ueber` | 0 | Forschungsbericht zu einer Fassung |

## Knoten

| Art | Knoten |
|---|---:|
| manuskript_pdf | 27 |
| manuskript_tex | 18 |
| forschungsbericht_pdf | 8 |
| originalarbeit_pdf | 24 |
| abbildung_pdf | 2 |
| sonstiges_pdf | 1 |
| lean_gruppe | 21 |

### Core- und Nachtragskette (9. Dezember 2026)

Core 0.1 (Module, kein Manuskript im Korpus) → **Core 0.2** (D019, D075) → **V14 / Core 0.3** (D022, Kapitel-TeX D078) → **V15 / Core 0.4** (D027, D076 mit V14-/V15-Kapitel D077/D078) → **V16 / Core 0.5** (D025, D026, Vorgängerkopie D018) → **V17 / Core 0.6** (D016, D017) → **V18 / Core 0.7** (D069, D070, D001) → **V19 / Core 0.8** (D059, D015, Kopie D039) → **V20 / Core 0.9** (D074, D030, Kopie D010) → **V21 / Core 0.10** (D008, D009, D029) → **V22 / Core 0.11** (D058, D060, Kopie D050) → **V23 / Core 0.12** (D079, D023, D080) → **V24 / Core 0.13** (D061, D063, D062, D051). Jede Stufe erklärt im Text, welche Vorgänger „unverändert" bleiben oder archiviert sind; der Beleg steht an der Kante.


### Gesamtmanuskripte (V1–V10, V1–V11, V1–V12, V1–V24)

Das **Gesamtmanuskript V1–V10** (TeX D006, PDF D020) vereinigt das Forschungsmanuskript vom 8.12.2026 (D007, D011). Die Datei **V1–V11** (D003) enthält die V1–V10-Fassung wörtlich und hängt den V11-Forschungsnachtrag (D014, D032) an. Die **Gesamtfassung V12** (D005, D012) ergänzt den Teil „Vier-Nachbarn-Traversal und gekoppelte Dynamik V11–V12". Die **TOA-Gesamtfassung V1–V24** (D071) führt die Synthese (D034, D024, D057) und die vorhandenen Forschungs-PDFs zusammen; V11-Nachtrag und frühere Gesamtmanuskripte bleiben als Provenienz erhalten. **V13** ist nicht als eigenständige Quelle vorhanden (D034: „V13 ist nicht als eigenständige Quelle vorhanden").


### Metrik-Berichte (22. November 2026)

**Metrik V3** (D004) → **Metrik V4** (D002) → **Metrik V5** (D013). Eine Zuordnung dieser November-Serie zu den Manuskriptstufen V1–V24 vom 9.12.2026 ist nicht belegt (siehe unten).

## Kanten im Einzelnen

### `vorgaenger_fassung` (32)

| von | nach | Beleg |
|---|---|---|
| **D001** | **D015** | D015 Textgrundlage (SSZ_V19_…pdf) Zeilen 134–135: „V18 und V17 werden unverändert archiviert." |
| **D002** | **D013** | D013 Untertitel: „Konstruktive Verbesserung der V4-Vergleichsgeometrie · kein Ersatz für P0 oder P5"; Kurzfassung: „Ausgehend vom bereits dokumentierten, isotropen V4-TOV-Vergleichsstern …". |
| **D004** | **D002** | D002 Titelblatt/Untertitel: „Reproduzierbare Weiterentwicklung des V3-Geometriebenchmarks – keine neue fundamentale SSZ-Gleichung" – V4 ist die Weiterentwicklung der V3. |
| **D006** | **D005** | D005 TeX Zeile 2981: „\part{Vier-Nachbarn-Traversal und gekoppelte Dynamik V11--V12}" – dieser Teil fehlt in D006 (vier Teile bis V10, Zeilen 496/1721/2375/2943); übrige Teile deckungsgleich (Grundlagen 496/534, V3–V6 1721/1759, V6–V10 2375/2413). |
| **D015** | **D030** | D030 Textgrundlage (SSZ_V20_…pdf) Zeile 144: „V19 bleibt unverändert archiviert." |
| **D015** | **D074** | D074 Textgrundlage (SSZ_V20/manuscript.tex) Zeile 45: „V19 bleibt unverändert archiviert." |
| **D016** | **D069** | D069 Textgrundlage (SSZ_V18/manuscript.tex) Zeile 11: „V17 bleibt unverändert." |
| **D016** | **D070** | D070 Textgrundlage (SSZ_V18/manuscript.pdf) Zeile 15: „V17 bleibt unverändert." |
| **D017** | **D001** | D001 Textgrundlage (SSZ_V18_…pdf) Zeile 15: „V17 bleibt unverändert." |
| **D017** | **D015** | D015 Textgrundlage (SSZ_V19_…pdf) Zeilen 134–135: „V18 und V17 werden unverändert archiviert." (Der Satz nennt V18 und V17.) |
| **D017** | **D070** | D070 Textgrundlage (SSZ_V18/manuscript.pdf) Zeile 15: „V17 bleibt unverändert." |
| **D018** | **D016** | D016 Textgrundlage (SSZ_V17/manuscript.tex) Zeile 16: „V16 bleibt unverändert erhalten."; D018 liegt laut Inventar in SSZ_V17/predecessor/ (SHA-256 6983c119…, 21 Fundorte). |
| **D018** | **D017** | D017 Textgrundlage (SSZ_V17/manuscript.pdf) Zeilen 16–17: „V16 bleibt unverändert erhalten." |
| **D019** | **D022** | D022 Textgrundlage (SSZ_V14_…pdf) Zeile 958: „Das V14-Paket enthält die vollständigen Originalarchive von Core 0.2 und V12 separat."; Zeilen 960–961: „Die zehn bestehenden Forschungsmodule sind byteidentisch erhalten."; D019 Titelblatt: „Carmen SSZ Core 0.2". |
| **D019** | **D076** | D075 Titelblatt Zeile 23 „Carmen SSZ Core 0.2" gegen D076 Titelblatt Zeile 23 „Carmen SSZ Core 0.4 -- V15"; D022 Zeile 958 nennt das Core-0.2-Archiv als enthaltenen Vorläufer. |
| **D022** | **D027** | D027 Textgrundlage (SSZ_V15_…pdf) Zeilen 1280–1281: „Die bisherigen V14-Quellen sind unverändert im Vorgängerarchiv erhalten." |
| **D023** | **D051** | D051 Textgrundlage (SSZ_V24_…pdf) Zeile 9: „V23 bleibt unverändert."; Zeile 209: „…unveränderte V23-Vorgängerdateien." |
| **D023** | **D061** | D061 Textgrundlage (SSZ_V24/manuscript.tex) Zeile 16: „V23 bleibt unverändert." |
| **D023** | **D063** | D063 Textgrundlage (SSZ_V24/manuscript.pdf) Zeile 9: „V23 bleibt unverändert." |
| **D024** | **D071** | D071 Textgrundlage Zeilen 628–629: „Die neue Gesamtfassung führt die Synthese und die vorhandenen Forschungs-PDFs zusammen, ohne deren Inhalte umzuschreiben."; Titelblatt von D071 wie D024 („SSZ–TOA V0.1"). |
| **D025** | **D016** | D016 Textgrundlage (TeX) Zeile 16: „V16 bleibt unverändert erhalten."; D025 ist die TeX-Fassung von V16 (Titel „Geometry through Correlation"). |
| **D027** | **D018** | D018 Textgrundlage (SSZ_V16_…pdf) Zeile 29: „V15 bleibt byteiden-[tisch erhalten]"; Zeile 237: „…unveränderte V15-Vorgängerdateien." |
| **D027** | **D025** | D025 Textgrundlage (SSZ_V16/manuscript.tex) Zeile 22: „V15 bleibt byteidentisch erhalten."; Zeile 82: „…Auditdatei und unveränderte V15-Vorgängerdateien." |
| **D027** | **D026** | D026 Textgrundlage (SSZ_V16/manuscript.pdf) Zeile 29: „V15 bleibt byteiden-[tisch erhalten]"; D018 Textgrundlage Zeile 29 ebenso. |
| **D029** | **D058** | D058 Textgrundlage (SSZ_V22/manuscript.tex) Zeile 13: „V21 bleibt unverändert." |
| **D029** | **D060** | D060 Textgrundlage (SSZ_V22_…pdf) Zeile 8: „V21 bleibt unverändert." |
| **D030** | **D008** | D008 Textgrundlage (SSZ_V21/manuscript.tex) Zeile 68: „V20 wird unverändert archiviert." |
| **D030** | **D029** | D029 Textgrundlage (SSZ_V21_…pdf) Zeile 151: „V20 wird unverändert archiviert." |
| **D060** | **D023** | D023 Textgrundlage (SSZ_V23_…pdf) Zeile 8: „V22 bleibt unverändert." |
| **D060** | **D079** | D079 Textgrundlage (SSZ_V23/manuscript.tex) Zeile 16: „V22 bleibt unverändert." |
| **D069** | **D059** | D059 Textgrundlage (SSZ_V19/manuscript.tex) Zeile 9: „Forschungsgrundlage: Carmen N. Wrede; V17 und V18."; D015 Textgrundlage Zeilen 134–135: „V18 und V17 werden unverändert archiviert." |
| **D075** | **D076** | D075 Kopf Zeile 10 „Arbeitsstand 0.2" gegen D076 Kopf Zeile 10 „Arbeitsstand V15 / Core 0.4"; gleiche Kapitelgliederung (D075 Zeilen 45–316 = D076 Zeilen 47–318); D076 setzt die V14-/V15-Kapitel an. |

### `fassung_in_gesamtmanuskript` (24)

| von | nach | Beleg |
|---|---|---|
| **D001** | **D071** | D071 Textgrundlage Zeilen 647–648: „V18 The Hidden Alternating Mode" und Zeilen 628–629: „Die neue Gesamtfassung führt … die vorhandenen Forschungs-PDFs zusammen"; D001-Inhalt liegt laut Inventar an 17 Fundorten, überwiegend in Vorgängerarchiven der Fassungen V18–V24, u. a. SSZ_TOA_V0.1/sources/SSZ_V18_…pdf. |
| **D007** | **D005** | D005 TeX Zeilen 181–183: „Dieses Gesamtmanuskript vereinigt das Forschungsmanuskript vom 8. Dezember 2026 mit der vollständigen analytischen Fortsetzung der Versionen V1 bis V12."; D007 ist das Forschungsmanuskript (Kopf „08.12.2026", „Version 1.0"). |
| **D010** | **D071** | D071 Textgrundlage Zeilen 648–649: „V20 Causal Phase Geometry and Conservation"; D010-Inhalt liegt laut Inventar bytegleich als SSZ_TOA_V0.1/sources/SSZ_V20_…pdf. |
| **D011** | **D012** | D012 Textgrundlage Zeile 406: „Dieses Gesamtmanuskript vereinigt das Forschungsmanuskript vom 8. Dezember 2026 …"; D011 ist das Forschungsmanuskript vom 8. Dezember 2026 (Textgrundlage Zeilen 41–42). |
| **D011** | **D020** | D020 Textgrundlage Zeile 380: „Dieses Gesamtmanuskript vereinigt das Forschungsmanuskript vom 8. Dezember 2026 …". |
| **D012** | **D071** | D071 Textgrundlage Zeilen 88–89: „Die Quellenbasis bilden das Gesamtmanuskript V1–V12 (120 PDF-Seiten), Core 0.2 und V15 mit dem darin enthaltenen V14-Nachtrag sowie die neun Nachträge V16–V24."; D012 liegt laut Inventar bytegleich in SSZ_TOA_V0.1/sources/. |
| **D014** | **D003** | D003 Textgrundlage ab Zeile 6390: „SSZ | Forschungsnachtrag V11 … Erweiterung V11 des Gesamtmanuskripts V1–V10"; identischer Kopf in D014 Textgrundlage Zeilen 1–7. |
| **D017** | **D071** | D071 Textgrundlage Zeile 647: „V17 Geometry from Phase Relations"; D017-Inhalt liegt laut Inventar an 51 Fundorten, überwiegend in Vorgängerarchiven der Fassungen V17–V24, u. a. SSZ_TOA_V0.1/sources/SSZ_V17_…pdf. |
| **D018** | **D071** | D071 Textgrundlage Zeile 89: „…sowie die neun Nachträge V16–V24."; D071 Zeile 647: „V16 Geometry through Correlation"; D018-Inhalt liegt laut Inventar bytegleich in SSZ_TOA_V0.1/sources/SSZ_V16_…pdf. |
| **D019** | **D071** | D071 Textgrundlage Zeilen 88–89: „…, Core 0.2 und V15 mit dem darin enthaltenen V14-Nachtrag …"; D019 Titelblatt: „Carmen SSZ Core 0.2". |
| **D020** | **D003** | D003 Textgrundlage: Zeilen 1–6389 stimmen wörtlich mit dem extrahierten Text von D020 überein (Diff ohne Abweichung); ab Zeile 6390 folgt der V11-Nachtrag, Zeile 6398: „Erweiterung V11 des Gesamtmanuskripts V1–V10". |
| **D022** | **D071** | D071 Textgrundlage Zeilen 88–89: „…V15 mit dem darin enthaltenen V14-Nachtrag …"; D022 ist die V14-Fassung („Arbeitsstand V14 / Core 0.3"). |
| **D022** | **D076** | D071 Textgrundlage Zeilen 88–89: „…V15 mit dem darin enthaltenen V14-Nachtrag …"; D076 enthält das V14-Kapitel (TeX Zeile 329); der V14-Reproduktionsabschnitt von D022 (Textgrundlage Zeilen 956–962) steht wörtlich in D078 TeX (Schlussabsatz). |
| **D023** | **D071** | D071 Textgrundlage Zeile 650: „V23 Intrinsic Phase Binding"; D023 liegt laut Inventar bytegleich als SSZ_TOA_V0.1/sources/SSZ_V23_…pdf. |
| **D027** | **D071** | D071 Textgrundlage Zeilen 88–89: „…, Core 0.2 und V15 mit dem darin enthaltenen V14-Nachtrag sowie die neun Nachträge V16–V24."; D027 ist die V15-Fassung („Arbeitsstand V15 / Core 0.4"). |
| **D029** | **D071** | D071 Textgrundlage Zeile 649: „V21 Mass, Resonance and the Binding Problem"; D029 liegt laut Inventar bytegleich als SSZ_TOA_V0.1/sources/SSZ_V21_…pdf. |
| **D032** | **D003** | D003 Textgrundlage ab Zeile 6390: „SSZ | Forschungsnachtrag V11 … Erweiterung V11 des Gesamtmanuskripts V1–V10"; identische Überschrift in D032 TeX Zeile 15; Status D032 Zeile 19: „Das ursprüngliche Gesamtmanuskript und die acht Zieltypen bleiben unverändert." |
| **D034** | **D071** | D034 TeX Zeile 262: „Das ZIP enthält die separat vorliegenden PDF-Fassungen, den Originalquelltext dieses Manuskripts, einen maschinenlesbaren Abhängigkeitsindex, die Kontrollsuite, Testergebnis und das byteidentisch erhaltene V24-Vorgängerarchiv." |
| **D039** | **D071** | D071 Textgrundlage Zeile 648: „V19 Phase Correlations, Stress-Energy …"; D039 liegt als SSZ_TOA_V0.1/sources/SSZ_V19_…pdf laut Inventar bytegleich im TOA-Ordner. |
| **D050** | **D071** | D071 Textgrundlage Zeilen 649–650: „V22 Resonance, Confinement and Phase Dynamics"; D050 liegt als SSZ_TOA_V0.1/sources/SSZ_V22_…pdf laut Inventar bytegleich im TOA-Ordner. |
| **D051** | **D071** | D071 Textgrundlage Zeile 650: „V24 Discrete Phase Resonance"; D051 liegt als SSZ_TOA_V0.1/sources/SSZ_V24_…pdf laut Inventar bytegleich im TOA-Ordner. |
| **D057** | **D071** | D034 TeX Zeile 262 nennt „die separat vorliegenden PDF-Fassungen" im ZIP; D057 (SSZ_TOA_V0.1/manuscript.pdf) liegt laut Inventar auch im Reproduktionsarchiv-ZIP (2 Fundorte). |
| **D077** | **D076** | D076 TeX Zeile 465: „\section{V15: Reversible Lorentzkarte mit vollständigem Momententransport}"; der Absatz von D077 TeX Zeile 4 steht wörtlich in D076 TeX Zeile 467. |
| **D078** | **D076** | D076 TeX Zeile 329: „\section{V14: Die reversible Rapidit\"atskarte}"; der Statussatz von D078 TeX Zeile 3 steht wörtlich in D076 TeX Zeile 331. |

### `formalisiert_durch` (24)

| von | nach | Beleg |
|---|---|---|
| **LEAN:SSZ-Core** | **D019** | forschung/ssz/carmen-core/README.md: „Entwurfsformalisierung von „Back to the Core"…", Quellen aus „SSZ_V15_Back_to_the_Core/core" – dort liegt auch D075 (core/paper.tex, „Carmen SSZ Core 0.2"); D019 ist die Core-0.2-Fassung. |
| **LEAN:SSZ-Core** | **D022** | forschung/ssz/carmen-core/README.md, Modultabelle: „CarmenCore.RapidityChart | V14: Algebraischer, geschlossener Ableitungs- und endlicher Reihenteil …"; D022 Textgrundlage Zeilen 961–962: „Das neue Modul RapidityChart.lean enthält 32 algebraische …". |
| **LEAN:SSZ-Core** | **D027** | forschung/ssz/carmen-core/README.md, Modultabelle: „CarmenCore.MomentTransport | V15: Algebraische Lichtkegel- und Transportlemmata …"; D027 Textgrundlage Zeilen 1276–1277: „Das Lean-Modul MomentTransport.lean enthält die algebraischen Beweisglieder …". |
| **LEAN:SSZ-Core** | **D076** | forschung/ssz/carmen-core/README.md: „Entwurfsformalisierung von „Back to the Core"…"; D076 ist die TeX-Fassung von „Back to the Core" (Arbeitsstand V15 / Core 0.4). |
| **LEAN:SSZ-GM** | **D005** | forschung/ssz/gesamtmanuskript/README.md Zeile 8: „Entwurfsformalisierung des Forschungsmanuskripts V1–V12: …"; Quelle laut README: SSZ_Lean_Formalisierung_v12_2026-12-09.zip (Herkunft in forschung/belege/herkunft-20261210.json). |
| **LEAN:SSZ-GM** | **D012** | forschung/ssz/gesamtmanuskript/README.md Zeile 8: „Entwurfsformalisierung des Forschungsmanuskripts V1–V12"; D012 ist die PDF-Fassung desselben Gesamtmanuskripts (Titelblatt „Gesamtmanuskript V1–V12, 9. Dezember 2026"). |
| **LEAN:SSZ-V16** | **D025** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V16 | `Correlation`, `Audit` | Geometry through Correlation |"; Quelle: SSZ_V16 (herkunft-20261210.json). |
| **LEAN:SSZ-V16** | **D026** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V16 | `Correlation`, `Audit` | Geometry through Correlation |"; D026 ist die PDF-Fassung von V16. |
| **LEAN:SSZ-V17** | **D016** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V17 | `PhaseRelations` | Geometry from Phase Relations |". |
| **LEAN:SSZ-V17** | **D017** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V17 | `PhaseRelations` | Geometry from Phase Relations |"; D017 ist die PDF-Fassung von V17. |
| **LEAN:SSZ-V18** | **D069** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V18 | `AlternatingMode` | The Hidden Alternating Mode |". |
| **LEAN:SSZ-V18** | **D070** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V18 | `AlternatingMode` | The Hidden Alternating Mode |"; D070 ist die PDF-Fassung von V18. |
| **LEAN:SSZ-V19** | **D015** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V19 | `PhaseStress` | Phase Correlations and Stress-Energy |"; D015 ist die PDF-Fassung von V19. |
| **LEAN:SSZ-V19** | **D059** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V19 | `PhaseStress` | Phase Correlations and Stress-Energy |". |
| **LEAN:SSZ-V20** | **D030** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V20 | `CausalPhase` | Causal Phase Geometry and Conservation |"; D030 ist die PDF-Fassung von V20. |
| **LEAN:SSZ-V20** | **D074** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V20 | `CausalPhase` | Causal Phase Geometry and Conservation |". |
| **LEAN:SSZ-V21** | **D008** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V21 | `PhaseMass` | Phase Mass |". |
| **LEAN:SSZ-V21** | **D029** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V21 | `PhaseMass` | Phase Mass |"; D029 ist die PDF-Fassung von V21. |
| **LEAN:SSZ-V22** | **D058** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V22 | `PhaseBinding` | Phase Binding |". |
| **LEAN:SSZ-V22** | **D060** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V22 | `PhaseBinding` | Phase Binding |"; D060 ist die PDF-Fassung von V22. |
| **LEAN:SSZ-V23** | **D023** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V23 | `IntrinsicPhaseBinding` | Intrinsic Phase Binding |"; D023 ist die PDF-Fassung von V23. |
| **LEAN:SSZ-V23** | **D079** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V23 | `IntrinsicPhaseBinding` | Intrinsic Phase Binding |". |
| **LEAN:SSZ-V24** | **D061** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V24 | `DiscretePhaseResonance` | Discrete Phase Resonance |". |
| **LEAN:SSZ-V24** | **D063** | forschung/ssz/phasemodelle/README.md, Tabelle: „| V24 | `DiscretePhaseResonance` | Discrete Phase Resonance |"; D063 ist die PDF-Fassung von V24. |

### `vorlage_von` (0)

Keine belegbaren Kanten dieser Art zwischen den Einheiten; siehe „Ungeklärte Punkte", falls die Beziehung auf Dateiebene oder zu fehlenden Stufen besteht.

### `kopie_von` (0)

Keine belegbaren Kanten dieser Art zwischen den Einheiten; siehe „Ungeklärte Punkte", falls die Beziehung auf Dateiebene oder zu fehlenden Stufen besteht.

### `originalarbeit_zu` (11)

| von | nach | Beleg |
|---|---|---|
| **D033** | **D071** | D071 Textgrundlage, Quellenregister (Zeilen 642–643): „… A Geometric Correction-Series Derivation of the Sagnac Return-Time Difference; …". |
| **D036** | **D016** | D016 TeX Zeile 38 (Interne Grundlagen): „…; Emergent Spatial Axes from Orthogonal Temporal Interference (Originalarbeit)." |
| **D036** | **D027** | D027 Textgrundlage, Literatur [5] (Zeile 1298): „Emergent Spatial Axes from Orthogonal Temporal Interference, Originalarchiv, S. 1–6." |
| **D036** | **D069** | D069 TeX Zeile 33: „Die Originalarbeit \emph{Emergent Spatial Axes from Orthogonal Temporal Interference} benutzt quadratische Intensität zweier zeitartiger Parameter, …". |
| **D036** | **D071** | D071 Textgrundlage, Quellenregister (Zeilen 641–642): „… Emergent Spatial Axes from Orthogonal Temporal Interference; …". |
| **D044** | **D027** | D027 Textgrundlage, Literatur [3] (Zeilen 1290–1291): „C. N. Wrede et al., Segmented Spacetime – A Frequency-Based Framework for Gravity, Light and Black Holes, Originalarchiv, insb. Abschnitte 2.1, 4, 6.1, 8.3, 10, 11." |
| **D044** | **D071** | D071 Textgrundlage, Quellenregister (Zeilen 640–641): „Originalarbeiten: Segmented Spacetime – A Frequency-Based Framework for Gravity, Light and Black Holes; …". |
| **D047** | **D027** | D027 Textgrundlage, Literatur [6] (Zeile 1300): „A No-Go Theorem for In-Flight Photon Retuning in Gravitational Redshift, Originalarchiv, …". |
| **D055** | **D027** | D027 Textgrundlage, Literatur [4] (Zeile 1292): „Segmented Spacetime and φ as a Temporal Growth Function, Originalarchiv, S. 1–3." |
| **D055** | **D071** | D071 Textgrundlage, Quellenregister (Zeilen 641–642): „… Segmented Spacetime and φ as a Temporal Growth Function; …". |
| **D068** | **D022** | D022 Textgrundlage, Literatur [9] (Zeilen 994–995): „Testing Curvature-Induced Spectral Mode Selection Beyond Gravitational Redshift, Original-archiv, TestingCurvature.pdf, S. 2–4." |

### `bericht_ueber` (0)

Keine belegbaren Kanten dieser Art zwischen den Einheiten; siehe „Ungeklärte Punkte", falls die Beziehung auf Dateiebene oder zu fehlenden Stufen besteht.

## Lean-Formalisierungen

21 Lean-Gruppen aus forschung/module.json; Toolchain und je Gruppe Korrekturen gegen die Vorlage stehen in der Herkunftsliste `forschung/belege/herkunft-20261210.json` (67 Dateien: 59 unveränderte Vorlagen unter `quellen/ssz-vorlagen/`, 8 unveränderte Schnappschüsse unter `projekte/mathverify/`).

| Gruppe | Module | Korrekturen | Tore | formalisiert |
|---|---:|---:|---|---|
| `Mathverify` | 35 | 8 | – | – |
| `RH` | 24 | 2 | – | – |
| `RH-Eigen` | 53 | 0 | – | – |
| `RH-PTATG` | 3 | 1 | – | – |
| `SSZ-Core` | 16 | 3 | – | D019, D022, D027, D076 |
| `SSZ-Fassungen` | 10 | 0 | – | – |
| `SSZ-GM` | 25 | 2 | SSZExactClosureGate, SSZPlateauGate | D005, D012 |
| `SSZ-Portal` | 10 | 0 | – | – |
| `SSZ-Uhr` | 17 | 1 | – | – |
| `SSZ-V16` | 2 | 1 | – | D025, D026 |
| `SSZ-V17` | 1 | 0 | – | D016, D017 |
| `SSZ-V18` | 1 | 0 | – | D069, D070 |
| `SSZ-V19` | 1 | 0 | – | D015, D059 |
| `SSZ-V20` | 1 | 0 | – | D030, D074 |
| `SSZ-V21` | 1 | 1 | – | D008, D029 |
| `SSZ-V22` | 1 | 1 | – | D058, D060 |
| `SSZ-V23` | 1 | 1 | – | D023, D079 |
| `SSZ-V24` | 1 | 1 | – | D061, D063 |
| `SSZ-V25` | 21 | 5 | OFFEN_CatMapDynamics, OFFEN_SegmentationReconstruction, SpiralScalingBounds | – |
| `SSZ-Verwandt` | 4 | 0 | – | – |
| `Tor-Kontrollen` | 1 | 0 | TorKontrolle_Falsch_Praemisse, TorKontrolle_Falsch_Geschwaecht | – |

Lean-Gruppen ohne Kante zu einem Manuskriptknoten: `LEAN:Mathverify`, `LEAN:RH`, `LEAN:RH-Eigen`, `LEAN:RH-PTATG`, `LEAN:SSZ-Fassungen`, `LEAN:SSZ-Portal`, `LEAN:SSZ-Uhr`, `LEAN:SSZ-V25`, `LEAN:SSZ-Verwandt`, `LEAN:Tor-Kontrollen` – sie formalisieren keine der 80 Einheiten (RH, Portal, Verwandtes, Tore und die v4–v11-Sammeldateien liegen außerhalb des D-Korpus).

## Herkunft, Abgleich und Prüfung des Replays

- **Herkunft:** forschung/belege/herkunft-20261210.json nennt je Datei die unveränderte Vorlage mit SHA-256; die Vorlagen liegen im Repo und sind dort bytegleich geprüft. Korrekturen je Gruppe: RH 2, Mathverify 8, SSZ-Uhr 1, SSZ-GM 2, SSZ-GM-Korrektur 1, SSZ-Core 3, SSZ-V16 1, SSZ-V21 1, SSZ-V22 1, SSZ-V23 1, SSZ-V24 1, SSZ-V25 5, RH-PTATG 1, SSZ-RadialP0 11, SSZ-ProfilQNM 4, SSZ-TransportFehler 2, SSZ-Einzelbezug 1, SSZ-Operatoren 2, SSZ-Traversalsegmente 3, SSZ-TraversalKernelV1 1, SSZ-TransportErg 4, SSZ-Identifizierbarkeit 7.
- **Fassungsabgleich V1–V11:** quellen/ssz-vorlagen/fassungen-v1-bis-v11/ABGLEICH.json (Stand 2026-12-10): 24 Ortsordner, 285 Vorkommen, 57 verschiedene Lean-Dateien; 21 davon selbst Quelle des strikten Replays, 36 Vorlagen, deren korrigierte Fassung Quelle ist.
- **Striktes Replay:** forschung/belege/quittung.json (ABGESCHLOSSEN, Lean (version 4.35.0-rc4, x86_64-unknown-linux-gnu, commit c29b6dda4f7c20e3eeaa717c4e565663c5cfa364, Release)): 41 Gruppen, 433 Module, 6843 Theoreme, 17 erwartete Tore.
- **Originalarbeiten:** 24 Dateien laut ORIGINALPAPIER_REGISTER.json (21 in SSZ_PROOF.txt genannte Titel, 4 weitere). D022 nennt „26 Originaldateien" – der Unterschied ist ungeklärt.

## Ungeklärte Punkte

- **Anzahl der Originalarbeiten: 24 oder 26.** D022 Zeile 50: „Das Begleitarchiv erhält die 26 Originalarbeiten…" und Zeile 997: „Die vollständige Zuordnung aller 26 Originaldateien…"; das ORIGINALPAPIER_REGISTER.json zählt 24 Dateien (zahlen.dateien = 24). Der Unterschied (26 gegen 24) ist ungeklärt; das Register nennt als Quelle SSZ_PROOF.txt Abschnitt 6.
- **Core 0.1 als Manuskript.** D019 Zeile 642 nennt die „neun unveränderten Core-0.1-Forschungsmodule"; ein Core-0.1-Manuskript ist keine Einheit (das Archiv SSZ_Carmen_Core_Lean_0.1 liegt außerhalb des D-Korpus, siehe ABGLEICH.json). Die Kette beginnt deshalb bei Core 0.2 (D019/D075).
- **EINHEITEN-Titel gegen Dokument-Titelblätter.** D019 heißt in EINHEITEN.json „V15 – Back to the Core (PDF)", das Titelblatt sagt „Carmen SSZ Core 0.2"; D075 heißt „Carmen Core Lean 0.1 – core/paper.tex", das Titelblatt sagt „Carmen SSZ Core 0.2". Nicht geändert, weil EINHEITEN.json nicht angetastet werden darf.
- **Fassung „Gesamtmanuskript V1–V11".** Die Datei SSZ_Gesamtmanuskript_V1-V11.pdf (D003) trägt auf dem Titelblatt „Gesamtmanuskript V1–V10"; ihr Inhalt ist D020 plus der angehängte V11-Nachtrag. Ob ein eigenes „V1–V11"-Gesamtdokument existierte, ist nicht belegbar.
- **Kantenart für Abbildungsbestandteile.** D062 (evolution.pdf) ist in D061 TeX Zeile 63 und D080 (profile.pdf) in D079 TeX Zeile 67 per \includegraphics eingebunden (Beleg vorhanden), aber es gibt keine festgelegte Kantenart für Abbildungen; die Zugehörigkeit steht in den Knoten-Bemerkungen.
- **Lean-Gruppen ohne Manuskriptbezug im D-Korpus.** RH, Mathverify, SSZ-Uhr, RH-Eigen, SSZ-Portal, SSZ-Verwandt, SSZ-Fassungen und Tor-Kontrollen formalisieren keine der 80 Einheiten (kein belegbarer Bezug zu einem Manuskriptknoten; SSZ-Fassungen betreffen die v4–v11-Formalisierungsarchive, deren Manuskripte keine Einheiten sind).
- **Restarbeiten (nicht mehr geschafft).** originalarbeit_zu nur für V14, V15, V17, V18 und das TOA-Quellenregister extrahiert; die Literaturverweise der übrigen Fassungen (V19–V24, V1–V12) und der 24 Originalarbeiten untereinander sind nicht ausgewertet. Verweise je Originaleinheit auf andere Originale fehlen daher.
- **TeX/PDF-Formatpaare derselben Fassung.** Zu mehreren Einheiten existiert dieselbe Fassung in zwei Formaten (D005/D012, D006/D020, D007/D011, D016/D017, D025/D026, D034/D024/D057, D061/D063, D069/D070, D008/D009, D058/D060, D079/D023). Gleiche Überschriften und Sätze sind belegt, aber eine belegbare Generierungskante (TeX erzeugt PDF) fehlt; die Kantenarten sehen keine „gleiche Fassung, anderes Format"-Beziehung vor.
- **V13 als eigenständige Fassung.** D034 TeX Zeile 30: „V13 ist nicht als eigenständige Quelle vorhanden."; D071 Versionsregister: „V13 Kein eigenständiger Stand verfügbar. Nicht rekonstruiert."; D022 Zeile 958: „Ein V13-Archiv lag nicht vor; es wird kein Zwischenstand fingiert." Das Verzeichnis V13/ enthält nur latex (D005), history (D006) und Originalarchive (D007); eine Fassung „V13" existiert nicht als Einheit.
- **bericht_ueber-Kanten der November-Berichte.** D002, D004, D013 (Metrik V3–V5), D021 („SSZ V9"), D028/D031 („V8") und D072/D073 (P0/P5) berichten über Stände der November-Serie; dass „V8"/„V9" dort dieselben Stufen wie die Manuskripte V1–V24 vom 9.12.2026 meinen, ist nicht belegbar (Inhalte passen nicht: D071 nennt V8 „Haar-Prozess…", D028 ist ein Skalarisierungs-Test). Nur die Metrik-Kette V3→V4→V5 ist als eigene Vorgängerkette belegt.
- **kopie_von-Kanten zwischen Einheiten.** Keine zwei der 80 Einheiten sind bytegleich (alle 80 SHA-256 verschieden). Die als Kopien erkennbaren Exemplare (D010, D018, D039, D050, D051 gegenüber den obersten Fassungen) haben unterschiedliche SHA-256; der extrahierte Text je Version ist aber zeichengleich (pdftotext-Vergleich D010 gegen D030 ohne Abweichung). Die Byteursache (vermutlich PDF-Metadaten) ist unbelegt, daher keine kopie_von-Kanten; die bytegleichen Fundorte in SSZ_TOA_V0.1 sind in den Bemerkungen und Belegen genannt.
- **vorlage_von-Kanten zwischen Einheiten.** Die Vorlage- und Korrekturbeziehungen der Lean-Dateien liegen auf Dateiebene (forschung/belege/herkunft-20261210.json, 67 Einträge; je Gruppe korrekturen in forschung/module.json) und verbinden keine Einheiten des D-Korpus; auf Knotenebene sind sie deshalb nicht als Kanten belegbar. Sie sind je Lean-Knoten unter korrekturen_anzahl und herkunft erfasst.

## Weiterarbeit

Nächste Schritte auf dieser Grundlage: (1) Literaturverweise der Fassungen V19–V24 und des Gesamtmanuskripts V1–V12 auswerten und `originalarbeit_zu` ergänzen; (2) die Byteunterschiede der Doppel-PDFs (D010 gegen D030, D018 gegen D026, D039 gegen D015, D050 gegen D060) mit einem PDF-Inspektor klären (Metadaten gegen Inhalt); (3) die Zuordnung der November-Berichte (P0, V6, V8, V9, P5, Metrik V3–V5) zur älteren V-Serie über die im Inventar erfassten SSZ-/P5-Repository-Stände belegen oder als eigene Serie verabschieden; (4) für TeX/PDF-Formatpaare eine belegbare Generierungsbeziehung suchen (Build-Logs, Protokolle) oder sie weiterhin ohne Kante führen.
