# beweise – Forschung von Carmen Casu und Lino Casu

Wir veröffentlichen unsere eigenen Lean-Formalisierungen, Gegenbeispiele und Arbeitsstände zu **Segmented Spacetime (SSZ)** und zu einem **Volterra-Ansatz zur Riemannschen Vermutung (RH)**. Ihr könnt die Aussagen im Quelltext lesen und direkt zu den Prüfprotokollen springen. Es geht darum, was wir tatsächlich begründet haben – nicht nur darum, wann welche Datei existierte.

## Was wir selbst beigetragen haben

| Eigener Beitrag | Was nachprüfbar ist |
|---|---|
| [SSZ: glatte Profilübergänge](docs/BEITRAEGE.md#1-zwei-glatte-übergänge-im-kanonischen-profil) | Lean zeigt C²-Regularität des konkret definierten Profils für x > 0, einschließlich beider Nähte. Gegenproben erkennen ausgelassene Breitenfaktoren. |
| [SSZ: Zwangsreduktion und Projektion](docs/BEITRAEGE.md#2-zwangsreduktion-ist-nicht-einfach-projektion) | Exakte Schur-Zerlegung unter benannten Voraussetzungen und Gegenprobe gegen das bloße Nullsetzen der eliminierten Koordinate. |
| [SSZ-verwandt: Frequenzvergleiche](docs/BEITRAEGE.md#3-was-ein-frequenzvergleich-nicht-über-krümmung-verrät) | Lean formalisiert das Teleskopieren einer geschlossenen Frequenzkette und den Rindler-Vergleich. Eine Frequenzverschiebung für sich ist kein Krümmungsnachweis. |
| [RH/Volterra: Sprungbedingung](docs/BEITRAEGE.md#4-eine-präzise-volterra-reduktion-statt-eines-vollbeweises) | Lean bindet RH an eine präzise Nichtverschwindungsbedingung. Die dafür benötigte Untergrenze bleibt im eigenen Ansatz offen. |
| [RH: Mellin-Identität](docs/BEITRAEGE.md#5-eine-exakte-mellin-identität-im-euler-bereich) | Die formale Rechnung verknüpft die von-Mangoldt-Rampe, logarithmische Ableitung und Korrekturterme auf Re(s) > 1. |
| [RH: Gegenbeispiel zur skalaren Green-Trennung](docs/BEITRAEGE.md#6-warum-die-skalare-green-trennung-nicht-ausreicht) | Reproduzierte Intervalle zeigen, warum gleiche skalare Produktion kein Zustandsmatching erzwingt. Das widerlegt diesen Beweisschritt, nicht RH. |

[Zu allen sechs Beiträgen mit Satz, Beleg und Grenze →](docs/BEITRAEGE.md)

[Teilbeweise V17 und V18](forschung/teile/README.md) · [Alle neun analytischen Dossiers mit Gegenprüfungen](forschung/abdeckung/dossiers/README.md) · [M0 und M1 im Vergleich](forschung/abdeckung/ANALYTIC_TARGETS_STATUS.md)

[Strikte Skalierung und Subadditivität](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN/M1_Subadditivitaet.md) gelten im quartischen Modell M1 für alle positiven Ladungen. Die Kompaktheit modulo Translationen und die Existenz eines Minimierers bleiben offen.

[Gemeinsame Dichte und Schnittargumente](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN/M1_Konzentration.md) liefern eine positive L⁴-Untergrenze und schließen unter Maskenvoraussetzungen auch eine reine Feldabspaltung aus. Die allgemeine Dichotomie und T08 bleiben offen.

[SSZ-Fortsetzung vom 12. Dezember 2026](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN/M1_Direkte_Schranke.md) – Für jede positive Ladung liegt das quartische Infimum in M1 strikt zwischen null und mQ. Die Annahme des Infimums bleibt offen.

Forschung (Stand des strikten Replays vom 19.12.2026: 433 geprüfte Lean-Module in 41 Gruppen – die Forschungsdateien, die eigenen Quellsätze und die erfassten Arbeitsfassungen, Nachträge und Prüfstücke unter `eigen/` und `projekte/` –, 6843 diagnostizierte Theoreme, alle 6843 mit Nanoda nachgerechnet): [Originalarbeiten und Korrekturen](forschung/ssz/originale/README.md) · [Prüfstand und Grenzen](forschung/PRUEFSTAND.md) · [Modulregister](forschung/REGISTER.md) · [Satzregister](forschung/SATZREGISTER.md) · [Offene Verpflichtungen](forschung/OFFEN.md) · [RH – positive Primzahlinversion und kritischer Verlust](forschung/riemann/prim-inversion/ENDPUNKT.md) · [SSZ – Traversal-Uhr und Äquivalenztest](forschung/ssz/traversal-uhr/README.md) · [SSZ – Gesamtmanuskript V1–V12](forschung/ssz/gesamtmanuskript/README.md) · [SSZ – Carmen Core 0.4](forschung/ssz/carmen-core/README.md) · [SSZ – Phasenmodelle V16 bis V24](forschung/ssz/phasemodelle/README.md) · [SSZ – Phasenmodell V25: goldene Phasendynamik, Katzabbildung, Trägheit, Uhrenrate, Phasenmetrik](forschung/ssz/phasemodelle/v25/README.md) · [RH – Prime Torus Arithmetic Tensor Geometry und exakte Möbius-Producer-Reduktion](forschung/riemann/ptatg/README.md) · [SSZ – Innere Segmentierung, Bloch-Trinität, Trägheit und Symmetrie](forschung/ssz/traversal-uhr/INNERE_SEGMENTIERUNG.md) · [mitbewegte Quelle](forschung/ssz/traversal-uhr/BEWEGTE_QUELLE.md). Dazu das [Mathverify-Korrektur-Overlay](forschung/mathverify-korrektur/README.md): eine falsche Aussage ist widerlegt und ersetzt. Zwei Tore bleiben bewusst rot (die acht analytischen Hauptziele und das neunte Ziel `FinitePlateauTarget`); keines davon ist ein Beweis der physikalischen Zielaussagen. Seit dem 19.12.2026 drei weitere bewusst rote Tore der Gruppe `SSZ-V25`: `OFFEN_CatMapDynamics` (Ergodizität und Mischen der Torusdynamik, 10 Aussagen), `OFFEN_SegmentationReconstruction` (geometrische Rekonstruktion, 22 Aussagen) und `SpiralScalingBounds` (analytische Schranken zur Segmentierung von π, 31 Aussagen) – keine davon bewiesen. In der [Korrekturfassung](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN/README.md) derselben Zieltypen mit glatten Testfunktionen (Modell M1) sind inzwischen vier der neun analytischen Ziele bewiesen – **T02** (Gravitationskollaps: `SSZ.M1.unbounded_gravity_collapse`), **T06** (positives quartisches Infimum: `SSZ.M1.quartic_positive_infimum`, über `SSZ.M1.morreyMixed` mit der exakten Konstante 81√3/(16π)), **T08** (quartische Kompaktheit modulo Translationen: `SSZ.M1.quartic_compactness_target`) und **T07** (Existenz globaler Minimierer bei kleiner Ladung: `SSZ.M1.quartic_small_charge_target`) –, Zieltyp wortgleich übernommen, `STRENG_NANODA`, ohne zusätzliche Prämisse; die anderen fünf Ziele bleiben auch dort offen. Der Stand beider Modellstände ist getrennt in [ANALYTIC_TARGETS_STATUS.md](forschung/abdeckung/ANALYTIC_TARGETS_STATUS.md) ausgewiesen.

> **Under construction.** Die eigene SSZ-Forschung ist nicht abgeschlossen. Das Repository enthält **keinen eigenen Vollbeweis von RH**. SSZ und RH/Volterra sind getrennte Forschungsstränge. Weitere Beweise, Gegenbeispiele und Korrekturen kommen mit prüfbaren Nachweisen hinzu; offene Aussagen bleiben offen.

## Aktueller Verifikationsstand (19.12.2026)

| Kennzahl | Stand (`forschung/belege/quittung.json`) |
|---|---|
| Forschungsgruppen im strikten Replay | **41** (`forschung/module.json`, 47 Gesamtgruppen inkl. Vorlagen/Kontrollen) |
| Gezählte Lean-Module | **433** (556 Modulzeilen, 0 Ausnahmen) |
| Diagnostizierte Theoreme (inkl. Hilfssätze) | **6843** (`3612` explizit im Quelltext deklariert, `2292` `#print axioms`-Abfragen, der Rest automatisch erzeugte Gleichungslemmata und Hilfssätze) |
| Mit unabhängigem Kernel **Nanoda** nachgerechnet | **6843** (`0` fehlgeschlagen, `-DwarningAsError=true`, nur `propext`, `Classical.choice`, `Quot.sound`) |
| Bewusst rote Prüftore | **17** (jedes mit vorgesehenem Fehlerbild geprüft rot; seit dem 19.12.2026 drei in `SSZ-V25`) |
| Gesamte Verifikationsdatenbank (`tools/build_verification.py`) | **7190** Deklarationen (`kernel 7190 OK`, `nanoda 7190 OK`) |

## Forschungsstränge im Überblick

### 1. Segmented Spacetime (SSZ) — Carmens Grundlagen, Traversal-Uhr & Tensorstruktur
- **Originalarbeiten & Grundlagen:** [forschung/ssz/originale/](forschung/ssz/originale/README.md) — u. a. [BasicsFundament.lean](forschung/ssz/originale/BasicsFundament.lean) (D044 `N₀ = 4` aus Vierteldrehung, `D_in_out`, Interferenz-Kreuzterme `F = (∑ fᵢ)²` vs. `N = ∑ fᵢ²`, tetraedrischer Segmenttensor) sowie [Gradient.lean](forschung/ssz/originale/Gradient.lean) (Eindeutigkeit & maximales Lösungsintervall).
- **Carmen Core & Gesamtmanuskripte:** [Carmen Core 0.4](forschung/ssz/carmen-core/README.md), [Gesamtmanuskript V1–V12](forschung/ssz/gesamtmanuskript/README.md), [Phasenmodelle V16–V24](forschung/ssz/phasemodelle/README.md).
- **Traversal-Uhr, Trägheit & Tensorzerlegung:** [INNERE_SEGMENTIERUNG.md](forschung/ssz/traversal-uhr/INNERE_SEGMENTIERUNG.md) — inkl. [DynamicalInertiaAndBranches.lean](forschung/ssz/traversal-uhr/DynamicalInertiaAndBranches.lean) (3-Uhren-Ordnung, Zweig-No-Go), [LatticeForceAndRingWalk.lean](forschung/ssz/traversal-uhr/LatticeForceAndRingWalk.lean) (Sagnac-Ring-Walk, IBP-Trennung) und [TensorDecompositionAndTetrahedra.lean](forschung/ssz/traversal-uhr/TensorDecompositionAndTetrahedra.lean) (orthogonale Zerlegung `9 = 1 + 5 + 3`, tetraedrische Isotropie `∑ n_a⊗n_a = (4/3)I₃`).

### 2. Quartisches Variationsmodell M1 (`SSZ-GM-Korrektur`)
- **Bewiesen (`STRENG_NANODA`):** **T02** (`SSZ.M1.unbounded_gravity_collapse`), **T06** (`SSZ.M1.quartic_positive_infimum` über `morreyMixed` mit exakter Konstante `81√3/(16π)`), **Bindung & strikte Subadditivität** `e(Q+P) < e(Q) + e(P)` ([M1Bindung.lean](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1Bindung.lean), [M1Subadditivitaet.lean](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1Subadditivitaet.lean)).
- **T08→T07 Kompaktheitsstraße (P1–P4):** [M1GemeinsameTightness.lean](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1GemeinsameTightness.lean), [M1StrafferSchwanz.lean](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1StrafferSchwanz.lean), [M1TranslierteSchranken.lean](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1TranslierteSchranken.lean) (ursprungszentrierte Tightness), [M1ClarksonL4.lean](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1ClarksonL4.lean) (Clarkson-$L^4$ & gewichteter Gradient $Z_n = e^{y_n/2} D y_n$) sowie [M1SchwacheKompaktheit.lean](forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1SchwacheKompaktheit.lean) (Hilbertraum-Sequenzkompaktheit via Banach–Alaoglu).
- **Offen:** Volle $L^2(\mathbb{R}^3)$-Instanziierung, Rellich-Kompaktheit, Grenzzulässigkeit, Energiegleichheit (`T08` `QuarticCompactnessTarget` und `T07`).

### 3. `SSZ-Fusion` — Isolierter Forschungszweig (Momentenhierarchie & Uhren-Kovarianz)
- Dokumentation: [forschung/ssz/fusion/README.md](forschung/ssz/fusion/README.md) · Lean-Modul: [TetrahedralMomentsAndClocks.lean](forschung/ssz/fusion/TetrahedralMomentsAndClocks.lean) (`31` Replay-Theoreme, `13` `#print axioms`-Deklarationen).
- **Inhalt:** Tetraedrische Momente 1.–4. Ordnung inkl. No-Go `tet_third_moment_nonzero` ($\frac{1}{3\sqrt{3}} \neq 0$), antipodales Verschwinden ungerader Momente, 14-Punkte-Quadratur ($\langle x^4\rangle=\frac{1}{5}$, $\langle x^2 y^2\rangle=\frac{1}{15}$, Sechstes-Moment-Defekt $\frac{4}{315}$), Uhren-Kovarianzzerlegung, Invarianz des Torus-Windungsverhältnisses (`torus_winding_clock_invariant`) und Quanten-No-Go `purity_energy_independence`.

### 4. Unabhängige Riemann-Forschung (RH / Volterra / Torus / Vaughan)
- **Volterra- & Xi-Strang:** [`eigen/riemann/replay/src/`](eigen/riemann/replay/src/) (`TraceCriterion.lean`, `ConditionalConsumer.lean`, `RiemannXiKernel.lean`, `RHXiSeam.lean`) und [`forschung/riemann/xi/`](forschung/riemann/xi/XiFourierReduction.lean).
- **Primzahlinversion, Torus, Chebyshev & Vaughan-Mellin:** [forschung/riemann/prim-inversion/README.md](forschung/riemann/prim-inversion/README.md) & [Phase-II/III-Synthese](forschung/riemann/phase2/RH_MASTER_PROOF.md):
  - [ModularPhaseMod9.lean](forschung/riemann/prim-inversion/ModularPhaseMod9.lean), [LandauMellinBridge.lean](forschung/riemann/prim-inversion/LandauMellinBridge.lean), [TorusMoebiusMellin.lean](forschung/riemann/prim-inversion/TorusMoebiusMellin.lean), [DirectedCorrelationAndTorus.lean](forschung/riemann/prim-inversion/DirectedCorrelationAndTorus.lean), [NearFrequencyAndEulerGap.lean](forschung/riemann/prim-inversion/NearFrequencyAndEulerGap.lean)
  - [SignedNearFrequencyProducer.lean](forschung/riemann/prim-inversion/SignedNearFrequencyProducer.lean) (abgeschnittene $c_H(n)$, Vorzeichen $-B = S = I$, Einzelfrequenz vs. Paar-Abstand, `H=2`-Gegenbeispiel)
  - [ChebyshevRamp.lean](forschung/riemann/prim-inversion/ChebyshevRamp.lean) ($A(X)=\int_1^X \psi(t)/t^2\,dt$ und $R'(X)=(\psi(X)-X)/X^2$)
  - [MoebiusMangoldt.lean](forschung/riemann/prim-inversion/MoebiusMangoldt.lean) ($(\mu*\Lambda)(n)=-\mu(n)\log n$ und Torus-Fourier-Brücke $M_H\Lambda_H$)
  - [VaughanKernelMellin.lean](forschung/riemann/prim-inversion/VaughanKernelMellin.lean) (Nullmoment von $W(y)=y^2\varphi''(y)$, $\widehat{K}_M(s)=\zeta(1+s)\widehat{W}_M(s)$ und Zeta-gewichtete Torus-Darstellung)
- **Offen:** Unbedingter arithmetischer Nachweis der einseitigen kritischen Schranke (`UNCONDITIONAL_ONE_SIDED_ARITHMETIC_PRODUCER` / $R(X) \le C_\varepsilon X^{-1/2+\varepsilon}$) sowie analytische Fortsetzung von $\widehat{K}_M(s)$ auf $\operatorname{Re}(s)=-1/2$.

## Quellen, Nachweise und Reproduktion

| Interesse | Einstieg |
|---|---|
| Ein bestimmter eigener Satz oder Modulstand | [Modul- und Beweisregister](docs/MODULE.md) mit Signaturen, konkreten Quellzeilen, Beweishinweisen, Datei-Hashes und Datierung. |
| Segmented Spacetime (SSZ) | [Leseführung und Beweisgrenzen](docs/SSZ.md), [Dateiindex und Fassungen](docs/SSZ-REGISTER.md): von D/N, Traversal und Transport bis zu Operatoren, P0 und Portal V2. |
| SSZ-verwandte Beweise | [Bezüge, Vergleichsmodelle und Hilfssätze](docs/SSZ-VERWANDT.md) mit [Fassungsregister](docs/SSZ-VERWANDT-REGISTER.md); eigene Schublade für Prüfmethodik und Gegenproben. |
| Vollständiges Mathverify-Projekt | [Projektstand, ZIP und Reproduktion](docs/MATHVERIFY.md): alle 36 aktuellen Lean-Dateien in Originalstruktur, getrennte Archivfassung und Einzelnachweise aus Lean; seit dem 10.12.2026 mit striktem Replay über ein [Korrektur-Overlay](forschung/mathverify-korrektur/README.md). |
| Was die eigenen Resultate zusammen bedeuten | [Mathematische Leseführung und Grenzen](docs/METHODIK.md), [RH-Forschungsstand und offene Ziele](quellen/riemann-forschung/CURRENT_STATE.md). |
| Autoren, Datierung und Rechte | [AUTHORS](AUTHORS.md), [Zitiervorschlag](CITATION.cff), [Quellen](docs/QUELLEN.md), [Lizenz nach Bereich](docs/LIZENZEN.md). |
| Was ist verifiziert, was offen? | [Offene Verpflichtungen](forschung/OFFEN.md): verifizierte Teilresultate gegen offene mathematische Ziele und physikalische Hypothesen. |
| Was wurde geprüft? | [Prüfstatus jeder Dateifassung](docs/PRUEFSTATUS.md), [Reproduktion](docs/REPRODUZIEREN.md) und [Gegenproben](docs/GREEN-GEGENBEISPIEL.md). |
| Welche Beweisschritte hängen zusammen oder fehlen? | [Leseführung](docs/LESEWEGE.md) und [RH-Forschungsindex](docs/RH-FORSCHUNGSINDEX.md). |
| Wie werden Beweise oder Widerlegungen ergänzt? | [Pflegeanleitung](docs/PFLEGE.md): Herkunft, Satz, Prüfbelege und Abnahme. |
| Was ist nur historisch verzeichnet? | [Abdeckung](register/abdeckung.json), [Fundstellenliste](register/historische-fundstellen.tsv), [Archivgrenzen](docs/ARBEITSSTAND.md). |

## Orientierung im Repository

- `forschung/`: aktiver Forschungsstand; die Modulliste `forschung/module.json` führt 556 Modulzeilen in 47 Gruppen (seit dem 10.12.2026 in einem strikten Replay geprüft: 433 gezählte Module, 4 Abhängigkeiten, 17 bewusst rote Tore, seit dem vierzehnten Lauf jedes mit dem in der Modulliste vorgesehenen Fehlerbild; seit dem 11.12.2026 keine ausgenommene Datei mehr: 83 streng geprüfte Fassungszeilen für 79 Dateien – 35 separat versionierte reparierte Fassungen (3 davon mit dokumentierter Aussageänderung), 42 unveränderte Dateien unter Hilfsname oder eigenem Bauordner, 2 Prüfskripte je gegen drei Fassungen –, dazu 20 Vorlagen (Originale dokumentierter Korrekturen: selbst nicht kompiliert, per Hash an die geprüfte Fassung gebunden), 2 bytegleiche Doppelgaben, 1 bestandener Axiom-Prüfaufbau – zusammen mit den 3 neuen bewusst roten Toren die 105 am 10.12.2026 ausgeschlossenen Dateien –, dazu 1 weiteres bewusst rotes Tor außerhalb der 105 (`ClosureEvaluatorSoundness.red`, ein roter Stummel mit offenem `sorry`), seit dem vierzehnten Lauf mit dem vorgesehenen Fehlerbild geprüft rot – und dazu 3 weitere bewusst rote Tore der Gruppe `SSZ-V25` vom 19.12.2026, die nie zu den 105 gehörten (`OFFEN_CatMapDynamics`, `OFFEN_SegmentationReconstruction`, `SpiralScalingBounds`; Aufschlüsselung und Grenzen im Prüfstand), seit den weiteren Läufen auch die eigenen Quellsätze `eigen/riemann/replay/src`, `eigen/ssz/ergaenzungen/portal-v2`, vier verwandte Beweise und die zehn Sammeldateien der Fassungen v1 bis v11: RH unter `forschung/riemann/prim-inversion/`, SSZ unter `forschung/ssz/`, Mathverify-Korrekturen unter `forschung/mathverify-korrektur/`. Modulliste `forschung/module.json`, Replay-Werkzeug `forschung/replay.py`, Quittung `forschung/belege/quittung.json` mit Rohbelegen, [Modulregister](forschung/REGISTER.md), [Satzregister](forschung/SATZREGISTER.md) und [Prüfstand](forschung/PRUEFSTAND.md).
- `eigen/riemann/replay/src/`: eigener, klar abgegrenzter Quellsatz von Theta-/Xi-/Mellin- und Volterra-Resultaten bis zu endlichen arithmetischen Bausteinen. Der Replay startet mit neuem lokalen Build-Verzeichnis; verwendete Bibliotheks-Caches sind gesondert ausgewiesen. Seit dem 10.12.2026 ist der Quellsatz zusätzlich Teil des strikten Replays ([Satzregister](forschung/SATZREGISTER.md)).
- `eigen/riemann/lean-bridge/` und `eigen/riemann/math-verify/`: Fassungen aus der ursprünglichen Suite und dem Arbeitsbestand. Gleichlautende Namen sind kein Identitäts- oder Gültigkeitsbeweis.
- `eigen/ssz/`: isolierte Physik- und Algebra-Fassungen einschließlich archivierter älterer und neuerer Lean-Arbeitsstände und markierter Kontrollen. Nicht in die RH-Beweiskette integriert; [Fundstellen und Abdeckungsgrenzen](docs/SSZ-REGISTER.md). Portal V2 ist seit dem 10.12.2026 strikt geprüft; der Belegstand jeder Datei steht im [Prüfstatus je Datei](docs/PRUEFSTATUS.md).
- `eigen/ssz-verwandt/`: fachlich angebundene Lean-Hilfssätze, Vergleichsmodelle und Prüfmethoden außerhalb der SSZ-Kernablage. Vorhandene bytegleiche Fassungen sind im Register verlinkt, nicht doppelt kopiert.
- `eigen/methodik/`: kleine mathematische Hilfsmodule und API-/Negativproben. Ein absichtlich unvollständiges Prüfziel zählt nicht als Beweis.
- `projekte/mathverify/`: vollständiger Schnappschuss in der ursprünglichen Projektstruktur, mit zwei Einstiegsmodulen, Lake-Pins und separat erhaltenem historischem ZIP.
- `third-party/alpoge-sernau-20261125/`: der gepinnte vollständige Tree der kürzeren Formalisierung mit Original-Lizenz/Notice/Attribution und vielen externen Literaturpfaden. Das unlizenzierte Erstarchiv ist [mit vollständigem Mitgliederindex und Abruf](docs/ALPOEGE.md) referenziert, nicht neu verteilt.
- `quellen/`: ausgewählte Originallektüre zu den eigenen Projekten; unter [quellen/ssz-vorlagen/](quellen/ssz-vorlagen/README.md) die unveränderten Vorlagen aller am 10.12.2026 korrigierten Forschungsdateien (69 Lean-Dateien, darunter die zehn Sammeldateien der Fassungen v1 bis v11 unter [fassungen-v1-bis-v11/](quellen/ssz-vorlagen/fassungen-v1-bis-v11/README.md), mit [Abgleich](quellen/ssz-vorlagen/fassungen-v1-bis-v11/ABGLEICH.json) aller 24 Lean-Ordner der Ablage). Pfade in historischen Dokumenten können sich auf ihren Ursprungskontext beziehen, nicht auf dieses Repo.
- `register/`: Hash-gebundene Datei- und Fundstellendaten; maschinenlesbarer Quelltextindex `deklarationen-quelltext.json`. Datei- und Satzanzahlen sind verschiedene Einheiten. Lokal-only-Dateien sind nicht Bestandteil eines GitHub-Klons.

## Schnell prüfen

```sh
python3 -IB tools/check_release.py
```

Für einen neuen Lean-Lauf: [Projekt-Pins, Replay und Interpretation der Quittungen](docs/REPRODUZIEREN.md). Der Schnellcheck prüft die archivierten Belege, baut Lean aber nicht neu. Änderungen stehen im [CHANGELOG](CHANGELOG.md). Zum Lesen und Klonen des öffentlichen Repos sind keine GitHub-Zugangsdaten erforderlich.

## Externe Referenz: Alpöge / Sernau

Der publizierte RH-/GRH-Beweis von Levent Alpöge ist **nicht unsere Arbeit**. Die [separate Dokumentation](docs/ALPOEGE.md) weist die Originalquelle, Verifikation und Bearbeitungsrollen aus. Enthalten sind die beiden lizenzierten Überarbeitungen von Luke Sernau und Kollegium ([lesbar](third-party/alpoge-sernau-20261125/grh/GUIDE.md), [kompakt](third-party/alpoge-sernau-20261125/grh-compact/GUIDE.md)); die unlizenzierte Erstfassung ist indexiert und verlinkt, nicht mitkopiert.

**English:** This repository presents Carmen Casu and Lino Casu’s own Lean formalizations, counterexamples and ongoing SSZ and RH/Volterra research. Start with [Our contributions](docs/BEITRAEGE.md) for precise statements, source code and replay logs. Our work is not a proof of RH. [Alpöge/Sernau](docs/ALPOEGE.md) is a separately credited external reference.

Eigene Rechte und neue Dokumentation: [ACSL 1.4](LICENSE), Copyright © 2026 Carmen Casu und Lino Casu. Fremde Anteile behalten ihre Originalbedingungen. Aus Gründen der Rechteklarheit und Nachvollziehbarkeit werden nicht sicher zugeordnete historische Quellen nicht pauschal als eigenes Werk neu lizenziert.
