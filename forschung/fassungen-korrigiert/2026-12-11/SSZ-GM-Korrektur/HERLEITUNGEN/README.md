# Herleitungen (Ebene A) der Korrekturfassung – Stand 2026-12-11T22:58:59Z

Verfasser der Herleitungen: ZCode im Auftrag von Lino und Carmen Casu. Jedes Dokument gehört zu den Modulen unter `../korrektur/`;
die Mathlib-Protokolle (`MATHLIB_TYPEN_*.txt`) führen die elaborierten Typen der verwendeten Mathlib-Sätze.

| Dokument | Gegenstand | Stand |
|---|---|---|
| `M1_Grundlagen.md`, `MATHLIB_TYPEN_M1.txt` | Sobolev-Grundlagen, Faltungsbeweis, Skalierung | Abschluss 12:16Z |
| `M1_T02_Kollaps.md` | T02: ungekappter Gravitationskollaps (bewiesen) | Abschluss 12:22Z |
| `M1_T06_Morrey.md` | Stufe R: radiale Integraldarstellung, Kernnormen 12π·r^(1/3) und 4π/r | Zwischenstand 17:48Z |
| `M1_T06_StufeS_Kettenregel.md` | Stufe H-a: schwache Kettenregel des Majoranten (`majorantChainRule`) | Zwischenstand 21:02Z |
| `M1_T06_MorreyMixed.md` | Gesamtherleitung der Stufen R/N/H für die Morrey-Abschätzung | Zwischenstand 20:12Z; Abschnitte 0, 3, 5, 6 sind durch StufeH_b überholt |
| `M1_T06_StufeN2_Darstellungsformel.md`, `MATHLIB_TYPEN_STUFE_N2.txt` | Stufe N Teil 2: Darstellungsformel mit Abschneider, Satz N (Punktversion) | Zwischenstand 21:03Z; die dort als offen vermerkte Stufe H-b ist seither bewiesen |
| **`M1_T06_StufeH_b_MorreyMixed.md`**, `MATHLIB_TYPEN_STUFE_HB.txt` | **Stufe H-b: Mollifikation, Optimierung, exakte Konstante 81√3/(16π), Grenzübergang – `morreyMixed`, `quartic_positive_infimum` (T06), Nichtvakuität** | **maßgeblich (2026-12-11T22:58:59Z)** |
| `M1_T06_Schranke.md` | Korollar: ausdrückliche Schranke min{ℓ/(288√3·G), m*·Q/4} ≤ E_Q⁽⁴⁾ | maßgeblich (2026-12-11T22:58:59Z) |

Die Zwischenstände bleiben mit ihrem Datum unverändert erhalten; wo sie „nicht bewiesen“ oder „offen“ schreiben, gilt der spätere
maßgebliche Stand. Prüfebenen (Kernel, Axiomaudit, Nanoda, Semantik, Nichtvakuität) stehen je Dokument im Abschnitt „Prüfstand“;
Quittungen und Manifest liegen unter `../PRUEFUNG/`.

## Ergänzung vom 12. Dezember 2026 durch Codex

[Strikte Skalierung und Subadditivität für alle positiven Ladungen](M1_Subadditivitaet.md) · [Elaborierte Typen](MATHLIB_TYPEN_SUBADDITIVITAET.txt)

[Ladungsaufteilung und gemeinsames Abschneiden](M1_Schnitt.md) · [Elaborierte Typen](MATHLIB_TYPEN_SCHNITT.txt)

[Gemeinsame Dichte, Ringabschätzungen und Entfernung einer Restkomponente](M1_Konzentration.md)

## Ergänzung vom 13. Dezember 2026 durch ZCode

[Verschiebungsinvarianz und Nichtverschwinden der Materie](M1_Verschiebung_Nichtverschwunden.md) — Translationssinvarianz von Integralen, Integrabilität und L^p (`M1Verschiebung`, 6 Sätze); Verschiebungsinvarianz der schwachen Gradientenrelation (`M1SchwachVerschiebung`, 9 Sätze, inkl. `weakGradient_comp_add_right`); Markov-Chebyshev für die Materiedichte und Nichtverschwinden als erster Baustein der T08-Kompaktheitsstraße (`M1Nichtverschwunden`, 2 Sätze). Befund: die Variablensubstitution `y = x + a` ist in der gepinnten Mathlib bedingungslos (`MeasurePreserving.integral_comp` ohne Integrierbarkeitshypothese). Alle Sätze kernelgeprüft, nur `propext`/`Classical.choice`/`Quot.sound`, 0 `sorryAx`.

## Ergänzung vom 21. Dezember 2026 (T04, T01, T05, T03 sowie T09-Vorarbeiten)

Alle nachfolgenden 17 Module sind unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, **0 `sorry`** und 0 eigenen `axiom`-Deklarationen lokal kompiliert (`OLEAN_OK`). Die Einbindung in das zentrale Voll-Replay (`forschung/module.json` / Nanoda) steht als nächster Schritt nach Abschluss von T09 aus.

| Dokument | Lean-Modul | Ziel | Stand |
|---|---|---|---|
| [M1_FlatTightness.md](M1_FlatTightness.md) | `M1FlatTightness.lean` | T04/T01 | lokal geprüft (`OLEAN_OK`, 0 `sorry`) |
| [M1_FlatClosure.md](M1_FlatClosure.md) | `M1FlatClosure.lean` | **T04** (`FlatCompactnessTarget`) | **bewiesen** (lokal geprüft, 0 `sorry`) |
| [M1_FlatThreshold.md](M1_FlatThreshold.md) | `M1FlatThreshold.lean` | **T01** (`FlatThresholdTarget`) | **bewiesen** (lokal geprüft, 0 `sorry`) |
| [M1_CapCore.md](M1_CapCore.md) | `M1CapCore.lean` | T03/T05 | lokal geprüft (`OLEAN_OK`, 0 `sorry`) |
| [M1_CapSplit.md](M1_CapSplit.md) | `M1CapSplit.lean` | T03/T05 | lokal geprüft (`OLEAN_OK`, 0 `sorry`) |
| [M1_CapBinding.md](M1_CapBinding.md) | `M1CapBinding.lean` | T03/T05 | lokal geprüft (`OLEAN_OK`, 0 `sorry`) |
| [M1_CapTightness.md](M1_CapTightness.md) | `M1CapTightness.lean` | T03/T05 | lokal geprüft (`OLEAN_OK`, 0 `sorry`) |
| [M1_CapDichotomy.md](M1_CapDichotomy.md) | `M1CapDichotomy.lean` | T03/T05 | lokal geprüft (`OLEAN_OK`, 0 `sorry`) |
| [M1_CapNoSplit.md](M1_CapNoSplit.md) | `M1CapNoSplit.lean` | T03/T05 | lokal geprüft (`OLEAN_OK`, 0 `sorry`) |
| [M1_CapClosure.md](M1_CapClosure.md) | `M1CapClosure.lean` | **T05** & **T03** (`CapCompactnessTarget`, `CappedGravityExistenceTarget`) | **bewiesen** (lokal geprüft, 0 `sorry`, Standardaxiome) |
| [M1_RadialHardy.md](M1_RadialHardy.md) | `M1RadialHardy.lean` | T09 (`FinitePlateauTarget`, in Arbeit) | lokal geprüft (`OLEAN_OK`, 0 `sorry`, Standardaxiome) |
| [M1_PlateauCore.md](M1_PlateauCore.md) | `M1PlateauCore.lean` | T09 (`FinitePlateauTarget`, in Arbeit) | lokal geprüft (`OLEAN_OK`, 0 `sorry`, Standardaxiome) |
| [M1_PointCapacity.md](M1_PointCapacity.md) | `M1PointCapacity.lean` | T09 (`FinitePlateauTarget`, in Arbeit) | lokal geprüft (`OLEAN_OK`, 0 `sorry`, Standardaxiome) |
| [M1_PlateauRecovery.md](M1_PlateauRecovery.md) | `M1PlateauRecovery.lean` | T09 (`FinitePlateauTarget`, in Arbeit) | lokal geprüft (`OLEAN_OK`, 0 `sorry`, Standardaxiome) |
| [M1_PlateauAsymptotic.md](M1_PlateauAsymptotic.md) | `M1PlateauAsymptotic.lean` | T09 (`FinitePlateauTarget`, in Arbeit) | lokal geprüft (`OLEAN_OK`, 0 `sorry`, Standardaxiome) |
| [M1_BoundedT08.md](M1_BoundedT08.md) | `M1BoundedT08.lean` | T09 (`FinitePlateauTarget`, in Arbeit) | lokal geprüft (`OLEAN_OK`, 0 `sorry`, Standardaxiome) |
| [M1_BoundedMinimizer.md](M1_BoundedMinimizer.md) | `M1BoundedMinimizer.lean` | T09 (`FinitePlateauTarget`, in Arbeit) | lokal geprüft (`OLEAN_OK`, 0 `sorry`, Standardaxiome) |
| [M1_PlateauDeficit.md](M1_PlateauDeficit.md) | `M1PlateauDeficit.lean` | T09 (`FinitePlateauTarget`, Äquivalenz) | im Voll-Replay `STRENG_NANODA` (21.12.2026) |
| [M1_BoundedExtraction.md](M1_BoundedExtraction.md) | [`T09_Vorarbeiten/M1BoundedExtraction.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1BoundedExtraction.lean) | T09 (`FinitePlateauTarget`, in Arbeit) | kernelgeprüft (`beweisversuche/T09_Vorarbeiten/`, 0 `sorry`, Standardaxiome) |
| [M1_BoundedTightMin.md](M1_BoundedTightMin.md) | [`T09_Vorarbeiten/M1BoundedTightMin.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1BoundedTightMin.lean) | T09 (`FinitePlateauTarget`, in Arbeit) | kernelgeprüft (`beweisversuche/T09_Vorarbeiten/`, 0 `sorry`, Standardaxiome) |
| [M1_PlateauMatterPos.md](M1_PlateauMatterPos.md) | [`T09_Vorarbeiten/M1PlateauMatterPos.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1PlateauMatterPos.lean) | T09 (`FinitePlateauTarget`, in Arbeit) | kernelgeprüft (`beweisversuche/T09_Vorarbeiten/`, 0 `sorry`, Standardaxiome) |
| [M1_PlateauGravityReduction.md](M1_PlateauGravityReduction.md) | [`T09_Vorarbeiten/M1PlateauGravityReduction.lean`](../../../../abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/M1PlateauGravityReduction.lean) | T09 (`FinitePlateauTarget`, Reduktion) | kernelgeprüft (`beweisversuche/T09_Vorarbeiten/`, 0 `sorry`, Standardaxiome) |

Die vier zuletzt ergänzten Module liegen mit ihren `#print axioms`-Compile-Protokollen unter `forschung/abdeckung/dossiers/beweisversuche/T09_Vorarbeiten/` (Lean 4 v4.35.0-rc4, `-DwarningAsError=true`, **0 `sorry`**, ausschließlich Standardaxiome `propext`, `Classical.choice`, `Quot.sound`) – außerhalb des zentralen Voll-Replays, sodass `quittung.json` und `Release`-CI konsistent grün bleiben. **T09** (`FinitePlateauTarget`) bleibt insgesamt **offen**.
