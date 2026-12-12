# Manifest der SSZ-Analytik – Lesefassung

Stand 2026-12-11T22:57:23Z (UTC, gemessen). Werkzeug: `werkzeug/manifest.py`.

**Maßgeblich für produktive Forschung ist ausschließlich `2026-12-11/m1/ssz/korrektur/` (Modellversion M1, Testklasse `ContDiff ℝ ∞ test`).** Fassungen mit `ContDiff ℝ ⊤ test` sind historisch (M0), fehlerhaft und nur Archiv.

## 02_CURRENT – produktive Module (20)

| Modul | SHA-256 | Testklasse | erklärte Theoreme | Status | Quittungen |
|---|---|---|---|---|---|
| korrektur.SSZAnalyticTargets | 93b7d12b0e890d26… | ∞ | 0 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.SSZEnergyBridges | f6a494961cb1dffb… | – | 40 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.SSZClosureLogic | 1ae85b84266c0642… | – | 10 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.SSZQuarticGlobal | 30728cb846bf419c… | – | 6 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.SSZQuarticPlateau | 75491e2ba4499954… | – | 15 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.SSZCriticalEndpoint | fa3cee385b0a4c87… | – | 13 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1Grund | fc5cfd0d3f90733e… | – | 35 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1Faltung | c62d3b2dc95c3bcd… | – | 7 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1T06 | 7b85279ecff1a70c… | – | 3 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1Morrey | ba4550ca0add95d8… | – | 44 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1Moll | aa189c9e553285f7… | – | 27 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1Kette | 0ea9cb329938a33d… | – | 33 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1Kern | 5d0625caa92d3711… | – | 20 | GEPRUEFT | korrektur-6 |
| korrektur.M1Potential | 28a21b43a71930f7… | – | 27 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1MorreyMixed | 867d21d6040d7d17… | – | 140 | GEPRUEFT | korrektur-6 |
| korrektur.M1Skalierung | 4d1482a8630af8b5… | – | 12 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1T02 | 2be5c831342f7ff8… | – | 17 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1Vergleich | 05af0c0c7235597d… | – | 5 | GEPRUEFT | korrektur-2, korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1MorreyMixedNichtVakuum | 5494ec9e2770df31… | – | 1 | GEPRUEFT | korrektur-4, korrektur-5, korrektur-6 |
| korrektur.M1T06Schranke | 63ad9bc926668b35… | – | 5 | GEPRUEFT | korrektur-5, korrektur-6 |

Hauptsatzmodule (Importschluss ohne Ausnahme): korrektur.M1T02 (SSZ.M1.unbounded_gravity_collapse); korrektur.M1MorreyMixed (SSZ.M1.morreyMixed, SSZ.M1.quartic_positive_infimum); korrektur.M1MorreyMixedNichtVakuum (SSZ.M1.morreyMixed_nicht_vakuum).

Ausnahmen (Vergleichsmodule): korrektur.M1Vergleich importiert SSZAnalyticTargets (Repo forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean, M0) – Vergleichs- und Brückenmodul (to_legacy, legacy_accepts_false_gradient, Umwandlungen von Parametern und Profilen): weist den Fehler der historischen Testklasse formal nach; steht nicht auf dem Beweisweg von T02 oder T06.

## 01_HISTORICAL – registrierte Fassungen mit WeakGradient-Definition

| ID | SHA-256 | Modell | Testklasse | Vorkommen | Status |
|---|---|---|---|---|---|
| M0-SSZAnalyticTargets-gesamtmanuskript | be6627781317c1c3… | M0 | ⊤ | 42 | FEHLERHAFT: In der gepinnten Mathlib ist ⊤ = ω (analytisch); kompakt getragene analytische Funktionen auf ℝ³ sind 0; die Gradientenrelation ist vakuös |
| M1-Kandidat-MOD-01-Sondierung | b2231d17740abc48… | M1-Kandidat | ((⊤ : ℕ∞) : WithTop ℕ∞) | 1 | Korrekturvorschlag der Modellsondierung MOD-01: Testklasse ((⊤ : ℕ∞) : WithTop ℕ∞) = C^∞, semantisch gleichwertig zur produktiven Fassung, aber Sondie |

## 03_VERIFICATION – Quittungen

| Lauf | Zeitraum (UTC) | Module | Nanoda-Sätze | SHA-256 ergebnis.json |
|---|---|---|---|---|
| pruefung-korrektur-2 | 2026-12-11T21:47:14Z–2026-12-11T21:59:14Z | 18 | 684 | 6c3040b3712ee63c… |
| pruefung-korrektur-4 | 2026-12-11T22:03:10Z–2026-12-11T22:15:39Z | 19 | 687 | 414408226fda013b… |
| pruefung-korrektur-5 | 2026-12-11T22:25:13Z–2026-12-11T22:38:58Z | 20 | 699 | 6213f9be4add3c67… |
| pruefung-korrektur-6 | 2026-12-11T22:42:15Z–2026-12-11T22:57:21Z | 20 | 699 | e66abee127ba6382… |

## Basismodule aus dem Repo (importieren nur Mathlib)

- SSZPotential: forschung/ssz/gesamtmanuskript/SSZPotential.lean (SHA-256 61dc9de941e718db…)
- SSZVariationalLogic: forschung/ssz/gesamtmanuskript/SSZVariationalLogic.lean (SHA-256 fdc116093f46a897…)
- SSZMatterEnergy: forschung/ssz/gesamtmanuskript/SSZMatterEnergy.lean (SHA-256 80468d108d4a93fe…)
- SSZRegularization: forschung/ssz/gesamtmanuskript/SSZRegularization.lean (SHA-256 96dd61140fc7a03f…)

## Kategorien (logische Trennung; Dateien werden nicht verschoben, weil Quittungen und Register Pfade und Hashes binden)

**00_ORIGINALPAPERS – Carmens unveränderte Originalarbeiten**
- Repo forschung/ssz/carmen-core, quellen/ssz-vorlagen (unverändert; hier nur Referenz, nicht im Arbeitsbereich)

**01_HISTORICAL – Historische Formalisierungen einschließlich M0**
- 2026-12-10/**/quellen/SSZ-GM/ (Replay-Sonden; SHA-256 be662778…)
- 2026-12-10/modell-sondierung/quelle/
- 2026-12-11/m1/replay-korrektur-*/quellen/SSZ-GM/
- 2026-12-11/m0-pruefung*
- 2026-12-11/sicherung-*

**02_CURRENT – Aktuelle korrigierte produktive Lean-Quellen (M1)**
- 2026-12-11/m1/ssz/korrektur/ (nur hier)

**03_VERIFICATION – Lean, Nanoda, Hashes und Quittungen**
- 2026-12-11/m1/pruefung-*/ergebnis.json, logs/, sonden/
- 2026-12-11/sicherung-*/

**04_ANALYTICAL_PROOFS – Vollständige mathematische Herleitungen**
- 2026-12-11/m1/HERLEITUNGEN/*.md, MATHLIB_TYPEN_*.txt

**05_RESEARCH – Aktive neue Forschungsarbeiten**
- 2026-12-11/m1/parts/
- 2026-12-11/m1/sonden/ssz/
- 2026-12-11/m1/replay-korrektur-*/

**06_EXPERIMENTS – Numerik und Gegenmodelle**
- 2026-12-10/numerik/
- 2026-12-10/modell-sondierung/

**07_MANUSCRIPTS – SSZ und TOA**
- Repo forschung/ssz/gesamtmanuskript (historische Fassung der Zieldefinitionen: nur Archiv)

**08_HANDOVER – Arbeitsregister und Folgeprompts**
- research-control/ (STATE, NEXT_PROMPT, Register, Checkpoints)
- 2026-12-11/handover-chatgpt/
- ~/.local/share/ssz-coordination/JOURNAL.jsonl

