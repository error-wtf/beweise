# Status der analytischen Hauptziele

Stand des strikten Replays: 2026-12-21T15:38:02Z, Beleg `belege/replay-20261221`. Erzeugt von `tools/build_verification.py` aus [ANALYTISCHE_ZIELE.json](ANALYTISCHE_ZIELE.json) und den Belegen; Maschinenfassung [ANALYTIC_TARGETS_STATUS.json](ANALYTIC_TARGETS_STATUS.json).

**9 Ziele.** Die Spalten M0 geben den historischen Stand wieder (Gruppe SSZ-GM): dort ist kein Ziel formal geschlossen (0); jedes Tor ist bewusst rot und verlangt ein Zertifikat ohne zusätzliche Prämissen, das Torprotokoll zeigt, dass die Konstante nicht existiert. **In der Korrekturfassung M1 (Testklasse C^∞, Gruppe SSZ-GM-Korrektur) sind 8 von 9 Zielen bewiesen: T01, T02, T03, T04, T05, T06, T07, T08.** Der Zieltyp ist wortgleich übernommen, der Satz im Replay STRENG_NANODA. Die übrigen Ziele sind in M1 offen; M0-Ergebnisse werden nicht auf M1 übertragen.

| ID | Ziel | Mathematik (M0) | Abdeckung (M0) | Verifikation (M0) | Zertifikat fehlt (Torprotokoll, M0) | Korrekturfassung M1 | Dossier |
|---|---|---|---|---|---|---|---|
| T01 | `FlatThresholdTarget` (143. Zeile in `SSZAnalyticTargets.lean`) | OPEN | NOT_FORMALIZED | NONE | `SSZExactClosureGate.lean:13:8: error` | **BEWIESEN** – `SSZ.M1.flat_threshold_target` in `korrektur.M1FlatThreshold` (STRENG_NANODA, 42/42 Nanoda) | Abschnitte 1, 2, 4, 5, 6, 7 |
| T02 | `UnboundedGravityCollapseTarget` (152. Zeile in `SSZAnalyticTargets.lean`) | OPEN | NOT_FORMALIZED | NONE | `SSZExactClosureGate.lean:15:8: error` | **BEWIESEN** – `SSZ.M1.unbounded_gravity_collapse` in `korrektur.M1T02` (STRENG_NANODA, 48/48 Nanoda) | Abschnitte 1, 3 |
| T03 | `CappedGravityExistenceTarget` (157. Zeile in `SSZAnalyticTargets.lean`) | OPEN | NOT_FORMALIZED | NONE | `SSZExactClosureGate.lean:16:8: error` | **BEWIESEN** – `SSZ.M1.capped_gravity_existence_target` in `korrektur.M1CapClosure` (STRENG_NANODA, 23/23 Nanoda) | Abschnitte 1, 2, 4, 5, 6 |
| T04 | `FlatCompactnessTarget` (197. Zeile in `SSZAnalyticTargets.lean`) | OPEN | NOT_FORMALIZED | NONE | `SSZExactClosureGate.lean:14:8: error` | **BEWIESEN** – `SSZ.M1.flat_compactness_target` in `korrektur.M1FlatClosure` (STRENG_NANODA, 27/27 Nanoda) | Abschnitte 1, 4, 5, 6 |
| T05 | `CapCompactnessTarget` (206. Zeile in `SSZAnalyticTargets.lean`) | OPEN | NOT_FORMALIZED | NONE | `SSZExactClosureGate.lean:17:8: error` | **BEWIESEN** – `SSZ.M1.cap_compactness_target` in `korrektur.M1CapClosure` (STRENG_NANODA, 23/23 Nanoda) | Abschnitte 4, 5, 6 |
| T06 | `QuarticPositiveInfimumTarget` (163. Zeile in `SSZAnalyticTargets.lean`) | OPEN | NOT_FORMALIZED | NONE | `SSZExactClosureGate.lean:18:8: error` | **BEWIESEN** – `SSZ.M1.quartic_positive_infimum` in `korrektur.M1MorreyMixed` (STRENG_NANODA, 160/160 Nanoda) | Abschnitte 1, 8 |
| T07 | `QuarticSmallChargeTarget` (167. Zeile in `SSZAnalyticTargets.lean`) | OPEN | NOT_FORMALIZED | NONE | `SSZExactClosureGate.lean:19:8: error` | **BEWIESEN** – `SSZ.M1.quartic_small_charge_target` in `korrektur.M1T08Closure` (STRENG_NANODA, 32/32 Nanoda) | Abschnitte 1, 2, 4, 5, 6, 8 |
| T08 | `QuarticCompactnessTarget` (216. Zeile in `SSZAnalyticTargets.lean`) | OPEN | NOT_FORMALIZED | NONE | `SSZExactClosureGate.lean:20:8: error` | **BEWIESEN** – `SSZ.M1.quartic_compactness_target` in `korrektur.M1T08Closure` (STRENG_NANODA, 32/32 Nanoda) | Abschnitte 4, 5, 6, 8 |
| T09 | `FinitePlateauTarget` (210. Zeile in `SSZQuarticPlateau.lean`) | OPEN | NOT_FORMALIZED | NONE | `SSZPlateauGate.lean:17:8: error` | offen | kein Dossier |

Ohne formalen Zieltyp (laut Formalisierungsregister „zusätzlich offen“): **kritischer Endpunkttyp**, **fundamentale Traversal**, **kovariante Gravitation**.

## Zieltypen (Quelltext, unverändert)

### T01 `FlatThresholdTarget` – Zeilen 143 ff. in `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`

```lean
def FlatThresholdTarget (p : Parameters) : Prop :=
  ∃ Qc > 0, ∃ e : ℝ → ℝ,
    (∀ Q > 0, SSZPaper.InfimumWitness (flatFunctional p Q) (e Q)) ∧
    (∀ Q, 0 < Q → Q ≤ Qc → e Q=p.m*Q) ∧
    (∀ Q, Qc < Q → e Q<p.m*Q) ∧
    (∀ Q, 0 < Q → Q < Qc →
      ¬ ∃ f, SSZPaper.GlobalMinimum (flatFunctional p Q) f) ∧
    (∀ Q, Qc ≤ Q → ∃ f, SSZPaper.GlobalMinimum (flatFunctional p Q) f)
```

Inhalt: Es gibt eine kritische Ladung Qc > 0 und einen Infimumszeugen e des flachen Funktionals für jede Ladung Q: für Q ≤ Qc ist e(Q) = m·Q, für Q > Qc liegt es streng darunter; unterhalb der Schwelle gibt es keinen Minimierer, ab der Schwelle (einschließlich des kritischen Punkts) einen.

Beleg: Dossier V3 vom 9.12.2026 begründet das Ziel analytisch im Sobolev-Rahmen und beansprucht keine Kernelzertifikate; sein Abschluss (Abschnitt 10): „Die acht Lean-Theoreme sind noch offen.“ Tor `SSZ-GM/SSZExactClosureGate`, Status `OFFEN_ERWARTET_ROT.

### T02 `UnboundedGravityCollapseTarget` – Zeilen 152 ff. in `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`

```lean
def UnboundedGravityCollapseTarget (p : Parameters) : Prop :=
  ∀ Q > 0,
    SSZPaper.InfimumWitness (gravityFunctional p Q) 0 ∧
      ¬ ∃ u, SSZPaper.GlobalMinimum (gravityFunctional p Q) u
```

Inhalt: Für das Gravitationsfunktional (ohne Deckel) ist für jede Ladung Q > 0 die Null Infimumszeuge, und es existiert kein Minimierer: Kollaps.

Beleg: Dossier V3 vom 9.12.2026 begründet das Ziel analytisch im Sobolev-Rahmen und beansprucht keine Kernelzertifikate; sein Abschluss (Abschnitt 10): „Die acht Lean-Theoreme sind noch offen.“ Tor `SSZ-GM/SSZExactClosureGate`, Status `OFFEN_ERWARTET_ROT.

### T03 `CappedGravityExistenceTarget` – Zeilen 157 ff. in `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`

```lean
def CappedGravityExistenceTarget (p : Parameters) : Prop :=
  ∀ cap > 0, ∀ Q > 0, ∃ e : ℝ,
    SSZPaper.InfimumWitness (capFunctional p cap Q) e ∧
    mstar p*Real.exp (-cap)*Q ≤ e ∧ e < p.m*Q ∧
    ∃ u, SSZPaper.GlobalMinimum (capFunctional p cap Q) u
```

Inhalt: Mit Deckel cap > 0 gibt es für jede Ladung Q > 0 einen Infimum e zwischen m*·exp(−cap)·Q und m·Q und dazu einen Minimierer.

Beleg: Dossier V3 vom 9.12.2026 begründet das Ziel analytisch im Sobolev-Rahmen und beansprucht keine Kernelzertifikate; sein Abschluss (Abschnitt 10): „Die acht Lean-Theoreme sind noch offen.“ Tor `SSZ-GM/SSZExactClosureGate`, Status `OFFEN_ERWARTET_ROT.

### T04 `FlatCompactnessTarget` – Zeilen 197 ff. in `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`

```lean
def FlatCompactnessTarget (p : Parameters) : Prop :=
  ∀ Q > 0, ∀ e < p.m*Q, ∀ seq : ℕ → FlatDomain p,
    MinimizingSequence (flatFunctional p Q) e seq →
    ∃ (f : FlatDomain p) (index : ℕ → ℕ) (shift : ℕ → Space),
      StrictMono index ∧ SSZPaper.GlobalMinimum (flatFunctional p Q) f ∧
      Filter.Tendsto
        (fun n => matterDistanceSq (seq (index n)).1 f.1 (shift n))
        Filter.atTop (nhds 0)
```

Inhalt: Für das flache Funktional trägt jede Minimierungsfolge zu e < m·Q eine Teilfolge, die nach Verschiebung gegen einen Minimierer konvergiert (Abstand im H¹-Sinn).

Beleg: Dossier V3 vom 9.12.2026 begründet das Ziel analytisch im Sobolev-Rahmen und beansprucht keine Kernelzertifikate; sein Abschluss (Abschnitt 10): „Die acht Lean-Theoreme sind noch offen.“ Tor `SSZ-GM/SSZExactClosureGate`, Status `OFFEN_ERWARTET_ROT.

### T05 `CapCompactnessTarget` – Zeilen 206 ff. in `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`

```lean
def CapCompactnessTarget (p : Parameters) : Prop :=
  ∀ cap > 0, ∀ Q > 0, ∀ e : ℝ, ∀ seq : ℕ → CapDomain p cap,
    MinimizingSequence (capFunctional p cap Q) e seq →
    ∃ (u : CapDomain p cap) (index : ℕ → ℕ) (shift : ℕ → Space),
      StrictMono index ∧ SSZPaper.GlobalMinimum (capFunctional p cap Q) u ∧
      Filter.Tendsto (fun n =>
        matterDistanceSq (seq (index n)).1.1 u.1.1 (shift n) +
        fieldDistanceSq (seq (index n)).1.2 u.1.2 (shift n))
        Filter.atTop (nhds 0)
```

Inhalt: Für das gedeckelte Funktional trägt jede Minimierungsfolge eine Teilfolge, die nach Verschiebung gegen einen Minimierer konvergiert (Materie und Feld).

Beleg: Dossier V3 vom 9.12.2026 begründet das Ziel analytisch im Sobolev-Rahmen und beansprucht keine Kernelzertifikate; sein Abschluss (Abschnitt 10): „Die acht Lean-Theoreme sind noch offen.“ Tor `SSZ-GM/SSZExactClosureGate`, Status `OFFEN_ERWARTET_ROT.

### T06 `QuarticPositiveInfimumTarget` – Zeilen 163 ff. in `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`

```lean
def QuarticPositiveInfimumTarget (p : Parameters) : Prop :=
  ∀ Q > 0, ∃ e > 0,
    SSZPaper.InfimumWitness (quarticFunctional p Q) e
```

Inhalt: Für das quartische (quartisch regularisierte) Funktional ist das Infimum für jede Ladung Q > 0 positiv.

Beleg: Dossier V3 vom 9.12.2026 begründet das Ziel analytisch im Sobolev-Rahmen und beansprucht keine Kernelzertifikate; sein Abschluss (Abschnitt 10): „Die acht Lean-Theoreme sind noch offen.“ Tor `SSZ-GM/SSZExactClosureGate`, Status `OFFEN_ERWARTET_ROT.

### T07 `QuarticSmallChargeTarget` – Zeilen 167 ff. in `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`

```lean
def QuarticSmallChargeTarget (p : Parameters) : Prop :=
  ∃ Q0 > 0, ∀ Q, 0 < Q → Q < Q0 →
    ∃ e, SSZPaper.InfimumWitness (quarticFunctional p Q) e ∧
    0 < e ∧ e < p.m*Q ∧
    ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u
```

Inhalt: Für hinreichend kleine Ladung ist das Infimum des quartischen Funktionals positiv, liegt unter m·Q und wird angenommen.

Beleg: Dossier V3 vom 9.12.2026 begründet das Ziel analytisch im Sobolev-Rahmen und beansprucht keine Kernelzertifikate; sein Abschluss (Abschnitt 10): „Die acht Lean-Theoreme sind noch offen.“ Tor `SSZ-GM/SSZExactClosureGate`, Status `OFFEN_ERWARTET_ROT.

### T08 `QuarticCompactnessTarget` – Zeilen 216 ff. in `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`

```lean
def QuarticCompactnessTarget (p : Parameters) : Prop :=
  ∃ Q0 > 0, ∀ Q, 0 < Q → Q < Q0 → ∀ e : ℝ,
    ∀ seq : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e seq →
    ∃ (u : QuarticDomain p) (index : ℕ → ℕ) (shift : ℕ → Space),
      StrictMono index ∧ SSZPaper.GlobalMinimum (quarticFunctional p Q) u ∧
      Filter.Tendsto (fun n =>
        matterDistanceSq (seq (index n)).1.1 u.1.1 (shift n) +
        fieldDistanceSq (seq (index n)).1.2 u.1.2 (shift n) +
        fieldDistanceFourth (seq (index n)).1.2 u.1.2 (shift n))
        Filter.atTop (nhds 0) ∧
      FieldUniformConvergence (fun n => (seq (index n)).1.2) u.1.2 shift
```

Inhalt: Für hinreichend kleine Ladung trägt jede Minimierungsfolge des quartischen Funktionals eine Teilfolge, die nach Verschiebung gegen einen Minimierer konvergiert, auch gleichmäßig im Feld.

Beleg: Dossier V3 vom 9.12.2026 begründet das Ziel analytisch im Sobolev-Rahmen und beansprucht keine Kernelzertifikate; sein Abschluss (Abschnitt 10): „Die acht Lean-Theoreme sind noch offen.“ Tor `SSZ-GM/SSZExactClosureGate`, Status `OFFEN_ERWARTET_ROT.

### T09 `FinitePlateauTarget` – Zeilen 210 ff. in `forschung/ssz/gesamtmanuskript/SSZQuarticPlateau.lean`

```lean
def FinitePlateauTarget (p : Parameters) : Prop :=
  ∃ EStar > 0, ∃ QStar > 0, ∃ e : ℝ → ℝ,
    (∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q)) ∧
    (EStar / p.m < QStar) ∧
    (∀ Q, 0 < Q → Q < QStar →
      e Q < EStar ∧ ∃ u, GlobalMinimum (quarticFunctional p Q) u) ∧
    (∀ Q, QStar ≤ Q → e Q = EStar) ∧
    (∀ Q, QStar < Q → ¬ ∃ u, GlobalMinimum (quarticFunctional p Q) u)
```

Inhalt: Es gibt eine Plateauenergie E* > 0 und eine Ladung Q* > E*/m sowie einen Infimumszeugen e des quartischen Funktionals: unterhalb Q* liegt e unter E* (mit Minimierer), ab Q* ist e konstant E*, oberhalb eines weiteren Schwellwerts gibt es keinen Minimierer.

Beleg: Kein Beweisdossier. Die Quelldatei selbst sagt: „Additional target, not a proof or an axiom. Does not replace the original eight analytic targets.“ Tor `SSZ-GM/SSZPlateauGate`, Status `OFFEN_ERWARTET_ROT.

Korrekturfassung M1: `SSZ.M1.flat_threshold_target` in `forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1FlatThreshold.lean` (3a6e5818114de358…), Modulstatus `STRENG_NANODA`, Zieltyp wortgleich: True. Axiombasis: propext, Classical.choice, Quot.sound. Typ:

```lean
∀ (p : SSZPaper.Korrektur.Analytic.Parameters), SSZPaper.Korrektur.Analytic.FlatThresholdTarget p
```

Korrekturfassung M1: `SSZ.M1.unbounded_gravity_collapse` in `forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1T02.lean` (2be5c831342f7ff8…), Modulstatus `STRENG_NANODA`, Zieltyp wortgleich: True. Axiombasis: propext, Classical.choice, Quot.sound. Typ:

```lean
∀ (p : SSZPaper.Korrektur.Analytic.Parameters), SSZPaper.Korrektur.Analytic.UnboundedGravityCollapseTarget p
```

Korrekturfassung M1: `SSZ.M1.capped_gravity_existence_target` in `forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1CapClosure.lean` (b4104a7b8a7b96c2…), Modulstatus `STRENG_NANODA`, Zieltyp wortgleich: True. Axiombasis: propext, Classical.choice, Quot.sound. Typ:

```lean
∀ (p : SSZPaper.Korrektur.Analytic.Parameters), SSZPaper.Korrektur.Analytic.CappedGravityExistenceTarget p
```

Korrekturfassung M1: `SSZ.M1.flat_compactness_target` in `forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1FlatClosure.lean` (3bd4207f8df7788c…), Modulstatus `STRENG_NANODA`, Zieltyp wortgleich: True. Axiombasis: propext, Classical.choice, Quot.sound. Typ:

```lean
∀ (p : SSZPaper.Korrektur.Analytic.Parameters), SSZPaper.Korrektur.Analytic.FlatCompactnessTarget p
```

Korrekturfassung M1: `SSZ.M1.cap_compactness_target` in `forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1CapClosure.lean` (b4104a7b8a7b96c2…), Modulstatus `STRENG_NANODA`, Zieltyp wortgleich: True. Axiombasis: propext, Classical.choice, Quot.sound. Typ:

```lean
∀ (p : SSZPaper.Korrektur.Analytic.Parameters), SSZPaper.Korrektur.Analytic.CapCompactnessTarget p
```

Korrekturfassung M1: `SSZ.M1.quartic_positive_infimum` in `forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1MorreyMixed.lean` (867d21d6040d7d17…), Modulstatus `STRENG_NANODA`, Zieltyp wortgleich: True. Axiombasis: propext, Classical.choice, Quot.sound. Typ:

```lean
∀ (p : SSZPaper.Korrektur.Analytic.Parameters), SSZPaper.Korrektur.Analytic.QuarticPositiveInfimumTarget p
```

Korrekturfassung M1: `SSZ.M1.quartic_small_charge_target` in `forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1T08Closure.lean` (5183b8cead1b619e…), Modulstatus `STRENG_NANODA`, Zieltyp wortgleich: True. Axiombasis: propext, Classical.choice, Quot.sound. Typ:

```lean
∀ (p : SSZPaper.Korrektur.Analytic.Parameters), SSZPaper.Korrektur.Analytic.QuarticSmallChargeTarget p
```

Korrekturfassung M1: `SSZ.M1.quartic_compactness_target` in `forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1T08Closure.lean` (5183b8cead1b619e…), Modulstatus `STRENG_NANODA`, Zieltyp wortgleich: True. Axiombasis: propext, Classical.choice, Quot.sound. Typ:

```lean
∀ (p : SSZPaper.Korrektur.Analytic.Parameters), SSZPaper.Korrektur.Analytic.QuarticCompactnessTarget p
```

## Grenze

NONE heißt: Das Tor verlangt das Zertifikat, das Torprotokoll zeigt, dass die Konstante nicht existiert. NOT_FORMALIZED bezieht sich auf die Zielproposition selbst. Welche Beweisschritte des Dossiers in Lean vorliegen, ist gesondert je Ziel zu prüfen (Einzeldossiers). Die Felder ohne Zusatz geben den historischen Stand wieder (Modell M0: analyticity test class, die Gradientenrelation ist dort vakuös). korrekturfassung_m1 führt den Stand der Korrekturfassung (M1, Testklasse C^∞) getrennt: BEWIESEN heißt, der wortgleich übernommene Zieltyp ist in der korrigierten Implementierung kernelgeprüft und von Nanoda nachgerechnet. M0-Ergebnisse werden nicht auf M1 übertragen.
