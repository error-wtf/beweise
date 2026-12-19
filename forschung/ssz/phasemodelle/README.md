# SSZ – Phasenmodelle V16 bis V24

Neun kleine Formalentwürfe (Core 0.5 bis 0.13), je Version ein Ordner mit der Lean-Datei und dem ursprünglichen
README als `ENTWURF-README.md`. Stand 10. Dezember 2026: **erstmals kernelgeprüft** – Lean `v4.35.0-rc4`, strenger
Compile, Volldiagnose jedes Theorems, Nanoda. Satz, elaborierter Typ und Axiombasis je Theorem:
[Satzregister](../../SATZREGISTER.md).

| Version | Modul | Thema (Titel des Entwurfs) |
|---|---|---|
| V16 | `Correlation`, `Audit` | Geometry through Correlation |
| V17 | `PhaseRelations` | Geometry from Phase Relations |
| V18 | `AlternatingMode` | The Hidden Alternating Mode |
| V19 | `PhaseStress` | Phase Correlations and Stress-Energy |
| V20 | `CausalPhase` | Causal Phase Geometry and Conservation |
| V21 | `PhaseMass` | Phase Mass |
| V22 | `PhaseBinding` | Phase Binding |
| V23 | `IntrinsicPhaseBinding` | Intrinsic Phase Binding |
| V24 | `DiscretePhaseResonance` | Discrete Phase Resonance |

## Herkunft und Korrekturen

Die Entwürfe stammen aus den Archiven `SSZ_V16` bis `SSZ_V24` vom 9. Dezember 2026 (Hashes der Entwurfsfassung in
[herkunft-20261210.json](../../belege/herkunft-20261210.json)). Jedes pinnt Lean `v4.19.0`, das nie installiert war;
kompiliert wurde keines. Fünf der zehn Dateien blieben bytegleich. In den anderen fünf (`v16/Correlation`,
`v21/PhaseMass`, `v22/PhaseBinding`, `v23/IntrinsicPhaseBinding`, `v24/DiscretePhaseResonance`) wurden überzählige
Taktiken, `<;>`-Ketten und Linter-Hinweise korrigiert, in `v21/PhaseMass.lean` außerdem das Schlüsselwort
`noncomputable` an `massSq` ergänzt (Name, Binder und Rumpf unverändert). Alle Deklarationen sind gegen die
Archivfassungen abgeglichen; keine Aussage wurde geändert.

## V25 (Neuformalisierung vom 18./19. Dezember 2026)

Anders als V16 bis V24 ist [V25](v25/README.md) keine Entwurfsfassung aus einem Archiv, sondern eine Neuformalisierung
mit 25 Dateien: 23 bewiesene oder widerlegte Module (326 öffentliche Aussagen) und zwei offene Tore (32 Aussagen,
nicht bewiesen). Neun eingefrorene Aussagen waren falsch; sieben davon sind formal widerlegt. Was bewiesen, was
offen und was nur unter Voraussetzung gilt, steht in der [V25-Übersicht](v25/README.md).

## Grenzen

Es sind algebraische Vergleichsmodelle: keine Formalisierung der partiellen Differentialgleichungen, keine
Ableitung der Metrik aus den Phasen, keine empirische Bestätigung, keine Autorenfreigabe (siehe die Entwurfs-READMEs).
