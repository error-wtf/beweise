# Abdeckung der Manuskriptaussagen durch formale Beweise

Erzeugt von `tools/check_coverage.py`; Replay-Beleg `belege/replay-20261210` (3165 Theoreme in 267 Modulen).

Jede Aussage (Claim) eines Manuskripts hat eine feste Nummer, ein wörtliches Zitat mit Fundstelle, einen mathematischen Status, einen Abdeckungsgrad und – soweit Lean-Sätze genannt sind – den aus dem Replay-Beleg belegten Verifikationsstatus. Die Verifikation ist nie die Behauptung eines Auditors: Jede genannte Lean-Konstante muss im elaborierten Typprotokoll des strikten Replays stehen. Automatisch erzeugte Hilfssätze (1475 in den geprüften Einheiten) sind Beweisbestandteile ohne Manuskriptgegenstand und werden nicht gezählt.

Abdeckungsgrade: FULLY_FORMALIZED (ein kernelgeprüfter Lean-Satz von gleicher Stärke und gleichem Inhalt), PARTIALLY_FORMALIZED (nur Teil, Spezialfall, schwächere Folgerung, Voraussetzung, Definition oder Notation), NOT_FORMALIZED (kein Bezug), NOT_APPLICABLE (keine mathematische Aussage, die eines Beweises fähig ist).

## Gesamtzahl

1442 Aussagen in 23 geprüften Einheiten.

**Davon analytisch bewiesene Sätze (Satzart mit Beweis im Manuskript): 91. Hiervon vollständig formalisiert: 40; teilweise: 24; nicht: 27.**
Alle Aussagen: vollständig 153, teilweise 210, nicht 647, nicht anwendbar 432. Darunter 119 Definitionen: vollständig 23, teilweise 11, nicht 85.

**Nur in Lean bewiesen, im Manuskript ohne Beweis (behauptet oder bedingt): 90 Aussagen.** Hier schließt die formale Beweisführung eine Lücke des Manuskripts; das Manuskript selbst erbringt den Beweis nicht.

| Mathematischer Status | Abdeckung | Anzahl |
|---|---|---:|
| CONDITIONAL | FULLY_FORMALIZED | 16 |
| CONDITIONAL | NOT_FORMALIZED | 99 |
| CONDITIONAL | PARTIALLY_FORMALIZED | 35 |
| DEFINITION | FULLY_FORMALIZED | 23 |
| DEFINITION | NOT_APPLICABLE | 3 |
| DEFINITION | NOT_FORMALIZED | 86 |
| DEFINITION | PARTIALLY_FORMALIZED | 11 |
| NOT_APPLICABLE | NOT_APPLICABLE | 322 |
| NUMERICAL_ONLY | NOT_APPLICABLE | 2 |
| NUMERICAL_ONLY | NOT_FORMALIZED | 45 |
| NUMERICAL_ONLY | PARTIALLY_FORMALIZED | 10 |
| OPEN | FULLY_FORMALIZED | 74 |
| OPEN | NOT_APPLICABLE | 71 |
| OPEN | NOT_FORMALIZED | 373 |
| OPEN | PARTIALLY_FORMALIZED | 127 |
| PHYSICAL_POSTULATE | NOT_APPLICABLE | 30 |
| PHYSICAL_POSTULATE | NOT_FORMALIZED | 7 |
| PHYSICAL_POSTULATE | PARTIALLY_FORMALIZED | 2 |
| PROVEN_ANALYTIC | FULLY_FORMALIZED | 40 |
| PROVEN_ANALYTIC | NOT_FORMALIZED | 28 |
| PROVEN_ANALYTIC | PARTIALLY_FORMALIZED | 25 |
| REFUTED | NOT_FORMALIZED | 6 |
| UNKLAR | NOT_APPLICABLE | 4 |
| UNKLAR | NOT_FORMALIZED | 3 |

## Einheiten

| Einheit | Titel | Aussagen | Satzart | FULLY | PARTIELL | NICHT | N/A | Gegenprüfung |
|---|---|---:|---:|---:|---:|---:|---:|---|
| D008 | V21 – Mass Resonance Binding (TeX) | 44 | 30 | 0 | 9 | 24 | 11 | VOLLSTAENDIG |
| D016 | V17 – Geometry from Phase Relations (TeX) | 54 | 33 | 0 | 7 | 30 | 17 | VOLLSTAENDIG |
| D025 | V16 – Geometry through Correlation (TeX) | 66 | 39 | 0 | 10 | 38 | 18 | FEHLERHAFT: 20 berichtigt (eingetragen), 1 übersehen |
| D028 | Forschungsbericht V8 | 51 | 20 | 0 | 0 | 32 | 19 | FEHLERHAFT: 3 berichtigt (noch nicht eingetragen) |
| D032 | V11-Forschungsnachtrag (TeX) | 75 | 48 | 3 | 27 | 26 | 19 | FEHLERHAFT: 1 berichtigt (eingetragen) |
| D033 | Sagnac.pdf | 56 | 33 | 0 | 0 | 37 | 19 | FEHLERHAFT: 1 berichtigt (noch nicht eingetragen) |
| D034 | TOA V0.1 – Synthese (TeX) | 135 | 64 | 0 | 0 | 74 | 61 | FEHLERHAFT: 6 berichtigt (eingetragen) |
| D036 | Original: Emergent Spatial Axes from Orthogonal Temporal Interference | 32 | 8 | 0 | 0 | 12 | 20 | FEHLERHAFT: 1 berichtigt (noch nicht eingetragen) |
| D037 | Original: Segmented Spacetime and the Dark Star Problem | 31 | 23 | 0 | 0 | 23 | 8 | LUECKENHAFT: 1 berichtigt (noch nicht eingetragen), 3 übersehen |
| D041 | Original: Geometric Resolution of the Lorentz Indeterminacy at v=0 | 33 | 18 | 0 | 3 | 18 | 12 | LUECKENHAFT: 0 berichtigt (eingetragen), 1 übersehen |
| D043 | Original: Local Lorentz Invariance and Frame Dragging | 39 | 20 | 0 | 1 | 24 | 14 | LUECKENHAFT: 1 berichtigt (noch nicht eingetragen), 1 übersehen |
| D045 | Original: Additive Decomposition of the Observed Light-Travel Time | 26 | 5 | 0 | 0 | 11 | 15 | VOLLSTAENDIG |
| D049 | Original: Dual Velocities in Segmented Spacetime | 35 | 20 | 0 | 0 | 25 | 10 | FEHLERHAFT: 2 berichtigt (noch nicht eingetragen) |
| D058 | V22 – Resonance Confinement Phase Dynamics (TeX) | 52 | 36 | 2 | 4 | 36 | 10 | FEHLERHAFT: 7 berichtigt (eingetragen) |
| D059 | V19 – Phase Correlations Stress Energy (TeX) | 60 | 38 | 1 | 10 | 29 | 20 | FEHLERHAFT: 2 berichtigt (eingetragen) |
| D061 | V24 – Discrete Phase Resonance (TeX) | 49 | 30 | 0 | 7 | 34 | 8 | FEHLERHAFT: 1 berichtigt (eingetragen) |
| D069 | V18 – The Hidden Alternating Mode (TeX) | 37 | 22 | 0 | 12 | 17 | 8 | FEHLERHAFT: 2 berichtigt (eingetragen) |
| D074 | V20 – Causal Phase Geometry Conservation (TeX) | 64 | 32 | 2 | 9 | 34 | 19 | FEHLERHAFT: 26 berichtigt (eingetragen), 1 übersehen |
| D075 | Carmen Core Lean 0.1 – core/paper.tex | 179 | 95 | 71 | 28 | 16 | 64 | LUECKENHAFT: 9 berichtigt (noch nicht eingetragen), 1 übersehen |
| D076 | V15 – Back to the Core, paper.tex | 134 | 94 | 52 | 40 | 21 | 21 | FEHLERHAFT: 6 berichtigt (eingetragen), 6 übersehen |
| D077 | V15 – Kapitel Momententransport (TeX) | 66 | 37 | 5 | 25 | 21 | 15 | FEHLERHAFT: 2 berichtigt (eingetragen) |
| D078 | V14 – Kapitel Rapiditätskarte (TeX) | 69 | 43 | 16 | 11 | 27 | 15 | FEHLERHAFT: 4 berichtigt (eingetragen) |
| D079 | V23 – Intrinsic Phase Binding (TeX) | 55 | 34 | 1 | 7 | 38 | 9 | FEHLERHAFT: 6 berichtigt (eingetragen), 2 übersehen |

## Lean-Sätze ohne zugehörige Manuskriptaussage

Vom Werkzeug gezählt: Sätze der Lean-Gruppen einer Einheit, die von keiner Aussage dieser Einheit genannt werden. Sie sind geprüft, aber es ist nicht belegt, welche Aussage des Manuskripts sie tragen.

- D028: 384 – `inj`, `injEq`, `sizeOf_spec`, `GPos`, `bPos`, `ellPos`, `lamLt`, `lamPos`, `mPos`, `inj`, `injEq`, `sizeOf_spec` …
- D032: 340 – `inj`, `injEq`, `sizeOf_spec`, `GPos`, `bPos`, `ellPos`, `lamLt`, `lamPos`, `mPos`, `inj`, `injEq`, `sizeOf_spec` …
- D033: 19 – `acoustic_angle`, `flrw_quadratic_pullback`, `normalization`, `proper_hubble`, `strictMono_time`, `wrong_angle_factor`, `closed_chain`, `indistinguishable`, `eq_1`, `open_chain`, `eq_1`, `flat_measure_chain` …
- D036: 19 – `acoustic_angle`, `flrw_quadratic_pullback`, `normalization`, `proper_hubble`, `strictMono_time`, `wrong_angle_factor`, `closed_chain`, `indistinguishable`, `eq_1`, `open_chain`, `eq_1`, `flat_measure_chain` …
- D037: 19 – `acoustic_angle`, `flrw_quadratic_pullback`, `normalization`, `proper_hubble`, `strictMono_time`, `wrong_angle_factor`, `closed_chain`, `indistinguishable`, `eq_1`, `open_chain`, `eq_1`, `flat_measure_chain` …
- D041: 17 – `acoustic_angle`, `flrw_quadratic_pullback`, `normalization`, `proper_hubble`, `strictMono_time`, `wrong_angle_factor`, `closed_chain`, `indistinguishable`, `eq_1`, `open_chain`, `eq_1`, `flat_measure_chain` …
- D043: 18 – `acoustic_angle`, `flrw_quadratic_pullback`, `normalization`, `proper_hubble`, `strictMono_time`, `wrong_angle_factor`, `closed_chain`, `indistinguishable`, `eq_1`, `open_chain`, `eq_1`, `flat_measure_chain` …
- D045: 19 – `acoustic_angle`, `flrw_quadratic_pullback`, `normalization`, `proper_hubble`, `strictMono_time`, `wrong_angle_factor`, `closed_chain`, `indistinguishable`, `eq_1`, `open_chain`, `eq_1`, `flat_measure_chain` …
- D049: 19 – `acoustic_angle`, `flrw_quadratic_pullback`, `normalization`, `proper_hubble`, `strictMono_time`, `wrong_angle_factor`, `closed_chain`, `indistinguishable`, `eq_1`, `open_chain`, `eq_1`, `flat_measure_chain` …
- D075: 138 – `eq_1`, `eq_1`, `eq_1`, `eq_1`, `eq_1`, `eq_1`, `eq_1`, `chart_beta_isotropic`, `chart_beta_isotropic_derivative`, `chart_coeff_inverse`, `chart_coeff_roundtrip`, `chart_directed_minus` …
- D076: 58 – `eq_1`, `eq_1`, `eq_1`, `chart_eta_reverse`, `chart_eta_zero`, `chart_even_reverse`, `chart_odd_reverse`, `chart_pair_inverse`, `eq_1`, `eq_1`, `clock_rate_decreases`, `eq_1` …
- D077: 203 – `eq_1`, `arbitrary_cycle`, `eq_1`, `centered_chart`, `centered_chart_injective`, `centered_chart_surjective`, `eq_1`, `eq_1`, `chart_beta_isotropic_derivative`, `chart_coeff_inverse`, `chart_coeff_roundtrip`, `chart_directed_minus` …
- D078: 213 – `eq_1`, `arbitrary_cycle`, `eq_1`, `centered_chart`, `centered_chart_injective`, `centered_chart_surjective`, `eq_1`, `eq_1`, `eq_1`, `eq_1`, `eq_1`, `chart_eta_zero` …
