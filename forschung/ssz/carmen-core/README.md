# SSZ – Carmen Core 0.4 / V15 (zeitlich-phasenbezogener Kern)

Entwurfsformalisierung von „Back to the Core“: ein Kern, der Zeit, Clock, Frequenz, Faktorisierung und Traversal
aus Phasenübergängen definiert, ohne räumliche Annahme. Stand 10. Dezember 2026: **erstmals kernelgeprüft** –
Lean `v4.35.0-rc4`, strenger Compile, Volldiagnose jedes Theorems, Nanoda. Satz, elaborierter Typ und Axiombasis
je Theorem: [Satzregister](../../SATZREGISTER.md); Modultafel mit Quellhashes: [Register](../../REGISTER.md).

| Modul | Inhalt (Kopfkommentar des Entwurfs) |
|---|---|
| `CarmenCore.Phase` | CC-01/02: Der Ereignisindex ist keine physikalische Zeit. Vier Phasen, goldene Skalierung, Fibonacci-Wachstum. |
| `CarmenCore.Clock` | CC-04: Kandidat einer operationellen Normalisierung, kein Emergenzsatz. |
| `CarmenCore.Frequency` | CC-06: Zwei verschiedene operationelle Vergleiche. |
| `CarmenCore.Factorization` | Faktorisierung ist prüfbar, kein aus S=N/4 folgendes Axiom. |
| `CarmenCore.Traversal` | Frequenzbasierte Traversal-Definitionen; kein erfundenes Gitter. |
| `CarmenCore.Sagnac` | Sagnac, konstante Schlussgeschwindigkeiten, fester Radumfang. |
| `CarmenCore.PhaseGeometry` | CC-B04: Eine optionale Zustandsraum-Brücke, kein physikalischer Raum; ganzzahlige Label, rationale Gram-Normierung. |
| `CarmenCore.PhysicalLimits` | Zusätzliche Tests auf Quelltextebene; keine metrischen Feldgleichungen vorausgesetzt. |
| `CarmenCore.SpiralRelativity` | Die stetige Formel ist eine Exponentialdarstellung von R(θ) mit positiver Basis. |
| `CarmenCore.RelativePhase` | Abstrakte Quadraturen, weder räumliche Koordinaten noch eine physikalische Uhr. |
| `CarmenCore.RapidityChart` | V14: Algebraischer, geschlossener Ableitungs- und endlicher Reihenteil; das stetige Integral, die Konvergenz und die physikalische Identifikation sind separat dokumentiert. |
| `CarmenCore.MomentTransport` | V15: Algebraische Lichtkegel- und Transportlemmata; der Maßsatz und die allgemeine kanonische Boost-Konstruktion stehen im Begleittext. |
| `CarmenCore` | Wurzeldatei (nur Importe). |
| `Audit` | Kein Beweis; 213 `#print axioms`-Abfragen auf die Sätze der zwölf Inhaltmodule. |

## Herkunft und Korrekturen

Die Quellen stammen aus dem Ordner `SSZ_V15_Back_to_the_Core/core` (Entwurf vom 9. Dezember 2026, „Entwurf zur
Freigabe durch Carmen“). Sein Manifest lautete selbst `SOURCE_DRAFT_NOT_KERNEL_VERIFIED`, sein
[Formalisierungsregister](hintergrund/FORMALISIERUNGSREGISTER.md) „213 Theorem-Entwürfe in 12 Modulen; kein
Kernelzertifikat“; der Replay-Versuch der Entwurfsseite scheiterte vorab (`lake is not installed`). Gepinnt war
Lean `v4.19.0`, das nie installiert war. Die Hashes der Entwurfsfassung stehen in
[herkunft-20261210.json](../../belege/herkunft-20261210.json).

Keines der zwölf Inhaltmodule bestand den ersten echten Lauf am 10.12.2026 unverändert. Korrigiert wurde
ausschließlich Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf
unbenutzte Hypothesen, veraltete Lemma-Namen, zwei neu geführte Beweise (`chart_ratio_composition`,
`chart_eta_derivative`) und eine falsche Skalierung in `linear_combination` (`sagnac_proper_sum`).

**Zwei Aussagezeilen weichen im Wortlaut ab, nicht im Inhalt:** In `RapidityChart.lean` steht in
`chart_measured_inverse` und `chart_reconstruct_common_scale` jetzt `(hm : 0 < m)` statt `(hm : 0<m)`. Ohne
Leerzeichen liest der Lexer `<m` als ein Token (Notation für strikte Minoren von Matroiden), die Zeilen parsten
nicht. Der Vergleich aller 267 Deklarationen gegen die Entwurfsfassung zeigt keine weitere Abweichung.

## Grenzen

Das sind algebraische und strukturelle Sätze unter den im jeweiligen Modul gestellten Voraussetzungen. Die
fundamentalen Beweisverpflichtungen CC-B01 bis CC-B09 sind im Entwurf selbst als offen geführt
([OFFENE_BEWEISZIELE.md](hintergrund/OFFENE_BEWEISZIELE.md)): Eigenzeit aus Übergängen, die Notwendigkeit genau
vier Phasen, der dreidimensionale Raum, Trägheit, Materieentstehung, Gravitation, falsifizierbare Vorhersagen.
Keines davon ist durch diese Formalisierung geschlossen. Manuskript und TeX des Entwurfs werden hier nicht
veröffentlicht; die Textdossiers unter [hintergrund/](hintergrund/) beschreiben die *Entwurfsfassung*, nicht den
geprüften Stand. Keine empirische Bestätigung, keine Autorenfreigabe.
