# SSZ – Gesamtmanuskript V1–V12 (algebraische und strukturelle Sätze)

Stand: 10. Dezember 2026 – **erstmals kernelgeprüft**: Lean `v4.35.0-rc4`, strenger Compile, Volldiagnose jedes Theorems, Nanoda.
Modul- und Satzverzeichnis mit Quellhashes, elaborierten Typen und Axiombasis: [Register](../../REGISTER.md) und [Satzregister](../../SATZREGISTER.md); Lauf, Korrekturen und Grenzen: [Prüfstand](../../PRUEFSTAND.md).

## Inhalt

Entwurfsformalisierung des Forschungsmanuskripts V1–V12: Zustandskonversion und Traversal, Sagnac-Zerlegung,
Materie-, Energie- und Gravitationsidentitäten, Potential und Regularisierung, analytische Zieldefinitionen,
Energie-Brücken zu den eigentlichen Profilintegralen, Verschluslogik, quartische globale und Plateau-Sätze,
kritischer Endpunkt, Dichte- und Winkelmomente, Orientierungsmittelung, Rotationsdynamik,
Metrikrekonstruktion sowie Tensorraum und Newton-Grenze (V12).

Die analytischen Dossiers der einzelnen Stufen liegen unverändert unter [hintergrund/](hintergrund/) (V4 bis V12),
dazu das [Formalisierungsregister der Entwurfsfassung](hintergrund/FORMALISIERUNGSREGISTER.md) und das
[Dossier der acht analytischen Hauptverpflichtungen](hintergrund/ACHT_HAUPTVERPFLICHTUNGEN_BEWEISDOSSIER.md).
Diese Texte beschreiben die *Entwurfsfassung*; was am 10.12.2026 maschinell geprüft wurde, steht allein im Register.

## Herkunft und Korrekturen

Die Quellen stammen aus `SSZ_Lean_Formalisierung_v12_2026-12-09.zip`; dessen SHA-256 und je Datei der Hash der
Entwurfsfassung stehen in [herkunft-20261210.json](../../belege/herkunft-20261210.json). Das Manifest des Archivs
lautet `SOURCE_DRAFT_NOT_KERNEL_VERIFIED`; ein Build-Verzeichnis oder `.olean` gab es nicht. Im ersten echten Lauf
am 10.12.2026 blieben 6 der 25 Module bytegleich, 19 wurden korrigiert. In 18 war es nur Beweisinternes: überzählige
und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei
Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, dazu Linter-Hinweise (unbenutzte
Binder, veraltete Lemma-Namen). Die Ausnahme ist `SSZAnalyticTargets.lean`: Dort parsten die Definitionen `matterGradientSq` und
`matterDistanceSq` nicht, weil eine zweigliedrige Summe ohne Klammern nur über ihr erstes Glied reichte; die Klammern
sind ergänzt (offenkundig gemeinte Bedeutung, trotzdem geänderte Begriffe). Alle Deklarationen sind gegen die
Archivfassung abgeglichen ([Aussagen-Abgleich](../../belege/aussagen-abgleich-20261210.json)): Kein Satz wurde umbenannt,
keine Voraussetzung gestrichen, kein Axiom oder `sorry` eingeführt.

## Offene Tore

Zwei Tore bleiben bewusst rot, zusammen für neun offene analytische Ziele (0 von 9 formal geschlossen).

[SSZExactClosureGate.lean](SSZExactClosureGate.lean) verlangt echte Beweise der acht ursprünglichen analytischen
Zieltypen aus `SSZAnalyticTargets.lean` (flacher Schwellwert, flache Kompaktheit, Gravitationskollaps, Deckel-Existenz,
Deckel-Kompaktheit, quartisches positives Infimum, quartische kleine Ladung, quartische Kompaktheit) ohne zusätzliche
Prämissen. Diese Ziele sind analytisch im Dossier begründet, aber nicht in Lean formalisiert. Das Tor bleibt deshalb
bewusst rot: Der Replay erwartet sein Scheitern und bricht ab, wenn es grün wird. Der bestandene Build der übrigen
Module beweist diese Ziele nicht.

[SSZPlateauGate.lean](SSZPlateauGate.lean) kam am 10.12.2026 als Zusatztor hinzu; es ist nicht Teil des ursprünglichen
Entwurfs. Es verlangt das Zertifikat `finite_plateau_closed : ∀ p : Parameters, FinitePlateauTarget p` für die neunte
Zielproposition aus [SSZQuarticPlateau.lean](SSZQuarticPlateau.lean) („additional target, not a proof or an axiom“).
Diese war seit V5 im Quelltext, aber in keinem Tor erfasst, ein Versäumnis der ersten Bestandsaufnahme. Für sie gibt es
im Unterschied zu den acht anderen kein analytisches Dossier.

## Struktur

`SSZPaperAll.lean` importiert die 23 Inhaltmodule, `SSZFull.lean` zusätzlich die 13 Module der
[Traversal-Uhr](../traversal-uhr/) und den archivierten Referenz-Coin. Das Tor importiert nur `SSZPaperAll`.
