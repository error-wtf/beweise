# Unsere Beiträge: Aussagen, Beweise und Gegenbeispiele

**Carmen Casu und Lino Casu.** Diese Auswahl zeigt, was wir mathematisch formuliert, formalisiert oder widerlegt haben. Sie behauptet weder Priorität für klassische Mathematik noch den Abschluss von SSZ oder einen eigenen Beweis von RH. [Autorenschaft und Rollen](../AUTHORS.md).

Jeder Beitrag nennt seine Aussage, Grenze und den direkt überprüfbaren Nachweis. Git- und Dateizeiten ordnen den Stand ein; sie ersetzen weder den Satz noch dessen Prüfung. Die Lean-Sätze sind seit dem 10.12.2026 im strikten Replay geprüft (Compile mit Warnung=Fehler, elaborierter Typ und Axiombasis jedes Theorems, öffentliche Theoreme mit Nanoda): [Prüfstand](../forschung/PRUEFSTAND.md) und [Satzregister](../forschung/SATZREGISTER.md).

## 1. Zwei glatte Übergänge im kanonischen Profil

**SSZ: Lean-geprüfter Satz über das definierte Modell.**

Für die konkret definierte stückweise Funktion ξ zeigt unsere Formalisierung C²-Regularität auf x > 0, einschließlich der beiden Übergänge. Sie verklebt tatsächliche Ableitungen und prüft an beiden Nähten, dass der Wegfall der Kettenfaktoren für die Brückenbreite die Ableitungen verändert.

**Grenze:** Keine C³-Aussage, keine Aussage am Zentrum und keine Erklärung, warum die Segmentdynamik genau dieses Profil erzeugen sollte.

- [`SSZCanonicalRegularity.canonical_xi_C2`](../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean#L60) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/SSZ-Portal__SSZCanonicalRegularity.json) · [Laufquittung](../forschung/belege/quittung.json)
- [`rejects_unscaled_strong`](../eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean#L10) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/SSZ-Portal__CheckAllSeamScales.json) · [Laufquittung](../forschung/belege/quittung.json)
- [`rejects_unscaled_weak`](../eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean#L35) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/SSZ-Portal__CheckAllSeamScales.json) · [Laufquittung](../forschung/belege/quittung.json)

[Vertiefung](SSZ.md)

## 2. Zwangsreduktion ist nicht einfach Projektion

**SSZ / Mathverify: Lean-geprüfte Algebra mit Gegenkontrolle.**

Wir formalisieren die quadratische Ergänzung samt Bedingungen am Pivot und zeigen für die angegebene quadratische Form, wann positive Semidefinitheit auf das Schur-Komplement zurückgeführt werden kann. Eine Gegenkontrolle trennt Eliminieren vom bloßen Nullsetzen der eliminierten Koordinate.

**Grenze:** Das Schur-Komplement ist klassische Algebra. Unser Beitrag hier ist seine explizite Formalisierung und Einordnung für die Reduktionsprüfung, nicht die Erfindung der Methode oder der Nachweis einer konkreten physikalischen Wirkung.

- [`OperatorEquiv.q2_schur_decomp`](../projekte/mathverify/Mathverify/OperatorEquiv.lean#L56) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_OperatorEquiv.json) · [Laufquittung](../forschung/belege/quittung.json)
- [`OperatorEquiv.psd_iff_schur_nonneg`](../projekte/mathverify/Mathverify/OperatorEquiv.lean#L70) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_OperatorEquiv.json) · [Laufquittung](../forschung/belege/quittung.json)
- [`OperatorEquiv.schur_shift_differs_from_projection`](../projekte/mathverify/Mathverify/OperatorEquiv.lean#L249) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_OperatorEquiv.json) · [Laufquittung](../forschung/belege/quittung.json)

[Vertiefung](MATHVERIFY.md)

## 3. Was ein Frequenzvergleich nicht über Krümmung verrät

**SSZ-verwandte Arbeit: Lean-geprüfte Vergleichsidentität und Gegenkontrolle.**

Eine Kette positiver Frequenzquotienten teleskopiert im Logarithmus, wenn genau dieselben Zwischenwerte verglichen werden. Bei gleichen Endwerten verschwindet die geschlossene Summe. Der Rindler-Vergleich liefert eine konkrete nichttriviale Frequenzrelation in einem flachen Koordinatenmodell.

**Grenze:** Keine Aussage über beliebige reale Messketten, Signalwege oder alle Krümmungsobservablen. Der Lean-Gegenfall ersetzt keine vollständige Tensorrechnung.

- [`FrequencyLoopNoGo.closed_chain`](../eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean#L21) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/SSZ-Verwandt__FrequencyLoopNoGo.json) · [Laufquittung](../forschung/belege/quittung.json)
- [`RindlerFrequencyCounterexample.redshift_nontrivial`](../eigen/ssz-verwandt/uhren-frequenz/d1f4a3907a7b/RindlerFrequencyCounterexample.lean#L14) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/SSZ-Verwandt__RindlerFrequencyCounterexample.json) · [Laufquittung](../forschung/belege/quittung.json)

[Vertiefung](SSZ-VERWANDT.md)

## 4. Eine präzise Volterra-Reduktion statt eines Vollbeweises

**RH / Volterra: Lean-geprüfte Äquivalenz; Nichtverschwindung im eigenen Ansatz offen.**

Unsere Formalisierung bindet RH an die Nichtverschwindung des komplexen Sprungs zwischen zwei Halbgeradenlösungen am Ursprung, für 0 < Im(α) < 1/2. Eine zweite formale Äquivalenz macht die benötigte lokale Untergrenze der logarithmischen Ableitung sichtbar.

**Grenze:** Die Untergrenze für die echte Funktion J wird dadurch nicht bewiesen. Eine Äquivalenz zur Zielaussage ist keine unabhängige Eingabe und kein eigener RH-Beweis.

- [`VolterraComparison.rh_iff_upper_jump_ne_zero`](../eigen/riemann/replay/src/TraceCriterion.lean#L8) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/RH-Eigen__TraceCriterion.json) · [Laufquittung](../forschung/belege/quittung.json)
- [`RHResearch.rightLocalFloor_iff_RH`](../eigen/riemann/replay/src/ConditionalConsumer.lean#L60) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/RH-Eigen__ConditionalConsumer.json) · [Laufquittung](../forschung/belege/quittung.json)

[Vertiefung](RH-FORSCHUNGSINDEX.md)

## 5. Eine exakte Mellin-Identität im Euler-Bereich

**RH / Arithmetik: Lean-geprüfte Identität für Re(s) > 1.**

Die formalisierte Rechnung verbindet eine geglättete von-Mangoldt-Rampe mit der logarithmischen Ableitung und den zugehörigen Korrekturtermen. Die absolute Kontrolle für den Tausch von Summe und Integral gehört zum Beweis.

**Grenze:** Der Satz über Re(s) > 1 liefert keine automatische analytische Fortsetzung der benötigten Schranken und kein Budget im arithmetischen Fenster.

- [`RHResearch.correctedMellin`](../eigen/riemann/replay/src/MellinFull.lean#L84) — [elaborierter Typ und Axiome](../forschung/belege/replay-20261210/typen/RH-Eigen__MellinFull.json) · [Laufquittung](../forschung/belege/quittung.json)

[Vertiefung](LESEWEGE.md)

## 6. Warum die skalare Green-Trennung nicht ausreicht

**RH / Gegenbeispiel: Analytischer Schluss mit reproduziertem Intervallzeugnis; kein Lean-Beweis dieses konkreten Zeugen.**

Wir haben einen früheren eigenen Beweisschritt am konkreten Xi-Kern widerlegt. Ein strikter Vorzeichenwechsel der reellen Green-Differenz gibt per Zwischenwertsatz einen Gleichheitspunkt; der komplexe Sprung ist zugleich auf dem ganzen Segment von null getrennt.

**Grenze:** Das ist ein Gegenbeispiel zur unbedingten skalaren Trennung, keine Nullstelle von Xi und keine Widerlegung von RH.

- [Gegensätzliche Endpunktzeichen und Ganzsegmenteinschluss](../evidence/green-separation-20261125/replay-20261203/gegenprobe.log)
- [Unabhängig formulierter Sprung-Einschluss im selben Intervallbackend](../evidence/green-separation-20261125/replay-20261203/segment.log)
- [Laufquittung](../evidence/green-separation-20261125/replay-20261203/receipt.json)

[Vertiefung](GREEN-GEGENBEISPIEL.md)

## Selbst prüfen und zitieren

Ein Git-Commit bindet die hier zitierten Dateiversionen. Die Nachweisseiten verlinken auf die Satzsignatur im Lean-Quelltext, auf transitive Axiome oder Intervall-Ausgaben und auf die Quittung des jeweiligen Laufs. [Prüfbefehle und ihre Reichweite](REPRODUZIEREN.md) erklären, was lokal reproduzierbar ist und welche Bibliotheken verwendet werden. Bitte bei Zitaten Commit und Satzname oder Gegenbeleg angeben ([Zitiervorschlag](../CITATION.cff)).

## Externe Arbeiten sind separat gekennzeichnet

Die [Alpöge-/Sernau-Formalisation](ALPOEGE.md) ist eine externe RH-/GRH-Arbeit mit eigenen Autorinnen, Autoren, Prüfbelegen und Lizenzhinweisen. Sie ist nicht unser Ergebnis und keine Prämisse unserer hier dokumentierten RH-/Volterra-Arbeit.
