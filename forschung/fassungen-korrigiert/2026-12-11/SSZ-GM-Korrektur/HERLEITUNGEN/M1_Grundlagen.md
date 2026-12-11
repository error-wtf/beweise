# M1 – Grundlagen der korrigierten Implementierung: vollständige Herleitung (Ebene A)

Stand 2026-12-11T12:19:44Z (UTC, gemessen). Lean-Code (Ebene B): `m1/ssz/korrektur/M1Grund.lean`, `M1Faltung.lean`, `M1Vergleich.lean`.
Elaborierte Typen aller verwendeten Mathlib-Sätze und der Instanzprüfungen: `MATHLIB_TYPEN_M1.txt`
(Ausgabe von `lean`, Abfragedatei `m1/sonden/ssz/korrektur/MATHLIB_TYPEN.lean`).
Prüfprotokoll (Compile, Volldiagnose, Export, Nanoda): `m1/pruefung-m1-1/ergebnis.json`.

Trennung: **M0** = historische fehlerhafte Implementierung (nur Archiv; IMPLEMENTIERUNGSFEHLER MIT FORMAL
VERIFIZIERTEM GEGENMODELL). **M1** = semantisch korrigierte Implementierung derselben Mathematik. **Carmens SSZ** =
die ursprüngliche Theorie; von beiden Fassungen getrennt zu halten. Keine Aussage dieses Dokuments ist eine
Aussage über Carmens Theorie, alle sind Aussagen über die korrigierte Formalisierung.

## 0. Gegenstand und die Korrektur

Space = ℝ³ = `Fin 3 → ℝ` mit dem Lebesgue-Maß. Historische Definition (M0): Testklasse `ContDiff ℝ ⊤ test`.
In der gepinnten Mathlib ist `⊤ : WithTop ℕ∞ = ω` die Stufe der **reell-analytischen** Funktionen.
Korrekturierte produktive Definition (ein Token, alles andere mechanisch umbenannt, Herkunft in
`HERKUNFT_korrektur.json`):

    WeakGradient f g  :⇔  ∀ i test, ContDiff ℝ ∞ test → HasCompactSupport test → ∫ f·∂ᵢ test = −∫ gᵢ·test

mit `∞ = ((⊤ : ℕ∞) : WithTop ℕ∞)`, also C^∞. Alle Strukturen, Energien, Funktionale und neun Zieltypen sind
unverändert übernommen.

## 1. Nichtvakuität der Testklasse

**Satz 1.1 (Degeneration der historischen Testklasse).** Ist test : ℝ³ → ℝ reell-analytisch und kompakt
getragen, so ist test ≡ 0.
*Beweis.* Der Träger ist kompakt, also beschränkt; wähle z außerhalb des Trägers. Der Träger ist abgeschlossen,
sein Komplement offen, also ist test auf einer Umgebung von z identisch 0. Der Identitätssatz für analytische
Funktionen (Mathlib `AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`, zusammenhängender Raum ℝ³)
gibt test ≡ 0. ∎
Folge: Die von der historischen Definition erlaubten Testfunktionen sind genau die Nullfunktion; die historische
Relation setzte Feld und Gradient nicht in Beziehung.

**Satz 1.2 (Nichtvakuität der korrigierten Testklasse).** Es gibt b ∈ C_c^∞(ℝ³) mit b(0) = 1; b ist nicht analytisch.
*Beweis.* Existenz glatter Bump-Funktionen in endlichdimensionalen Räumen (Mathlib
`exists_contDiff_tsupport_subset`, Stufe n = ⊤ : C^∞). Wäre b analytisch, so nach Satz 1.1 b ≡ 0, im Widerspruch
zu b(0) = 1. ∎

**Satz 1.3.** Es gibt ψ ∈ C_c^∞(ℝ³) mit ∂₀ψ(0) = 1.
*Beweis.* ψ(x) = b(x)·x₀ (x₀ = nullte Koordinate). ψ ist glatt (Produkt) und kompakt getragen (Träger ⊆ Träger b).
Produktregel am Ursprung: ∂₀ψ(0) = ∂₀b(0)·0 + b(0)·1 = 1. ∎
Bedeutung: Die Testklasse trennt auch erste Ableitungen.

## 2. Integration durch Teilen: klassische Gradienten sind schwache Gradienten

**Satz 2.1.** Für f ∈ C^∞ ist ∂ᵢf stetig; ist f kompakt getragen, so auch ∂ᵢf.
*Beweis.* Stetigkeit der partiellen Ableitungen glatter Funktionen. Außerhalb des Trägers ist f auf einer
Umgebung konstant 0, das totale Differential dort 0. ∎

**Satz 2.2 (Übernahme Codex, `classical_weak`).** f ∈ C^∞ ⇒ WeakGradient f (Df).
*Beweis.* Produktregel: ∂ᵢ(f·test) = ∂ᵢf·test + f·∂ᵢtest. Die Funktion f·test ist glatt und kompakt getragen;
ihr Integral über ℝ³ ist 0. Integrierbar sind alle drei Produkte (stetig, kompakt getragen), also darf man
gliedweise integrieren: ∫ f·∂ᵢtest = −∫ ∂ᵢf·test. (Mathlib `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`;
Voraussetzungen: Haar-Maß, endliche Dimension, Integrierbarkeit, Differenzierbarkeit auf den Trägern – alles
geprüft durch die Beweisterme in `classical_weak`.) ∎

**Folgerung 2.3 (`smoothRealProfile`).** Jedes glatte kompakt getragene f liefert mit Df ein zulässiges
`RealProfile`: stetig kompakt getragene Funktionen liegen in jedem L^p (Mathlib `Continuous.memLp_of_hasCompactSupport`).

## 3. Fundamentalsatz der Variationsrechnung – zwei Beweiswege

**Hilfssatz 3.2.** u ∈ L¹_loc, test stetig kompakt getragen ⇒ u·test ∈ L¹.
*Beweis.* Auf dem abgeschlossenen Träger T ist u integrierbar (T kompakt), test dort beschränkt: das Produkt ist
auf T integrierbar (`IntegrableOn.mul_continuousOn`). Außerhalb T ist es 0. T ist abgeschlossen, sein Komplement
messbar; Vereinigung zweier integrierbarer Teilmengen (`IntegrableOn.union`). ∎
Bedeutung: Für lokal integrierbare Gradienten sind die Integrale in `WeakGradient` echte Integrale.

**Satz 3.1 (Fundamentalsatz).** u ∈ L¹_loc(ℝ³) und ∫ u·test = 0 für alle test ∈ C_c^∞(ℝ³) ⇒ u = 0 fast überall.

*Beweisweg (a) – Mathlib.* `ae_eq_zero_of_integral_contDiff_smul_eq_zero` beweist genau dies für lokal integrierbare
Funktionen auf endlichdimensionalen reellen Vektorräumen (dort über Mannigfaltigkeiten und Partitionen der Eins).
Anwendbarkeit hier: E = ℝ³ erfüllt die Instanz-Voraussetzungen NormedAddCommGroup, NormedSpace ℝ,
FiniteDimensional ℝ, MeasurableSpace, BorelSpace; F = ℝ ist vollständig – vom Kernel geprüft (Beispiele in
`MATHLIB_TYPEN.lean`). Die Umstellung von ∫ test•u auf ∫ u·test ist Kommutativität der Multiplikation. ∎

*Beweisweg (b) – eigene Herleitung über Faltung (`M1Faltung.lean`).*
1. **Kerne.** φ_n = ContDiffBump um 0 mit rIn = 1/(n+2), rOut = 1/(n+1), normiert (∫φ_n = 1). Es gilt
   rOut → 0 und rOut ≤ 2·rIn für alle n (denn n + 2 ≤ 2(n + 1)).
2. **Testfunktion.** Für festes x₀ ist test_n(s) = φ_n(x₀ − s) glatt (Komposition mit der Isometrie s ↦ x₀ − s)
   und kompakt getragen: test_n(s) ≠ 0 ⇒ x₀ − s ∈ Kugel(0, rOut) ⇒ |s − x₀| < rOut.
3. **Faltungswert.** (φ_n ∗ u)(x₀) = ∫ φ_n(t)·u(x₀ − t) dt. Substitution t = x₀ − s: das Lebesgue-Maß ist
   translations- und reflexionsinvariant, also = ∫ φ_n(x₀ − s)·u(s) ds = ∫ u·test_n = 0 nach Voraussetzung.
4. **Konvergenz.** φ_n ∗ u → u fast überall für lokal integrierbares u (Lebesguescher Differenzierungssatz;
   Mathlib `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`, Voraussetzungen aus Schritt 1).
5. **Schluss.** Für fast alle x₀ konvergiert die Nullfolge (φ_n ∗ u)(x₀) gegen u(x₀); also u(x₀) = 0 fast überall. ∎

*Bewertung.* Beide Wege liefern denselben Satz. Fremd in (b): Existenz, Glätte und Normierung der Kerne sowie
Schritt 4; eigene Brücken: Schritte 2, 3 und 5. (b) ist der klassische Lehrbuchweg, (a) vermeidet die Faltung.
Dass derselbe Satz auf zwei unabhängigen Wegen maschinengeprüft ist, ist die Gegenprüfung zum Mathlib-Gebrauch.

## 4. Eindeutigkeit des schwachen Gradienten

**Satz 4.1 (`weakGradient_unique`).** Sind g und h lokal integrierbar mit WeakGradient f g und WeakGradient f h,
so gilt gᵢ = hᵢ fast überall für alle i.
*Beweis.* Subtrahieren beider Gleichungen liefert ∫ (gᵢ − hᵢ)·test = 0 für alle test; gᵢ − hᵢ ist lokal
integrierbar (Differenz); Satz 3.1. ∎

**Satz 4.2 (`weakGradient_congr_ae`).** Die Relation hängt vom Gradienten nur über seine fast überall-Klasse ab
(Bochner-Integrale sind fast überall invariant; keine Zusatzvoraussetzung).

**Satz 4.3 (`weakGradient_of_const`).** Zu konstantem Feld c ist jeder lokal integrierbare schwache Gradient fast
überall 0. *Beweis.* Der klassische Gradient der Konstanten ist 0 und nach Satz 2.2 ein schwacher Gradient; Satz 4.1. ∎

**Satz 4.4 (`realProfile_grad_unique`, `segmentProfile_grad_unique`).** In `RealProfile` und `SegmentProfile` ist
der Gradient durch das Feld fast überall eindeutig festgelegt. *Beweis.* L²-Funktionen sind lokal integrierbar
(`MemLp.locallyIntegrable`); Satz 4.1. ∎
Bewertung: Das ist „beliebige falsche Gradientenzuweisungen sind ausgeschlossen“ in präziser Form: Unter den lokal
integrierbaren Kandidaten – das sind alle in den Profilstrukturen vorkommenden – gibt es höchstens einen schwachen
Gradienten, und für glatte Felder existiert er (Satz 2.2).

## 5. Negativkontrollen

**Satz 5.1 (Übernahme Codex, `integral_square_pos`; Kompilierfehler in Codex' Zeile 58 behoben).** b stetig kompakt
getragen, b(0) = 1 ⇒ ∫ b² > 0. *Beweis.* b² ≥ 0, stetig, integrierbar, b(0)² = 1 ≠ 0. ∎

**Satz 5.2 (`zero_gradient_rejected`).** WeakGradient 0 b ist falsch, wenn b wie in Satz 5.1.
*Beweis.* Wähle test = b: 0 = ∫ 0·∂ᵢb = −∫ b·b = −∫ b² < 0. Widerspruch. ∎

**Satz 5.3 (`no_profile_with_false_gradient`).** In der korrigierten Sobolev-Domäne gibt es kein Profil mit Feld 0
und Gradienten b.

**Satz 5.4 (`M1Vergleich.lean`; `to_legacy`, `legacy_accepts_false_gradient` nach Codex).** Jede korrekte Relation
erfüllt die historische (Satz 1.1 macht deren Testklasse zur Nullfunktion). Die historische Relation akzeptiert das
Paar (Feld 0, Gradient b), die korrigierte nicht. Das ist das formal verifizierte Gegenmodell zum historischen
Implementierungsfehler. Dazu: Codex' M1-Domänen (historische Domäne plus echte schwache Gradienten) stimmen mit den
Domänen der Korrekturfassung überein (`toLegacyFlat_mem`, `ofLegacyFlat_mem`), weil die Profilstruktur der
Korrekturfassung die korrigierte Relation bereits enthält.

## 6. Die Domänen sind nicht leer (mit echten Gradienten)

**Satz 6.1 (`potential_cont_on_nonneg`; Beweis aus dem historischen Modul B01_profil_kollaps übernommen).**
V ist auf [0, ∞) stetig; dort ist V(u) = (m² − λ)·u + (λ/b)·log(1 + b·u).

**Satz 6.2 (`potential_integrable_of_bounded`).** d ≥ 0 stetig und integrierbar ⇒ x ↦ V(d(x)) integrierbar.
*Beweis.* 0 ≤ V(d) ≤ m²·d (Brücken `concrete_potential_nonnegative`, `concrete_potential_upper`);
`Integrable.mono'` gegen die integrierbare Funktion m²·d. ∎

**Satz 6.3 (`flatAdmissible_bump`).** Glatte kompakt getragene b mit ∫ b² > 0: Das Profil (b, 0) ist zulässig.
*Beweis.* Norm positiv; Dichte b² integrierbar; Gradientenenergie Σᵢ(∂ᵢb)² ist eine endliche Summe integrierbarer
Quadrate; Potential nach Satz 6.2. ∎

**Sätze 6.4–6.7.** FlatDomain p ≠ ∅ (`nonempty_flatDomain`); GravityDomain p ≠ ∅ (`nonempty_gravityDomain`:
flaches Profil mit Vakuum-Segment y ≡ 0, Gradient 0); CapDomain p cap ≠ ∅ für cap ≥ 0; QuarticDomain p ≠ ∅.

**Folgerungen 6.8–6.11.** matterV ≥ 0; flatFunctional p Q f > 0 für Q > 0 (`flat_energy_strict_positive`);
Infimumzeugen für flat und cap existieren nun ohne die früher stets vorausgesetzte Nichtleerheit
(`flat_infimum`, `capped_infimum`; die Brücken `flat_infimum_lower`, `capped_infimum_lower` waren bislang bedingt).

## 7. Mathlib-Protokoll (fremde Vorleistung)

Vollständige elaborierte Typen: `MATHLIB_TYPEN_M1.txt`. Hier die Zuordnung und die geprüften Voraussetzungen.

| Satz | Mathlib-Satz | geprüfte Voraussetzungen für ℝ³ |
|---|---|---|
| 1.2 | exists_contDiff_tsupport_subset | endlichdimensional; s ∈ 𝓝 x |
| 1.1 | contDiff_omega_iff_analyticOnNhd; AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero | ℝ³ zusammenhängend |
| 2.2 | integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable | volume ist Haar-Maß (Instanz vom Kernel akzeptiert); Integrierbarkeit, Differenzierbarkeit auf Trägern |
| 3.1(a) | ae_eq_zero_of_integral_contDiff_smul_eq_zero | NormedAddCommGroup, NormedSpace ℝ, FiniteDimensional ℝ, MeasurableSpace, BorelSpace (Instanzen akzeptiert) |
| 3.1(b) | ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable; measurePreserving_sub_left; measurableEmbedding_subLeft | Haar-Maß, IsNegInvariant, IsAddLeftInvariant (Instanzen akzeptiert); rOut → 0, rOut ≤ 2·rIn (eigene Rechnung `kern_ratio`) |
| 4.4 | MemLp.locallyIntegrable | 1 ≤ 2; IsLocallyFiniteMeasure |
| 5.1 | integral_pos_of_integrable_nonneg_nonzero | IsOpenPosMeasure (Instanz akzeptiert) |
| 6.2 | Integrable.mono' | keine |

## 8. Herkunft

| Ursprung | Inhalt |
|---|---|
| Mathlib (fremd) | Abschnitt 7 |
| Codex (fremd, übernommen) | weakGradient-Definition, partialD, partial_cont, classical_weak, bump_exists, integral_square_pos (Zeile 58 repariert), to_legacy, legacy_accepts_false_gradient, Domänenidee |
| eigene Hilfssätze | analytic_compact_support_eq_zero, test_class_nontrivial, test_with_partial_derivative, partial_hasCompactSupport, integrable_mul_of_locallyIntegrable, schwache Konsequenzen 4.1–4.4, zero_gradient_rejected, no_profile_with_false_gradient, potential_cont_on_nonneg (Beweis aus B01), potential_integrable_of_bounded, integrable_sq_of_compact, zeroProfile, bumpMatter, flatAdmissible_bump, Nichtleerheit 6.4–6.7, 6.8–6.11 |
| eigene Forschungsresultate | beide Beweiswege des Fundamentalsatzes in der Projekt-Schreibweise; Eindeutigkeitssatz und seine Folgerungen in den Profilstrukturen; Nichtleerheit aller vier Domänen mit echten Gradienten |

## 9. Offene Beweisverpflichtungen

- Sobolev-Grundlagen: Dichte von C_c^∞ in H¹ und in H¹ ∩ L⁶ (benötigt für den Übergang auf die volle Klasse in der
  Morrey-Abschätzung, T06).
- Poincaré-Typ: schwacher Gradient 0 ⇒ Feld fast überall konstant (für L²-Felder: 0). Analytisch klar (Faltung wie in
  3(b): das geglättete Feld hat klassischen Gradienten 0, ist konstant, und konvergiert lokal in L²); formal noch nicht geführt.
- Schwache Kettenregel für v = (1 − e^{y/2})₊ und z = min(1, e^{y/2} − 1) (T06, zweiseitige Morrey-Abschätzung).
