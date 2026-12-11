# T02 in der korrigierten Implementierung: unbeschränkter Gravitationskollaps – vollständige Herleitung (Ebene A)

Stand 2026-12-11T12:21:04Z (UTC, gemessen). Lean-Code (Ebene B): `m1/ssz/korrektur/M1Skalierung.lean`, `M1T02.lean`.
Elaborierte Typen: `MATHLIB_TYPEN_M1.txt` (dort `SSZ.M1.unbounded_gravity_collapse`, `kollaps_energy`,
`kollaps_energy_exp`, `kollaps_admissible` und der aufgedruckte Zieltyp `UnboundedGravityCollapseTarget`).
Prüfprotokoll: `m1/pruefung-m1-1/ergebnis.json`.

**Status (vier getrennte Felder).**
1. Wahrheit des historischen formalen Zieltyps (M0): wahr – dort aber wegen der leeren Testklasse (beliebige
   Gradientenzuweisungen). Historisches Ergebnis: IMPLEMENTIERUNGSFEHLER MIT FORMAL VERIFIZIERTEM GEGENMODELL.
2. Semantische Übereinstimmung mit dem Manuskript: Zieltyp, Funktionale und Energien wortgleich übernommen; die
   Domäne ist semantisch korrigiert (reale schwache Gradienten). Der detaillierte Abgleich der Zielaussagen mit den
   Manuskriptseiten gehört zur Aufgabe PROD-REPARATUR und ist noch nicht abgeschlossen.
3. Zustand der korrigierten Implementierung: T02 ist bewiesen (`SSZ.M1.unbounded_gravity_collapse`), kernelgeprüft,
   nur die drei Standardaxiome.
4. Beweisstand der ursprünglich beabsichtigten Aussage: **bewiesen in M1** – mit echten Gradienten, für alle Parameter.
Keine Aussage über Carmens Theorie selbst; alle Aussagen betreffen die korrigierte Formalisierung.

## 0. Zielaussage (unveränderter Zieltyp)

    UnboundedGravityCollapseTarget p :⇔ ∀ Q > 0,
        InfimumWitness (gravityFunctional p Q) 0  ∧  ¬ ∃ u, GlobalMinimum (gravityFunctional p Q) u

Für jede Ladung Q > 0 ist das Infimum der Gravitationsenergie über der zulässigen Domäne genau 0 und wird nicht angenommen.

## 1. Die Domäne in der korrigierten Fassung

`GravityDomain p` besteht aus Paaren (f, y) mit
* f = (Re, Im): beide Komponenten in L² mit L²-Gradienten, und der Gradient ist der **echte** schwache Gradient
  (C_c^∞-Testfunktionen; Eindeutigkeit fast überall: Grundlagen, Satz 4.1/4.4),
* y ∈ L⁶ mit L²-Gradienten und echtem schwachem Gradienten,
* Zulässigkeit: 0 < ‖f‖², und alle Energieintegranden sind integrierbar (keine totalisierten Integrale).

In der historischen Implementierung war die Gradientenbedingung leer; die Energie war deshalb keine Funktion des
Feldes allein. Hier ist sie ein echtes Funktional auf H¹ × (H¹ ∩ L⁶).

## 2. Die Kollapsfamilie (Analytik: Codex; Formalisierung neu)

Seien h, Θ ∈ C_c^∞(ℝ³) mit h(0) = 1 und **Θ = 1 überall, wo h ≠ 0**. Konkret: h = Bump um 0 mit Radien
1/2 < 1, Θ = Bump um 0 mit Radien 1 < 2 (Θ = 1 auf der abgeschlossenen Kugel mit Radius 1, die den Träger von h
enthält). Für R > 0 und a ∈ ℝ:

    h_R(x) = h(x/R) = h(R⁻¹·x),     y_{R,a}(x) = a·Θ(x/R).

Abkürzungen: A = ∫ h² > 0 (Grundlagen 5.1), T_h = ∫ |∇h|², V_h = ∫ V(h²), T_Θ = ∫ |∇Θ|².

**Lemma 2.1 (Glätte und Träger).** h_R, y_{R,a} sind glatt und kompakt getragen (Kettenregel bzw. Stetigkeit der
Streckung; der Träger von h(c··) liegt in c⁻¹·Träger h).
**Lemma 2.2 (Kettenregel für die partiellen Ableitungen).** ∂ᵢ(h(c·x)) = c·(∂ᵢh)(c·x) und ∂ᵢ(a·u) = a·∂ᵢu.
Deshalb |∇h_R(x)|² = R⁻²·|∇h|²(x/R) und |∇y_{R,a}(x)|² = a²·R⁻²·|∇Θ|²(x/R).
**Lemma 2.3 (Skalierung der Integrale).** ∫ F(x/R) dx = R³·∫ F(x) dx (Substitution x = R·z; das Lebesgue-Maß ist
das Haar-Maß, Dimension 3).

**Lemma 2.4 (exakte Energieidentitäten).** Für das Materieprofil f_R = (h_R, 0) und das Segment y_{R,a}:
* (i)  ‖f_R‖² = R³·A
* (ii) T(f_R) = R·T_h
* (iii) J = weightedNorm = ∫ e^{−4y}|h_R|² = R³·e^{−4a}·A
* (iv) weightedV = ∫ e^{−2y}·V(h_R²) = R³·e^{−2a}·V_h
* (v)  W₂ = (8πG)⁻¹·∫ |∇y_{R,a}|² = a²·R·T_Θ/(8πG)

*Beweis.* (i), (ii), (v): Lemma 2.2 und 2.3. (iii), (iv): Punkt für Punkt ist
e^{−4aΘ(x/R)}·h(x/R)² = e^{−4a}·h(x/R)²: Ist h(x/R) = 0, so stehen links und rechts 0; ist h(x/R) ≠ 0, so ist
Θ(x/R) = 1, also y = a. Danach Lemma 2.3. Alle Integranden sind stetig und kompakt getragen, die Integrale sind
echte (Lemma 2.1). ∎

**Lemma 2.5 (Zulässigkeit).** (f_R, y_{R,a}) ∈ GravityDomain p für alle R > 0, a ∈ ℝ.
*Beweis.* J > 0 nach (iii); Integranden stetig kompakt getragen: e^{−4y}·h_R², e^{−2y}·V(h_R²) (V stetig auf [0, ∞),
V(0) = 0), |∇y_{R,a}|². f_R ist nach Grundlagen 6.3 flach zulässig. Die Gradienten sind die klassischen und damit
schwachen (Grundlagen 2.2). ∎

**Satz 2.6 (Energieformel).**
    E_{R,a}(Q) = gravityEnergy = Q²/(4·R³·e^{−4a}·A) + R·T_h + R³·e^{−2a}·V_h + a²·R·T_Θ/(8πG).
(Beweis: Definition von gravityEnergy und Lemma 2.4.)

## 3. Grenzübergang

Wähle R = e^{−t}, a = −t (Codex). Dann R³·e^{4t} = e^{t}, R = e^{−t}, R³·e^{2t} = e^{−t}, a² = t²:

    E_t(Q) = Q²·e^{−t}/(4A) + e^{−t}·(T_h + V_h) + t²·e^{−t}·T_Θ/(8πG)  →  0   (t → ∞).

*Beweis des Grenzwerts.* e^{−t} → 0 und t²·e^{−t} → 0 für t → ∞ (denn e^t ≥ t³/6 für t ≥ 0, also t²·e^{−t} ≤ 6/t).
Jedes Glied ist eine Konstante mal einer dieser beiden Funktionen. Die Konstanten hängen von Q ab, der Grenzwert gilt
für jedes reelle Q. ∎

## 4. Schluss

Die Brücken `collapse_target_from_sequence`, `gravity_energy_strict_positive` sind kernelgeprüft und von der
Testklasse unabhängig:
* Infimumzeuge 0: Zu jedem ε > 0 gibt es t mit E_t(Q) < ε; außerdem ist E(u) > 0 für alle u aus der Domäne bei Q > 0
  (Q²/(4J) > 0, da J > 0; T, V, W₂ ≥ 0). Also ist 0 die größte untere Schranke.
* Kein globales Minimum: E(u) > 0 = Infimum für jedes u.
Also gilt `UnboundedGravityCollapseTarget p` für alle Parameter p. ∎

## 5. Warum die Familie funktioniert – strukturelle Einsicht

| Term | Skalierung unter (x ↦ x/R, y ↦ −t·Θ) | für R = e^{−t} |
|---|---|---|
| Ladungsterm Q²/(4J) | J = e^{4t}·R³·A | Q²·e^{−t}/(4A) → 0 |
| kinetische Energie | R·T_h | e^{−t}·T_h → 0 |
| gewichtete potentielle Energie | R³·e^{2t}·V_h | e^{−t}·V_h → 0 |
| Gravitationsenergie W₂ | t²·R·T_Θ/(8πG) | t²·e^{−t}·T_Θ/(8πG) → 0 |

Die Exponentialfaktoren stammen von den Gewichten e^{−4y} und e^{−2y}, die auf dem Materieträger den Wert y = −t
sehen; die Gradientenenergie der Lapse kostet nur t²·R (eine Ableitung trifft die Amplitude, die Streckung liefert
R⁻¹, das Volumen R³). Mit R = e^{−βt} lauten die vier Bedingungen: 3β < 4 (Ladungsterm → 0), β > 0 (kinetisch),
3β > 2 (gewichtete potentielle Energie → 0), β > 0 (W₂). Das Fenster ist **2/3 < β < 4/3**; Codex' Wahl β = 1 liegt
in der Mitte. Alle vier Terme verschwinden gleichzeitig, weil der exponentielle Zerfall von R jedes Polynom in t
beherrscht.

**Alternative Wege und warum sie scheitern.**
* Ohne Lapse (a = 0): J = R³·A → 0, der Ladungsterm Q²/(4·R³·A) → ∞. Kein Kollaps – das ist die Schwellenstruktur
  des flachen Modells (T01).
* Ohne Streckung (R = 1, a = −t): J = e^{4t}·A, aber weightedV = e^{2t}·V_h → ∞ (V_h > 0, denn V(u) ≥ m*²·u). Kein Kollaps.
* Beides zusammen ist notwendig; ein Produktansatz genügt, eine nichtproduktförmige Familie ist nicht nötig.
* Codex' Fassung normiert ∫h² = 1; das ist dieselbe Formel mit A = 1.

## 6. Gegenproben

* **Konsistenz (`kollaps_energy_flat`):** Für R = 1, a = 0 ist die Energie des Paares exakt die flache Energie des
  Profils, direkt aus den Definitionen – die Familie ist mit den ungewichteten Termen verträglich.
* **Nichtvakuität:** Die Domäne ist nicht leer (`nonempty_gravityDomain`), die Energie ist bei Q > 0 strikt positiv,
  und es gibt Elemente beliebig kleiner positiver Energie. Die Aussage „Infimum 0, nicht angenommen" ist also echt.
* **Kein Rückgriff auf M0:** Der Beweis benutzt kein historisches Resultat. `M1Vergleich.lean` dokumentiert das
  Verhältnis beider Fassungen (`legacy_accepts_false_gradient`).

## 7. Formalisierung (Ebene B) – Zuordnung

| Herleitung | Lean | Ursprung |
|---|---|---|
| Lemma 2.1 | `contDiff_comp_smul`, `hasCompactSupport_comp_smul`, `hasCompactSupport_const_mul` | eigene Hilfssätze |
| Lemma 2.2 | `partialD_comp_smul`, `partialD_const_mul`, `gradSq_comp_smul`, `gradSq_const_mul` | eigene Hilfssätze (Mathlib: `HasFDerivAt.comp`, `HasFDerivAt.const_mul`) |
| Lemma 2.3 | `integral_scale`, `integral_sq_comp_smul`, `integral_gradSq_comp_smul` | eigene Hilfssätze (Mathlib `Measure.integral_comp_inv_smul`, `Module.finrank_fintype_fun_eq_card`) |
| Lemma 2.4 | `kollapsMatter_normSq`, `kollapsMatter_matterT`, `kollaps_weightedNorm`, `kollaps_weightedV`, `kollaps_W2` | eigene Hilfssätze |
| Lemma 2.5 | `kollaps_admissible`, `potential_zero`, `continuous_potential_sq` | eigene Hilfssätze |
| Satz 2.6 | `kollaps_energy` | eigene Herleitung |
| Abschnitt 3 | `kollaps_energy_exp` | Analytik Codex, Formalisierung eigen |
| Abschnitt 4 | `collapse_target_from_sequence`, `gravity_energy_strict_positive` | Brücken (kernelgeprüft, älter) |
| Familie | `KollapsDaten`, `kollapsDaten`, `kollapsMatter`, `kollapsSegment`, `smoothSegmentProfile` | eigene Definitionen |

## 8. Mathlib-Protokoll (fremde Vorleistung, in T02 verwendet)

| Mathlib-Satz | Verwendung | geprüfte Voraussetzungen |
|---|---|---|
| `Measure.integral_comp_inv_smul` | Lemma 2.3 | volume ist Haar-Maß auf ℝ³ (Instanz vom Kernel akzeptiert); endliche Dimension; Dimension 3 (`finrank_space`) |
| `HasFDerivAt.comp`, `HasFDerivAt.const_mul`, `ContinuousLinearMap.hasFDerivAt` | Lemma 2.2 | Differenzierbarkeit glatter Funktionen |
| `ContDiff.const_smul`, `ContDiff.mul` | Lemma 2.1 | keine |
| `ContDiffBump.one_of_mem_closedBall`, `.support_eq`, `.hasCompactSupport`, `.contDiff` | konkrete Daten h, Θ | endlichdimensional |
| `Real.tendsto_exp_neg_atTop_nhds_zero`, `Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2`, `tendsto_natCast_atTop_atTop` | Abschnitt 3 | keine |
| `Real.exp_nat_mul`, `Real.exp_add`, `Real.exp_neg`, `Real.exp_ne_zero` | Abschnitt 3 | keine |
| `Continuous.integrable_of_hasCompactSupport` | Lemma 2.5 | keine |

## 9. Offene Beweisverpflichtungen (T02 selbst: keine)

* Manuskriptabgleich der Zielaussage T02 auf Seiten- und Formelebene (PROD-REPARATUR).
* Übernahme der Korrekturfassung in das Repository und den Replay-Lauf (PROD-REPARATUR).
* Nächstes Hauptziel: T06 (einseitige Morrey-Abschätzung mit Konstante 81√3/(16π), schwache Kettenregel, Übergang
  auf die volle Sobolev-Klasse).
