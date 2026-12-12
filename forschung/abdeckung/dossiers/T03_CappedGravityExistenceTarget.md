# Einzeldossier T03 — CappedGravityExistenceTarget

Stand: 10. Dezember 2026 (Europe/Berlin). Verfasser: Arbeitsagent `error` im Rahmen der
SSZ-Abdeckungspruefung. Grundlage: Kurzanleitung
`/home/error/.local/share/ssz-abdeckung/2026-12-10/dossier-kurzanleitung.md`.
Dieses Dossier veraendert keine andere Datei als sich selbst und die eigenen
Beweisversuche unter `beweisversuche/T03/`.

---

## 0. Kopf

| Feld | Wert |
|---|---|
| Ziel-ID | **T03** |
| Vollständiger Lean-Name | `SSZPaper.Analytic.CappedGravityExistenceTarget` |
| Definition | `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`, Zeilen 157–161 (`def CappedGravityExistenceTarget (p : Parameters) : Prop`) |
| SHA-256 der Definitionsdatei | `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` |
| Torzeile | `SSZExactClosureGate.lean`, Zeile 16: `#check (capped_gravity_existence_closed : ∀ p : Parameters, CappedGravityExistenceTarget p)`; SHA-256 der Gate-Datei `eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a` |
| Torstatus | **Nicht übersetzt.** Das Symbol `capped_gravity_existence_closed` existiert im Korpus nicht; im strikten Replay scheitern sämtliche acht `#check`- und sämtliche acht `#print`-Zeilen des Gates; die erste Fehlerstelle des Protokolls liegt an Gate-Zeile 13 (`flat_threshold_closed`), die T03 betreffende Fehlerstelle ist Gate-Zeile 16 mit `unknownIdentifier capped_gravity_existence_closed` (`forschung/belege/replay-20261210/logs/SSZ-GM__SSZExactClosureGate.compile.log`, Zeilen 4 und 12; gleichlautend die Umgebungskontrolle `beweisversuche/T03/Kontrolle.lean`, ENDE 1, einziger Fehler ist genau dieser unbekannte Bezeichner) |
| Status mathematisch | **CONDITIONAL** — in der beabsichtigten (echten H¹-)Lesart ist das Ziel der Standard-Minimiererexistenzsatz des Kap-Modells; der Beweisplan des Sammeldossiers (§§ 1, 2.2, 4, 5, 6) ruht auf den üblichen Instrumenten (konzentrierte Kompaktheit, Rellich, schwache Unterhalbstetigkeit) und ist für die formale Zielformulierung nicht vollzogen. Siehe aber Abschnitt 3: die *formale* Lesart weicht von der beabsichtigten ab (Vacuität der Testklasse), und dort ist der verbleibende Analyserest ein anderer als im Sammeldossier geplant. Weder formal widerlegt noch formal bewiesen. |
| Status formal | **PARTIALLY_FORMALIZED** — Zielaussage und alle abhängigen Definitionen sind formalisiert und kompilieren. **Von den vier Konjunktionsgliedern des Ziels sind K1, K2, K3 jetzt kernel-verifiziert und zwar unbedingt** (ohne Zusatzvoraussetzung; Abschnitt 6, Module `T03ProfilBasis`, `T03Bindung`, `T03Kombination`). Offen ist nur K4 (Existenz eines globalen Minimierers). Formal gilt zudem die Reduktion: **T03 folgt aus T05 (CapCompactnessTarget) allein** (`T03Kombination.capped_target_of_capCompactness`). |
| Status Verifikation | **LEAN_OK** für alle 50 in diesem Dossier neu übersetzten Sätze der fünf eigenen Module (sämtliche 50 mit `#print axioms`-Abschluss; Axiombasis durchgängig `[propext, Classical.choice, Quot.sound]`, kein `sorryAx`) sowie für die zwei übernommenen Module des früheren Arbeiters (`Bruecken.lean`, `ReproUntereSchranke.lean`, zusammen 7 Sätze, ebenfalls sämtlich mit Axiomabschluss; gesamt 57 von 57 geprüft). **Kein** LEAN_OK für das Ziel selbst: die Torzeile übersetzt nicht. |
| Zähler | Es bleiben **0 von 9 Zielen geschlossen**; dieses Dossier ändert das nicht (kein Torbeweis). Es verkleinert die Lücke aber substantiell: von den drei Hypothesen der Bestandsbrücke sind zwei geschlossen, und die Reduktion T03 ⇐ T05 ist formal. |

---

## 1. Zielaussage

### 1.1 Wörtlich in Lean (SSZAnalyticTargets.lean, Zeilen 157–161)

```lean
def CappedGravityExistenceTarget (p : Parameters) : Prop :=
  ∀ cap > 0, ∀ Q > 0, ∃ e : ℝ,
    SSZPaper.InfimumWitness (capFunctional p cap Q) e ∧
    mstar p*Real.exp (-cap)*Q ≤ e ∧ e < p.m*Q ∧
    ∃ u, SSZPaper.GlobalMinimum (capFunctional p cap Q) u
```

Das Tor verlangt (SSZExactClosureGate.lean, Zeile 16):

```lean
#check (capped_gravity_existence_closed : ∀ p : Parameters, CappedGravityExistenceTarget p)
```

Mit `SSZPaper.InfimumWitness E e := (∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e + eps)`
(SSZVariationalLogic.lean, Zeilen 15–16) und
`SSZPaper.GlobalMinimum E u := ∀ z, E u ≤ E z` (SSZVariationalLogic.lean, Zeilen 12–13)
lautet die Aussage in mathematischer Schreibweise, Quantoren in exakter Reihenfolge:

> Für **jede** Parameterkombination `p` (0 < m, 0 < λ, λ < m², 0 < b, 0 < G, 0 < ℓ),
> für **jede** Kappe `cap > 0` und **jede** Ladung `Q > 0` gibt es eine reelle Zahl `e` mit
> vier gleichzeitig geltenden Klauseln:
>
> * **K1 (Infimumszeuge):** `e` ist der Infimumswert des Kap-Funktionals
>   `E_cap[cap,Q]` auf `CapDomain p cap` (untere Schranke für alle zulässigen Paare
>   plus ε-Approximation),
> * **K2 (untere Schranke):** `m⋆·e^(−cap)·Q ≤ e`,
> * **K3 (strenge Bindung):** `e < m·Q`,
> * **K4 (Minimierer):** ein zulässiges Paar `u` mit globalem Minimum existiert.

`E_cap[cap,Q](f,y) = Q²/(4J) + T + V_y + W₂` mit `J = ∫ e^(−4y)|f|²`,
`V_y = ∫ e^(−2y)P(|f|²)`, `W₂ = (∫|∇y|²)/(8πG)`, definiert auf Paaren
`(f, y) ∈ H¹(ℝ³;ℂ) × Ẑ¹` mit Zulässigkeit `GravityAdmissible` plus der
Kappenbedingung `−cap ≤ y ≤ 0` fast überall (`CapAdmissible`,
SSZAnalyticTargets.lean, Zeilen 103–106). `m⋆ = √(m² − λ)`.

---

## 2. Vollständige Entfaltung

Alle Pfadangaben relativ zu `/home/error/Dokumente/beweise/forschung/ssz/gesamtmanuskript/`,
sofern nichts anderes steht.

### 2.1 Definitionskette des Ziels

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `SSZPaper.Analytic.Space` | `abbrev Space := Fin 3 → ℝ` (Koordinaten-R³, Produkt-Lebesgue-Maß `volume`) | SSZAnalyticTargets.lean:16 |
| `SSZPaper.Analytic.WeakGradient f g` | Schwache Ableitung getestet gegen `ContDiff ℝ ⊤`-Funktionen mit kompaktem Träger | SSZAnalyticTargets.lean:20–24 |
| `SSZPaper.Analytic.RealProfile` | reelles Profil: `f`, `grad`, `fL2 : MemLp f 2 volume`, `gradL2`, `weak : WeakGradient f grad` | SSZAnalyticTargets.lean:27–32 |
| `SSZPaper.Analytic.MatterProfile` | `re, im : RealProfile` | SSZAnalyticTargets.lean:35–37 |
| `SSZPaper.Analytic.SegmentProfile` | Feld `y` mit `yL6 : MemLp y 6 volume`, `gradL2`, `weak` | SSZAnalyticTargets.lean:41–46 |
| `SSZPaper.Analytic.Parameters` | `m, lam, b, G, ell : ℝ` mit `0 < m`, `0 < lam`, `lam < m²`, `0 < b`, `0 < G`, `0 < ell` | SSZAnalyticTargets.lean:48–59 |
| `SSZPaper.Analytic.mstar p` | `√(m² − λ)` | SSZAnalyticTargets.lean:61 |
| `SSZPaper.saturatingPotential` | `P(u) = m₂·u + (λ/b)·log(1 + b·u)` | SSZPotential.lean:10–11 |
| `SSZPaper.Analytic.potential p` | `P` mit `m₂ = m² − λ` | SSZAnalyticTargets.lean:63–64 |
| `SSZPaper.Analytic.density f` | `f.re.f x² + f.im.f x²` | SSZAnalyticTargets.lean:66–67 |
| `SSZPaper.Analytic.matterGradientSq` | `∑ i, ((re.grad i)² + (im.grad i)²)` | SSZAnalyticTargets.lean:69–70 |
| `SSZPaper.Analytic.fieldGradientSq y` | `∑ i, ((y.grad i)²)` (Feldgradientenquadratsumme; geht in `W2` und in die `GravityAdmissible`-Klausel `Integrable (fieldGradientSq y)` ein) | SSZAnalyticTargets.lean:72–73 |
| `SSZPaper.Analytic.normSq f` | `∫ x, density f x` (Masse I) | SSZAnalyticTargets.lean:75 |
| `SSZPaper.Analytic.matterT f` | `∫ x, matterGradientSq f x` (kinetische Energie T) | SSZAnalyticTargets.lean:76 |
| `SSZPaper.Analytic.matterV p f` | `∫ x, potential p (density f x)` | SSZAnalyticTargets.lean:77–78 |
| `SSZPaper.Analytic.weightedNorm f y` | `J = ∫ x, e^(−4y)·density f x` | SSZAnalyticTargets.lean:80–81 |
| `SSZPaper.Analytic.weightedV p f y` | `V_y = ∫ x, e^(−2y)·potential p (density f x)` | SSZAnalyticTargets.lean:82–84 |
| `SSZPaper.Analytic.W2 p y` | `W₂ = (∫ x, fieldGradientSq y x)/(8πG)` | SSZAnalyticTargets.lean:85–86 |
| `SSZPaper.Analytic.FlatAdmissible p f` | `0 < normSq f ∧ Integrable density ∧ Integrable matterGradientSq ∧ Integrable (potential∘density)` | SSZAnalyticTargets.lean:92–95 |
| `SSZPaper.Analytic.GravityAdmissible p f y` | `FlatAdmissible ∧ 0 < J ∧ Integrable (e^(−4y)ρ) ∧ Integrable (e^(−2y)P(ρ)) ∧ Integrable |∇y|²` | SSZAnalyticTargets.lean:97–101 |
| `SSZPaper.Analytic.CapAdmissible p cap f y` | `GravityAdmissible ∧ ∀ᵐ x, −cap ≤ y x ≤ 0` | SSZAnalyticTargets.lean:103–106 |
| `SSZPaper.Analytic.CapDomain p cap` | Subtyp `{u : MatterProfile × SegmentProfile // CapAdmissible p cap u.1 u.2}` | SSZAnalyticTargets.lean:127–128 |
| `SSZPaper.Analytic.gravityEnergy p Q f y` | `Q²/(4J) + T + V_y + W₂` | SSZAnalyticTargets.lean:116–118 |
| `SSZPaper.Analytic.capFunctional p cap Q` | `fun u => gravityEnergy p Q u.1.1 u.1.2` auf `CapDomain p cap` | SSZAnalyticTargets.lean:136–137 |
| `SSZPaper.Analytic.CappedGravityExistenceTarget p` | das Ziel | SSZAnalyticTargets.lean:157–161 |
| `SSZPaper.Analytic.CapCompactnessTarget p` | das Schwesterziel T05 (Kompaktheit der minimierenden Folgen im Kap-Modell); Schlussglied der Reduktion | SSZAnalyticTargets.lean:206–214 |
| `SSZPaper.InfimumWitness E e` | `(∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e + eps)` | SSZVariationalLogic.lean:15–16 |
| `SSZPaper.GlobalMinimum E x` | `∀ z, E x ≤ E z` | SSZVariationalLogic.lean:12–13 |
| `SSZPaper.Analytic.MinimizingSequence E e seq` | `InfimumWitness E e ∧ Tendsto (fun n => E (seq n)) atTop (nhds e)` | SSZAnalyticTargets.lean:193–195 |

Nicht zur Kette gehörend (nur andere Ziele): `W4`, `ell`, `QuarticDomain`,
`matterDistanceSq`, `fieldDistanceSq`, `fieldDistanceFourth`,
`FieldUniformConvergence`.

### 2.2 Mathlib-Basis und Potential

Alles unter `potential` endet in Mathlib: `Real.log`, `Real.sqrt`, `Real.exp`,
`MeasureTheory.volume` auf `Fin 3 → ℝ`, `MemLp`, `Integrable`, `integral`,
`Filter.Tendsto`, `nhds`, `StrictMono`. Vorhandene Potentialsätze (alle LEAN_OK):
`SSZPaper.potential_lower` / `potential_upper` (SSZPotential.lean:16–23, 25–37:
`m⋆²·u ≤ P(u) ≤ m²·u` für `u ≥ 0`), `potential_attraction_identity`,
`attraction_nonnegative`, `attraction_linear_bound` (SSZPotential.lean:39–55),
`concrete_potential_lower` / `_upper` / `_nonnegative`
(SSZEnergyBridges.lean:30–44).

### 2.3 Admissibilität, Vacuum-Einbettung und Brücken des Bestands

`CapAdmissible` verlangt zusätzlich zur Gravitations-Zulässigkeit nur die
a.e.-Kappe `−cap ≤ y ≤ 0`. Das Vakuumfeld `vacuum : SegmentProfile`
(SSZEnergyBridges.lean:276–281, `y = 0`, `grad = 0`) erfüllt jede Kappe mit
`cap ≥ 0`; die Einbettung

```lean
def flatToCap (p) (cap) (hc : 0 ≤ cap) (f : FlatDomain p) : CapDomain p cap
theorem flatToCap_energy : capFunctional p cap Q (flatToCap p cap hc f) = flatFunctional p Q f
```

(SSZEnergyBridges.lean:307–323) reduziert das flache Modell auf das Kap-Modell
mit identischer Energie. Die Bestandsbrücke

```lean
theorem cap_existence_from_compactness (p) (hne : ∀ cap > 0, Nonempty (CapDomain p cap))
    (hbind : ∀ cap > 0, ∀ Q > 0, ∃ u, capFunctional p cap Q u < p.m * Q)
    (hc : CapCompactnessTarget p) : CappedGravityExistenceTarget p
```

(SSZClosureLogic.lean:187–199; Typliste SSZ-GM.txt:266) zerlegt T03 in drei
Hypothesen: Nichtleerheit (H1), strenge Bindung (H2) und T05. **H1 und H2 sind
in diesem Dossier kernel-verifiziert worden** (Abschnitt 6); die Bestandsbrücke
ist damit zur Reduktion **T03 ⇐ T05** geworden.

### 2.4 Die Vacuität der Testklasse (formaler Befund, geprüft)

`WeakGradient` testet gegen `ContDiff ℝ ⊤ test`. In der vorliegenden Mathlib-
Version (Lean v4.35.0-rc4) ist `⊤ : WithTop ℕ∞` die Ordnungsspitze `ω`, und
`contDiff_omega_iff_analyticOnNhd : ContDiff 𝕜 ⊤ f ↔ AnalyticOnNhd 𝕜 f univ`
gilt (im Bestand mit `#check` verifiziert, Protokoll `Sonde.compile.log`,
Zeilen 4–6). Eine reell-analytische Funktion auf dem zusammenhängenden ℝ³ mit
kompaktem Träger ist identisch 0 (Identitätssatz
`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`). Damit ist
jede in `WeakGradient` auftretende Testfunktion identisch 0, und beide Seiten
des Testintegrals sind 0; **`WeakGradient f g` gilt für jedes Paar (f, g)**.
Formal bewiesen in `T03AnalytischeTests.test_eq_zero` und
`T03AnalytischeTests.weak_zero` (ENDE 0, Axiome sauber).

Konsequenzen: (i) das Gradientenfeld eines `RealProfile` ist beliebig wählbar,
insbesondere `grad = 0` mit `matterT f = 0`; (ii) die zulässigen Klassen sind
größer als die beabsichtigten H¹-Klassen; (iii) die formale Zielaussage ist
eine *andere* mathematische Aussage als die des Sammeldossiers. Diese Abweichung
wird in Abschnitt 3 ausgewertet; sie wurde von dem früheren Arbeiter in
`Nichtleerheit.lean` (Kopfkommentar) als Wahrheitsprüfung entdeckt, dort aber
nicht bis zu einem übersetzten Satz geführt.

---

## 3. Trivialitäts- und Wahrheitsprüfung

**Ist das Ziel für alle `p` wahr?** Auf der *beabsichtigten* Lesart (echtes
H¹, § 2.2 des Sammeldossiers plus §§ 1, 4, 5, 6): ja nach Beweisplan, also
CONDITIONAL. Auf der *formalen* Lesart (Vacuität, § 2.4): die Klauseln
K1–K3 sind jetzt **unbedingt kernel-verifiziert**; K4 ist offen, und es gibt
keinen formalen oder empirischen Gegenbeweis. REFUTED ist nicht ausgeschlossen,
aber alles spricht derzeit gegen es; die Restgefahr ist unten benannt.

Im Einzelnen:

1. **Quantorenreihenfolge:** `∀ cap > 0, ∀ Q > 0, ∃ e, K1 ∧ K2 ∧ K3 ∧ K4`.
   Der Zeuge `e` ist nach `SSZPaper.infimum_witness_unique` (SSZ-GM.txt:2661)
   eindeutig; die Konjunktion ist also eine Aussage über die kanonische
   Infimumsfunktion `(cap, Q) ↦ e(cap, Q)`. Keine Wahl-Freiheit macht das Ziel
   trivial.
2. **`e = 0` und Trivialitäten:** K2 erzwingt `e ≥ m⋆·e^(−cap)·Q > 0` für
   `cap, Q > 0` (m⋆ > 0, exp > 0) — kernel-verifiziert ohne Nichtleerheit
   (`T03Zeugen.cap_infimum_at_least`, `cap_infimum_pos`). `e ≡ 0`, `cap = 0`,
   `Q = 0` sind ausgeschlossen.
3. **Leere zulässige Klasse:** K1 enthält `∃ x, E x < e + eps` und erzwingt
   `Nonempty (CapDomain p cap)` — kernel-verifiziert
   (`T03Zeugen.cap_witness_nonempty`). Die Nichtleerheit selbst ist jetzt
   **bewiesen** (`T03ProfilBasis.nonempty_flat`, `nonempty_cap`; früher offener
   Punkt L0). Das Ziel ist nicht vakuum-wahr.
4. **K3 (strenge Bindung) — formal jetzt unbedingt bewiesen**
   (`T03Bindung.cap_binding`), aber nur kraft der Vacuität: das Bindungsprofil
   ist amplitudenskaliert mit `grad = 0`, also `T = 0`, und der strikte Gewinn
   kommt aus `matterV < m²·normSq` (`T03ProfilBasis.matterV_prof_lt`). In der
   beabsichtigten H¹-Lesart ist dieser Beweis *nicht* verfügbar; dort bleibt
   § 2.2 des Sammeldossiers (verdünnte Familie mit Kontrollrechnung) der
   analytic Input. Die formale K3-Aussage ist keine Abschwächung der
   Zielformulierung — sie ist wörtlich die zweite Brücken-Hypothese.
5. **K4 (Minimierer) — der offene Kern.** Drei ehrliche Punkte:
   (a) *Abhängigkeit von T05:* formal gilt T03 ⇐ T05
   (`T03Kombination.capped_target_of_capCompactness`); K4 folgt, sobald
   CapCompactnessTarget bewiesen ist.
   (b) *Nicht-Attainierbarkeitsgefahr in der formalen Lesart:* wegen der
   Vacuität enthält `CapDomain` Paare mit `T = 0`; für solche Paare ist die
   Energie `Q²/(4J) + V_y + W₂`. Für `y = vacuum` gilt `V ≥ m⋆²·I`
   (`concrete_potential_lower`), also `E ≥ Q²/(4I) + m⋆²·I ≥ m⋆·Q` (AM-GM),
   strikt darüber, weil `P(u) > m⋆²·u` für `u > 0`; allgemein gilt wegen
   `y ≤ 0` und `J ≤ e^{4·cap}·I` die Schranke `V_y ≥ m⋆²·I ≥ m⋆²·e^{−4·cap}·J`,
   also `E ≥ 2·m⋆·Q·e^{−2·cap}` per AM-GM (elementare Rechnung, nicht in Lean).
   Ob das formale Infimum *angenommen* wird, ist ununtersucht; scheitert die
   Annahme für eine feste Kappe/Ladung, wäre das formale Ziel
   (bzw. T05) **widerlegt**. Insbesondere ist der Grenzfall kleiner Kappen
   heikel: für `cap → 0` geht das Kap-Funktional gegen das flache
   (`capped_infimum_le_flat`, SSZ-GM.txt:770), und im flachen Modell gibt es
   unterhalb der Schwelle nach T01-Programm *keinen* Minimierer. Eine formale
   Widerlegung des Ziels ist damit nicht ausgeschlossen, aber nicht nachgewiesen.
   (c) *Beabsichtigte Lesart:* dort ist K4 der Standard-Kompaktheitssatz
   (T05-Programm, Sammeldossier §§ 5–6); keine formale Deckung.
6. **Randfall `cap → ∞`:** die untere Schranke `m⋆·e^(−cap)·Q → 0` wird schwach;
   die Zielformulierung verlangt K4 für **jede** endliche Kappe, also auch
   beliebig große — im beabsichtigten Modell derselbe Kompaktheitsapparat wie
   für große, aber endliche Ladungen; keine zusätzliche Klausel.
7. **ℚ versus ℝ:** alle Größen laufen über `ℝ`; die Kappenbedingung ist ein
   a.e.-Quantor über ℝ³. Keine verdeckten ℚ-Randmengen.
8. **Leere Konjunktion wegen fehlender minimierender Folge?** Nein: aus K1
   folgt die Existenz minimierender Folgen (`minimizing_sequence_from_witness`,
   SSZ-GM.txt:305). K4 ist eine Existenzaussage, kann nicht leer werden.
9. **Zu schwach / zu stark:** Zu schwach ist nichts — jede Klausel hat Gehalt;
   K2 ist die scharfe Koerzivitätsschranke des Modells (nicht verbesserbar auf
   `m⋆·Q`-Größe wegen der `exp(−cap)`-Skalierung des Bestandsbeweises, der die
   a.e.-Kappe `y ≥ −cap` nutzt). Zu stark erscheint nur K4 für *alle* Kappen
   und Ladungen inklusive der in Punkt 5(b) genannten Grenzfälle — das ist die
   echte Beweislast, keine Formulierungsschädlichkeit.
10. **Formulierungsschaden identifiziert:** die `ContDiff ℝ ⊤`-Stelle in
    `WeakGradient` (Abschnitt 2.4). Die Zielformulierung selbst (Zeilen 157–161)
    ist syntaktisch sauber; der Schaden liegt eine Definitionsebene tiefer und
    betrifft potenziell alle neun Ziele (auch T01, T02, T04–T08). Für die
    Torwahrheit ist allein die formale Lesart maßgeblich; für die Physik des
    Manuskripts ist der Befund als Formalisierungslücke zu melden.

**Zwischenergebnis:** keine Widerlegung gefunden; K1–K3 formal bewiesen; K4
offen mit benannter Nicht-Attainierbarkeitsgefahr in der formalen Lesart und
benannter Abhängigkeit von T05; eine echte Formulierungsstelle (`WeakGradient`
mit `ω`-Tests) identifiziert und formal belegt.

---

## 4. Was in Lean bereits bewiesen ist

Alle Namen wortgetreu aus der Typliste `SSZ-GM.txt` (Stand 10.12.2026) bzw. aus
den Bestandsdateien; Axiombasis durchgängig `[propext, Classical.choice, Quot.sound]`.

| Satz (vollständiger Name) | Typ (gekürzt, wortgetreu) | Beitrag zu T03 |
|---|---|---|
| `SSZPaper.Analytic.cap_existence_from_compactness` (SSZ-GM.txt:266) | `(∀ cap > 0, Nonempty (CapDomain p cap)) → (∀ cap > 0, ∀ Q > 0, ∃ u, capFunctional p cap Q u < p.m * Q) → CapCompactnessTarget p → CappedGravityExistenceTarget p` | **die Brücke**; H1 und H2 sind jetzt bewiesen, es bleibt T05 |
| `SSZPaper.Analytic.capped_functional_lower` (:759) | `mstar p * Real.exp (-cap) * Q + matterT (↑u).1 + W2 p (↑u).2 ≤ capFunctional p cap Q u` | funktionale K2-Schranke je Paar |
| `SSZPaper.Analytic.capped_functional_positive` (:765) | `0 < Q → ∀ u, 0 < capFunctional p cap Q u` | Positivität des Funktionals |
| `SSZPaper.Analytic.capped_infimum_lower` (:777) | `Nonempty (CapDomain p cap) → ∃ e ≥ mstar p * Real.exp (-cap) * Q, InfimumWitness (capFunctional p cap Q) e` | K1+K2 **modulo Nichtleerheit**; die Nichtleerheit ist jetzt bewiesen, damit K1+K2 vollständig |
| `SSZPaper.Analytic.capped_infimum_le_flat` (:770) | `0 ≤ cap → InfimumWitness capFunctional eC → InfimumWitness flatFunctional eF → eC ≤ eF` | Grenzfall `cap → 0` (Abschnitt 3, Punkt 5(b)) |
| `SSZPaper.Analytic.flatToCap_energy` (:837) | `capFunctional p cap Q (flatToCap p cap hc f) = flatFunctional p Q f` | Energieerhaltung der Vacuum-Einbettung; von `T03Bindung.cap_binding` benutzt |
| `SSZPaper.Analytic.flatToCap._proof_1` (:828) | Zulässigkeitszeugnis der Einbettung | dito |
| `SSZPaper.Analytic.infimum_witness_from_lower_bound` (:905) | `Nonempty X → (∀ x, a ≤ E x) → ∃ e ≥ a, InfimumWitness E e` | reelle Vollständigkeitsmechanik hinter `capped_infimum_lower` |
| `SSZPaper.minimizing_sequence_from_witness` (:305) | `InfimumWitness E e → ∃ seq, MinimizingSequence E e seq` | Folgenschicht (Verbindung zu T05) |
| `SSZPaper.infimum_witness_unique` (:2661) | zwei Zeugen sind gleich | Eindeutigkeit von `e` (Abschnitt 3, Punkt 1) |
| `SSZPaper.minimizer_attains_infimum` (:2669) | `InfimumWitness E e → GlobalMinimum E x → E x = e` | verbindet K4 mit K1 (Endschicht der Reduktion) |
| `SSZPaper.lower_bound_excludes_zero_infimum` (:2665) | `0 < a → (∀ x, a ≤ E x) → ¬ InfimumWitness E 0` | Ausschluss `e = 0` |
| `SSZPaper.Analytic.mstar_positive` (:928), `mstar_square` (:932) | `0 < mstar p`, `(mstar p)² = m² − lam` | Schranken-Algebra |
| `SSZPaper.Analytic.matterT_nonnegative` (:913), `W2_nonnegative` (:744), `weightedV_nonnegative` (:1043) | Term-Negativitäten | Positivitätszerlegung (von `capped_functional_positive` benutzt) |
| `SSZPaper.charge_lower_bound` (:1254) | `0 < I → m*Q ≤ Q²/(4I) + m²·I` | algebraischer Kern der Koerzivität |
| `SSZPaper.Analytic.vacuum_field_energy` (:1010), `vacuum_gravity_admissible` (:1015), `vacuum_weighted_norm` (:1020), `vacuum_weighted_potential` (:1025); `vacuum`/`flatToCap` (SSZEnergyBridges.lean:276–312) | Vacuum-Feld und Einbettung | Nichtleerheits-Infrastruktur |
| `SSZPaper.Analytic.flat_minimum_from_compactness` (SSZ-GM.txt:273; SSZClosureLogic.lean:175) | `0 < Q → e < p.m*Q → InfimumWitness … e → FlatCompactnessTarget p → ∃ f, GlobalMinimum …` | Parabelle für das flache Modell (zeigt das Schlussmuster; im Kap-Modell durch `cap_existence_from_compactness` ersetzt) |
| `SSZPaper.Analytic.gravity_energy_strict_positive` (SSZ-GM.txt:898; SSZEnergyBridges.lean:180) | `0 < Q → GravityAdmissible → 0 < gravityEnergy p Q f y` | strikte Positivität auf der Gravitationsdomäne |

**Abdeckungsbilanz je Klausel:**

* **K1 (Infimumszeuge existiert):** *bewiesen, unbedingt* —
  `T03Kombination.soft_parts_unconditional` (erster Anteil), aufbauend auf
  `capped_infimum_lower` + bewiesener Nichtleerheit.
* **K2 (`m⋆·e^(−cap)·Q ≤ e`):** *bewiesen, unbedingt* —
  doppelt: existenzseitig über `capped_infimum_lower`, zeugenseitig ohne
  Nichtleerheit über `T03Zeugen.cap_infimum_at_least`.
* **K3 (`e < m·Q`):** *bewiesen, unbedingt* —
  `T03Bindung.cap_binding` + `T03Bruecken.cap_infimum_lt_mQ_of_binding`,
  montiert in `T03Kombination.soft_parts_unconditional` (dritter Anteil).
  Formaler Grund: Vacuität + strenge Potentialungleichung
  (`T03ProfilBasis.potential_lt_upper`, `matterV_prof_lt`). In der
  beabsichtigten H¹-Lesart nicht gedeckt (dort § 2.2 Sammeldossier).
* **K4 (`∃ u, GlobalMinimum`):** **nicht bewiesen.** Deckung nur über die
  Reduktion mit T05; direkte Konstruktion existiert nicht.

---

## 5. Die Lücke

Nach der Reduktion ist die Lücke **eine** Aussage (zweistufig betrachtet —
formale Lesart und beabsichtigte Lesart), als *Vorschläge*, ausdrücklich
**unbewiesen**, keiner davon übersetzt:

**L1 — K4 direkt oder über T05 (formale Lesart):**
```lean
-- VORSCHLAG, unbewiesen; Variante A: direkt
theorem cap_global_minimum (p : Parameters) (cap : ℝ) (hcap : 0 < cap)
    (Q : ℝ) (hQ : 0 < Q) :
    ∃ u : CapDomain p cap, SSZPaper.GlobalMinimum (capFunctional p cap Q) u
-- Variante B: über das Schwesterziel (formal bereits verfügbar:)
--   T03Kombination.capped_target_of_capCompactness p (hc : CapCompactnessTarget p)
```
Die Variante B ist formal ein Einzeiler (übersetzt und geprüft); es fehlt
ausschließlich ein Beweis von `CapCompactnessTarget p` oder von L1 direkt.
Offene Teilfrage der formalen Lesart (Abschnitt 3, Punkt 5(b)): wird das
formale Infimum angenommen? Ein negative Befund wäre eine Widerlegung von
T05/T03 — auch das wäre ein Abschluss des Dossiers in der anderen Richtung.

**L2 — beabsichtigte H¹-Lesart (falls die Formalisierung dereinst
nachgezogen wird):** der vollständige Standardapparat der
konzentrierten Kompaktheit für das Kap-Modell: Sobolev-Interpolation mit
expliziten Konstanten in der `WeakGradient`-Struktur, lokale Rellich-Kompaktheit,
schwache Teilfolgenkompaktheit, schwache Unterhalbstetigkeit und uniforme
Konvexität, Dilatationskalkül auf Profilebene, plus die zwei echten
Analyseergebnisse aus Sammeldossier §§ 5–6. Das ist die gleiche Masse wie im
T04-/T05-Dossier benannt (dort L1–L6); siehe die dortigen Abschnitte 5.

**Zusätzlich zu melden (kein Lean-Lemma, aber Beweislast):** die
beabsichtigte Lesart muss nach einer Reparatur der `WeakGradient`-Stelle
(Abschnitt 2.4) ohnehin neu bewertet werden; die Sammeldossier-Argumente
verwenden stillschweigend echte H¹-Profile.

**Warum das schwer ist:** K4 verlangt Attainierbarkeit eines Infimums — das ist
der empfindlichste Teil jeder Variationsrechnung (Kompaktheit oder explizite
Konstruktion). In der formalen Lesart ist zusätzlich unklar, ob das Infimum
überhaupt angenommen wird (gefahr der Widerlegung); in der beabsichtigten
Lesart fehlt der komplette Sobolev/Kompaktheits-Apparat. Realistisch fehlt
eine Lemma-Familie formal (T05 bzw. L1) und sechs Familien in der
beabsichtigten Lesart.

---

## 6. Beweisversuche

Alle unter `/home/error/Dokumente/beweise/forschung/abdeckung/dossiers/beweisversuche/T03/`;
je Datei ein Protokoll `<Name>.compile.log` mit `QUELLE <SHA-256>` (verifiziert
gegen `sha256sum`, alle Stimmen überein), `MITMODUL`-Zeilen und `ENDE <Code>`.
Build: `bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T03 <Modul>`
(Lean v4.35.0-rc4, `-DwarningAsError=true`, striktes Replay Lauf 8/11).
Kein Versuch mit `axiom`, `sorry`, `native_decide`, keine Zusatzvoraussetzung in
einer Zielaussage, kein `maxHeartbeats` über 2 000 000, kein abgeschalteter Linter.

**(a) Neue Teilbeweise — nicht in den Typlisten (gegen SSZ-GM.txt geprüft am
10.12.2026):**

1. `T03AnalytischeTests.lean` (SHA-256
   `a071c7c3fe732c5dd1a71ea9c1243b1bf2bab092e4e6bf1d51ec777cc855ea5a`, ENDE 0):
   * `T03Tests.test_eq_zero` : jede reell-analytische Funktion auf ℝ³ mit
     kompaktem Träger ist identisch 0 — der Formalisierungsbefund zur
     `WeakGradient`-Testklasse;
   * `T03Tests.weak_zero` : das Nullfeld ist schwache Ableitung eines
     beliebigen Feldes (`WeakGradient F (fun _ _ => 0)` für alle F).
   Kategorie (a); die Aussagen stehen in keiner Typliste.
2. `T03ProfilBasis.lean` (SHA-256
   `71d178a0ced7d00384fd3aaba7ff9f3c1d33d04237820d322cd63176b7b6e1e8`, ENDE 0):
   * `T03ProfilBasis.nonempty_flat` : `Nonempty (FlatDomain p)` — **die Lücke
     L0 des gesamten Zielkatalogs ist geschlossen** (gilt equally für T01, T02,
     T04–T08, die sie alle implizit benötigen);
   * `T03ProfilBasis.nonempty_cap` : `0 ≤ cap → Nonempty (CapDomain p cap)` —
     **H1 der Brücke**;
   * `T03ProfilBasis.normSq_prof_pos`, `flatAdm`, `density_prof_eq` :
     Zulässigkeit des konkreten Zeltprofils
     `F(x) = ∏ i, max 0 (1 − |x i|)`;
   * `T03ProfilBasis.potential_lt_upper` : `0 < u → potential p u < p.m ^ 2 * u`
     — die strenge Potentialungleichung (Bestand hat nur `≤`);
   * `T03ProfilBasis.matterV_prof_lt` :
     `matterV p prof < p.m ^ 2 * normSq prof` — strikte Bindung des
     Potentialterms (Kern von H2);
   * `T03ProfilBasis.integral_pos_of_point` : Positivität des Integrals einer
     stetigen, nichtnegativen Funktion, die in einem Punkt strikt positiv ist
     (Generikzeug per Widerspruch mit `integral_eq_zero_iff_of_nonneg` und
     Boxenvolumen `volume_box_pos`);
   * Hilfssätze: `volume_box_pos`, `F_cont`, `F_zero_out`, `hcsFsq`,
     `Fsq_integrable`, `F_memLp`, `potential_cont_on_nonneg`, `potFsq_cont`,
     `hpot_int` u. a.
   Kategorie (a).
3. `T03Bindung.lean` (SHA-256
   `c0520a59028ddeae3436b69aa85a1b55c7accd27702a4553beb1f6603ed219d0`, ENDE 0):
   * `T03Bindung.flat_binding` : `0 < Q → ∃ f : FlatDomain p,
     flatFunctional p Q f < p.m * Q` — strenge Bindung im flachen Modell
     (liefert zugleich den K3-Baustein von T01);
   * `T03Bindung.cap_binding` : `0 ≤ cap → 0 < Q → ∃ u : CapDomain p cap,
     capFunctional p cap Q u < p.m * Q` — **H2 der Brücke**.
   Konstruktion: Amplitude `c = √(Q/(2 m I_F))`, `normSq = Q/(2m)`,
   `matterT = 0` (Vacuität), strikter Potentialgewinn. Kategorie (a).
4. `T03Zeugen.lean` (SHA-256
   `fcc7dc97fd51a9ff476f7d387e7798d40d51fb45a294f1bbfb1c9d29c19ee7fc`, ENDE 0):
   * `T03Zeugen.cap_infimum_at_least` : **K2 zeugenseitig ohne
     Nichtleerheitsannahme** (der Bestandssatz `capped_infimum_lower`
     braucht `Nonempty`, dieser Satz nicht) — Analogon zu T01s
     `t01_flat_infimum_at_least_mstar`, für das Cap-Funktional neu;
   * `T03Zeugen.cap_infimum_pos` : jeder Zeuge ist für `Q > 0` strikt positiv;
   * `T03Zeugen.cap_witness_nonempty` : K1 erzwingt die Nichtleerheit der
     Cap-Domäne (das Ziel ist nicht vakuum-wahr);
   * `T03Zeugen.cap_binding_of_witness_lt` : `e < m·Q` liefert ein strikt
     bindendes Profil — die Umkehrung der früheren Brücke
     `T03Bruecken.cap_infimum_lt_mQ_of_binding` (zusammen die Äquivalenz
     „Zeuge unter m·Q ⟺ strikt bindendes Profil existiert“);
   * `T03Zeugen.cap_energy_Q_diff` : exakte Differenz des Kap-Funktionals in
     der Ladung `(Q2² − Q1²)/(4·weightedNorm)` (Analogon zu T01s
     `QSkalierung`, für das Cap-Funktional neu);
   * `T03Zeugen.cap_functional_convex_in_Q` : Konvexität in der Ladung bei
     festem `u` (Stetigkeits-/Skalierungsschicht, wie in T04 L5 benötigt).
   Kategorie (a).
5. `T03Kombination.lean` (SHA-256
   `294b2e23ecb17c26d2feadc35919e0227b3e23a5ee90008d0ec023ced9643915`, ENDE 0):
   * `T03Kombination.soft_parts_unconditional` : `∀ cap > 0, ∀ Q > 0, ∃ e,
     InfimumWitness (capFunctional p cap Q) e ∧ mstar p * Real.exp (-cap) * Q ≤ e
     ∧ e < p.m * Q` — **K1∧K2∧K3 des Ziels wörtlich, unbedingt**;
   * `T03Kombination.capped_infimum_positive_unconditional` : positive Zeugen
     existieren stets;
   * `T03Kombination.capped_target_of_capCompactness` : `CapCompactnessTarget p →
     CappedGravityExistenceTarget p` — **die Reduktion T03 ⇐ T05**
     (Spezialisierung der Bestandsbrücke mit den beiden jetzt bewiesenen
     Hypothesen; die dreihypothesige Form steht in der Typliste, diese
     eine-Hypothesen-Form nicht).
   Kategorie (a).

**(b) Reproduktionen:**

6. `ReproUntereSchranke.lean` (SHA-256
   `92d1b50cdfe395060c38827a74ac8ddbf3daaf505b740bc0630a89c03ed65bc7`, ENDE 0;
   früherer Arbeiter, von mir am Quelltext geprüft und mit Protokoll verifiziert):
   * `T03Repro.cap_functional_lower_repro` — Reproduktion von
     `capped_functional_lower`;
   * `T03Repro.capped_infimum_lower_repro` — Reproduktion von
     `capped_infimum_lower`;
   * `T03Repro.capped_infimum_positive_repro` — Reproduktion von
     `capped_functional_positive`-Folgerung (mit `Nonempty`-Hypothese).
7. `Bruecken.lean` (SHA-256
   `379740c884770805891e730dcf0400cb68e1ad851b811633c4e1b86291cd9f86`, ENDE 0;
   früherer Arbeiter): Mischform —
   * `T03Bruecken.capDomain_nonempty_of_flatDomain` (Kategorie (a), damals neu:
     Nichtleerheit der Cap-Domäne aus der der flachen; inzwischen durch die
     unbedingt bewiesene `nonempty_cap` überholt, aber nicht überflüssig als
     Zwischenschritt),
   * `T03Bruecken.infimum_lt_of_exists_lt` und
     `T03Bruecken.cap_infimum_lt_mQ_of_binding` (Kategorie (a): allgemeine
     und spezielle Brücke „Infimum unter jedem Funktionswert“),
   * `T03Bruecken.cap_soft_parts_of_nonempty_binding` (Kategorie (b):
     Komposition mit denselben Bestandssätzen wie meine
     `soft_parts_unconditional`, aber noch mit zwei Hypothesen — von meinem
     unbedingt bewiesenen Satz überholt; bleibt als ehrlicher Zwischenstand
     stehen).

**(c) Gescheitert:**

8. `Nichtleerheit.lean` (SHA-256
   `88c775971cfc794a71cb7bb00dff2350cc6299e461dbff3459beed52c22deead`, ENDE 1,
   Axiomzeilen zeigen `sorryAx`): früherer Arbeiter; Versuch der Nichtleerheit
   über eine `ContDiffBump`-Konstruktion unter Ausnutzung derselben
   Vacuitätsbeobachtung. Fehlerbild (Protokoll): `push_neg` als
   deklariert-deprecated (mit `-DwarningAsError` ein Fehler), gescheitertes
   `rw [fderiv_const]` (Pattern `Function.const`), Fehler in den
   `ContDiffBump`-Feldzugriffen (`bumpF.rIn`/`rOut` nach simp), fehlender Name
   `Finset.prod_pow_eq_pow_prod`, unbekanntes `hind`, `isClosed_Icc`-Mismatch
   in vier `HasCompactSupport.intro'`-Argumenten, `Measurable`-Zerlegung des
   Potentials ohne Kontext. Die Idee ist richtig (gleiche Vacuität), die
   Ausführung steckte in 32 Einzelfehlern; mein `T03ProfilBasis` führt die
   Idee mit einem einfacheren Zeltprofil und korrekten Namen zu Ende. Nicht
   „gerettet“, sondern ersetzt — die Datei bleibt als gescheiterter Versuch
   stehen.
9. `Real1D.lean` (SHA-256
   `2ba3c6bcdfba738fd93cab2b43f43e2029e918b2c947c6b199c36d0034dab4a9`, ENDE 1,
   `sorryAx`): früherer Arbeiter; eindimensionale Kernstufen (partielle
   Integration im Lebesgue-Sinn) auf dem Weg zu einem expliziten schwach
   differenzierbaren Profil. Fehlerbild (Protokoll): zwei `linarith`-Fehlschläge
   im Randargument von `integral_deriv_eq_zero_of_hasCompactSupport`
   (`max U L + 1 ∈ tsupport` nicht widerspruchsfrei aus den Schranken), ein
   gescheitertes `rw [← setIntegral_univ]`-Muster, Typmismatch
   `Continuous.add` (Stütze `u'` statt `u`), `Integrable`-Ziel-Mismatch,
   `ContDiff ℝ ⊤` für `ContDiffBump` unerweislich (ω ≠ ∞),
   `Function.differentiableHasDerivAt` und `Exists.deriv` als ungültige
   Feldzugriffe. Für die formale Nichtleerheit **überflüssig** (die Vacuität
   macht schwache Differenzierbarkeit gratis); als Parteintegration-Infrastruktur
   für die beabsichtigte Lesart aber verwertbar — mit denselben Korrekturen wie
   oben. bleibt gescheitert stehen.
10. `Sonde.lean`, `Sonde2.lean`, `Sonde3.lean` (ENDE 1 je) — Namenssonden
    (`#check`-Kataloge); kein Beweisfortschritt, zählen nicht (wie `Sonde` in
    T04).
11. `Kontrolle.lean` (SHA-256
    `3dd67c77ea67987ef3e83e676d6dc0af6f623af4d4a17e687319c8dc815d344e`,
    ENDE 1): Umgebungskontrolle; einziger Fehler ist der erwartete
    `unknownIdentifier capped_gravity_existence_closed` — das Tor ist offen.
    Zählt nicht.

**Nicht versucht (ehrlich):** ein Beweis von K4 (weder direkt noch über T05);
eine formale Widerlegung der Nicht-Attainierbarkeits-Vermutung aus Abschnitt
3, Punkt 5(b); die Reparatur der `WeakGradient`-Stelle in den Quellen (verboten:
nichts unter `forschung/ssz/`).

---

## 7. Mathematische Einschätzung

**Beabsichtigte Lesart (echtes H¹):** Das Ziel ist nach heutigem Stand der
Analysis wahr — derselbe Befund wie im T05-Dossier: Der Weg ist der
Standard-Minimiererexistenzsatz für koerzive variationsrechnungliche
Funktionale mit logarithmischem Sättigungspotential und Coulomb-artigem
Ladungsterm unter einer Kappenschranke (Konzentrations-Kompaktheit in der lokal
kompakten Variante; Skalierung, Nichtverschwinden, Aufspaltung, schwache
Unterhalbstetigkeit; Literaturklasse: die im T04-Dossier Abschnitt 7 genannten
Monographien/Artikelklassen, keine Titelerfindung). Die beiden analytischen
Eingaben, die das T05-Dossier noch als offen benannte (**Nichtleerheit** und
**strikte Bindung**), sind jetzt — in der formalen Lesart — kernel-verifiziert;
in der beabsichtigten Lesart bleiben sie analytic Input des Sammeldossiers
(§§ 1–2.2). Die Lücke in der beabsichtigten Lesart ist unverändert der
Sobolev/Kompaktheits-Apparat (sechs Lemma-Familien, siehe T04/T05 Abschnitt 5).

**Formale Lesart (die für das Tor zählt):** Die Vacuität der Testklasse
(Abschnitt 2.4) ändert die Aufgabe. K1–K3 sind komplett geschlossen. Für K4
gibt es genau zwei Wege: (i) Beweis von `CapCompactnessTarget p` in der
formalen Lesart — wobei zu prüfen ist, ob die Kompaktheitsaussage mit den
degenerierten Profilen (T = 0) überhaupt wahr bleibt; (ii) direkte
Konstruktion eines globalen Minimierers. Beide sind offen; die
Nicht-Attainierbarkeitsgefahr (Abschnitt 3, Punkt 5(b)) ist nicht ausgeräumt.
**Eine formale Widerlegung von T03 (über eine nicht angenommene
Kappen-Infimumfolge) ist weiterhin möglich und würde das Ziel als REFUTED
beenden** — dafür gibt es derzeit weder Hinweis noch Gegenbeweis.

Realistisch fehlen: eine Lemma-Familie formal (L1/T05), sechs Familien in der
beabsichtigten Lesart. Das Tor bleibt zu; die Reduktion auf ein einziges
Schwesterziel ist der konkrete Stand.

---

## 8. Belege

**Befehle (alle am 10.12.2026, als `error`):**

```bash
sha256sum forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean \
          forschung/ssz/gesamtmanuskript/SSZExactClosureGate.lean
# be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5
# eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T03 <Modul>
# fuer Modul in { Sonde, Sonde2, Sonde3, Kontrolle, T03AnalytischeTests,
#                 T03ProfilBasis, T03Bindung, T03Zeugen, T03Kombination }
sha256sum forschung/abdeckung/dossiers/beweisversuche/T03/*.lean
grep -n "capped_gravity" \
  forschung/belege/replay-20261210/logs/SSZ-GM__SSZExactClosureGate.compile.log
grep -in "cap\|Nonempty\|Infimum" \
  /home/error/.local/share/ssz-abdeckung/2026-12-10/lean/typen/SSZ-GM.txt
```

**SHA-256 und Endecodes der Beweisversuche:**

| Datei | SHA-256 | Endecode | Einstufung |
|---|---|---|---|
| `beweisversuche/T03/Bruecken.lean` | `379740c884770805891e730dcf0400cb68e1ad851b811633c4e1b86291cd9f86` | ENDE 0 | (a)/(b)-Mischform, früherer Arbeiter (§ 6, Pos. 7) |
| `beweisversuche/T03/ReproUntereSchranke.lean` | `92d1b50cdfe395060c38827a74ac8ddbf3daaf505b740bc0630a89c03ed65bc7` | ENDE 0 | (b) Reproduktionen, früherer Arbeiter |
| `beweisversuche/T03/Nichtleerheit.lean` | `88c775971cfc794a71cb7bb00dff2350cc6299e461dbff3459beed52c22deead` | ENDE 1 (`sorryAx`, 32 Fehlerstellen) | (c) gescheitert, Idee in `T03ProfilBasis` zu Ende geführt |
| `beweisversuche/T03/Real1D.lean` | `2ba3c6bcdfba738fd93cab2b43f43e2029e918b2c947c6b199c36d0034dab4a9` | ENDE 1 (`sorryAx`, 9 Fehlerstellen) | (c) gescheitert |
| `beweisversuche/T03/Sonde.lean` | `faa1b80ceaf95a9dd3da9f70ac0242491e214423960964280b9e4f8950b36820` | ENDE 1 | zählt nicht (Namenssonde) |
| `beweisversuche/T03/Sonde2.lean` | `68dc1cc53c1f2927d32a8239a6ecd6b14c5001fa7bd3beb3de491d987c125e0d` | ENDE 1 | zählt nicht (Namenssonde) |
| `beweisversuche/T03/Sonde3.lean` | `5517989e76ec7f9ee34f7a39e9582cc7bb6caf0ac2e44ece018f7852bf65af8d` | ENDE 1 | zählt nicht (Namenssonde) |
| `beweisversuche/T03/T03AnalytischeTests.lean` | `a071c7c3fe732c5dd1a71ea9c1243b1bf2bab092e4e6bf1d51ec777cc855ea5a` | ENDE 0 | (a) |
| `beweisversuche/T03/T03ProfilBasis.lean` | `71d178a0ced7d00384fd3aaba7ff9f3c1d33d04237820d322cd63176b7b6e1e8` | ENDE 0 | (a) |
| `beweisversuche/T03/T03Bindung.lean` | `c0520a59028ddeae3436b69aa85a1b55c7accd27702a4553beb1f6603ed219d0` | ENDE 0 | (a) |
| `beweisversuche/T03/T03Zeugen.lean` | `fcc7dc97fd51a9ff476f7d387e7798d40d51fb45a294f1bbfb1c9d29c19ee7fc` | ENDE 0 | (a) |
| `beweisversuche/T03/T03Kombination.lean` | `294b2e23ecb17c26d2feadc35919e0227b3e23a5ee90008d0ec023ced9643915` | ENDE 0 | (a), enthält Reduktion T03 ⇐ T05 |
| `beweisversuche/T03/Kontrolle.lean` | `3dd67c77ea67987ef3e83e676d6dc0af6f623af4d4a17e687319c8dc815d344e` | ENDE 1 (erwartet: `unknownIdentifier capped_gravity_existence_closed`) | zählt nicht |

**Axiombasen** (aus `#print axioms`, wortgetreu aus den Protokollen): alle
57 übersetzten Sätze der sieben zählenden Module (50 eigene, 7 übernommene),
seit dem Nachtrag vom 11.12.2026 jeder mit eigener Axiomabfragezeile:
`[propext, Classical.choice, Quot.sound]`. Kein `sorryAx`, kein
`native_decide`, keine eigenen Axiome.

**Torprotokoll:** `forschung/belege/replay-20261210/logs/SSZ-GM__SSZExactClosureGate.compile.log`,
Zeile 4: `error(lean.unknownIdentifier): Unknown identifier
'capped_gravity_existence_closed'` (Gate-Zeile 16), Zeile 12: derselbe Fehler
für die `#print axioms`-Zeile 27. Das Haupttor ist und bleibt offen; keine
Aussage dieses Dossiers widerspricht dem.

**Querverweis:** `T03ProfilBasis.nonempty_flat` schließt die Nichtleerheitslücke
L0, die auch in den Dossiers T01 (Abschnitt 5, L0), T02 (Abschnitt 5, L1),
T04 (Abschnitt 3.2) und T05 als offen benannt ist — der formale Status jener
Lücken ist damit durch dieses Dossier ebenfalls geschlossen; die Ziele selbst
bleiben offen. Das T05-Dossier benannte als offene analytische Eingaben
„strikte Bindung, Nichtleerheit der Cap-Domäne“ — beide sind hier
kernel-verifiziert worden.

---

## 9. Nachtrag der Koordination (11. Dezember 2026)

Anlass: der Trockenlauf von `tools/build_research_register.py` vom
10.12.2026, 23:12 UTC lehnte das Dossier ab mit „translated proof attempt
without axiom audit line: ['IF_pos', 'amp_pos', 'amp_sq', 'cF_cont']
(…/T03Bindung.lean)“. Die Regel verlangt für jeden Satz (theorem/lemma) einer
übersetzten Datei eine `#print axioms`-Zeile. Nacharbeit (Nacharbeitsauftrag
T03-N), ausschließlich mechanisch:

1. **Ergänzte Axiomzeilen (31, sonst nichts geändert):** in
   `T03ProfilBasis.lean` 18 Zeilen (tent_cont, tent_nonneg, tent_le_one,
   tent_zero, tent_at_zero, F_cont, F_zero_at_origin, F_zero_out, hcsFsq,
   Fsq_integrable, F_aestrong, F_memLp, volume_box_pos,
   potential_cont_on_nonneg, potFsq_cont, hpot_int, density_prof_eq,
   flatAdm), in `T03Bindung.lean` 13 Zeilen (IF_pos, amp_pos, amp_sq,
   cF_cont, cFsq_integrable, cF_memLp, density_scaled_eq, normSq_scaled_pos,
   normSq_scaled_eq, potamp_cont, hpotamp_int, scaled_flatAdm,
   matterV_scaled_lt). Keine Änderung an Aussagen, Beweisen, Definitionen,
   Importen. Neue SHA-256: `T03ProfilBasis.lean`
   `71d178a0ced7d00384fd3aaba7ff9f3c1d33d04237820d322cd63176b7b6e1e8`,
   `T03Bindung.lean`
   `c0520a59028ddeae3436b69aa85a1b55c7accd27702a4553beb1f6603ed219d0`
   (§ 6 und § 8 aktualisiert); alle anderen Datei-Hashes unverändert.
2. **Protokolle neu gebaut:** alle 13 Module, zwei Durchgänge (im zweiten
   stehen alle Mitmodule mit aktuellem Stand), Bauordnung
   `WERK=…/t03-nacharbeit REPLAY=…/lean-pruefung/scratch/replay-voll-12/bau`.
   Endecodes unverändert: Bruecken, ReproUntereSchranke, T03AnalytischeTests,
   T03Zeugen, T03ProfilBasis, T03Bindung, T03Kombination je **ENDE 0**;
   Kontrolle, Nichtleerheit, Real1D, Sonde, Sonde2, Sonde3 je **ENDE 1**.
   Axiombasen aller 57 geprüften Sätze: `[propext, Classical.choice,
   Quot.sound]`, kein `sorryAx`.
3. **Registerregelprüfung bestanden:** `beweisversuche` + `versuchsaxiome`
   aus `tools/build_research_register.py` (nur lesend, `python3 -IB`) lösen
   kein SystemExit mehr aus. Geprüfte Sätze je Datei: Bruecken 4,
   ReproUntereSchranke 3, T03AnalytischeTests 2, T03Zeugen 6, T03ProfilBasis
   24, T03Bindung 15, T03Kombination 3 — Summe 57.
4. **Kollaterale Protokollverschiebung:** durch die neu gebauten Protokolle
   (bei `Sonde.compile.log` jetzt sieben `MITMODUL`-Zeilen statt vorher zwei)
   stehen die `#check`-Ausgaben dort jetzt in den Zeilen 9–11 statt
   Zeilen 4–6; der Verweis in Abschnitt 2.4 gilt inhaltlich unverändert, die
   Zeilenangabe bezieht sich auf den Protokollstand vor diesem Nachtrag.

---

## 10. Nachtrag der Koordination nach der Gegenprüfung

Die Gegenprüfung (`gegenpruefung/T03.md`, Urteil FEHLERHAFT, 5 Beanstandungen)
wurde am 11. Dezember 2026 Eintrag für Eintrag am Quelltext, an den Protokollen
und durch Nachzählen nachgeprüft; alle fünf trafen zu. Keine Änderung an den
drei Statusachsen, am Zähler „0 von 9 Zielen geschlossen" oder an der Bewertung
der Beweisversuche.

| Nr. | Was stand | Was steht jetzt | Beleg |
|---|---|---|---|
| 1 | §0 Status Verifikation: „davon 26 mit `#print axioms`-Abschluss" (bezogen auf die fünf eigenen Module) | bereits berichtigt durch die Nacharbeit T03-N: „sämtliche 50 mit `#print axioms`-Abschluss … gesamt 57 von 57 geprüft" | Protokolle `beweisversuche/T03/*.compile.log` (Axiomzeilen 2+6+24+15+3 = 50 eigene, 4+3 = 7 übernommene); §9.1 |
| 2 | §6 Pos. 8 und §8-Tabelle: „~24 Fehlerstellen" (Nichtleerheit.lean) | „32 Einzelfehlern" bzw. „32 Fehlerstellen" | `Nichtleerheit.compile.log`: 32 Zeilen mit Fehlermuster `.lean:Z:Sp: error` (nachgezählt) |
| 3 | §8-Tabelle: „8 Fehlerstellen" (Real1D.lean) | „9 Fehlerstellen" | `Real1D.compile.log`: 9 Zeilen mit demselben Fehlermuster (nachgezählt) |
| 4 | §2.1 Definitionstabelle: Kettenglied `fieldGradientSq` fehlte | neue Tabellenzeile `SSZPaper.Analytic.fieldGradientSq y`, SSZAnalyticTargets.lean:72–73 | SSZAnalyticTargets.lean, Zeilen 72–73 (`def fieldGradientSq … ∑ i, (y.grad i x)^2`) |
| 5 | §0 Torstatus: „das strikte Replay bricht an Gate-Zeile 16 ab" | neu gefasst: alle acht `#check`- und alle acht `#print`-Zeilen scheitern; erste Fehlerstelle Gate-Zeile 13 (`flat_threshold_closed`), die T03 betreffende Gate-Zeile 16 | `forschung/belege/replay-20261210/logs/SSZ-GM__SSZExactClosureGate.compile.log`, Zeilen 1–16 |
