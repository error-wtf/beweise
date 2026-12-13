# Dossier T09: FinitePlateauTarget

Stand: 11. Dezember 2026. **Berichtigt nach der Gegenprüfung (11. Dezember 2026, 00:54 UTC): Abschnitt „Nachtrag
der Koordination nach der Gegenprüfung“ am Ende; die Statusachsen und der Zähler sind unverändert.**
Bearbeiter: unabhängiger Arbeitskraft-Auftrag T09 (Kurzanleitung vom 10. Dezember 2026,
Ergänzungen in `dossier-ziele.md` Abschnitt T09, Auftrag `dossier-T09.md`). Alle Zeilen- und Hashangaben sind am
Quelltext des Repo-Zweigs `research/prime-inversion-traversal` nachgeprüft; alle Protokoll-Endecodes stammen aus
übersetzten Läufen gegen die Bauausgaben des strikten Replays Lauf 12.

## 0. Kopf

| Feld | Wert |
|---|---|
| Ziel-ID | T09 (FinitePlateauTarget) |
| Vollständiger Lean-Name | `SSZPaper.Plateau.FinitePlateauTarget` |
| Definition | `forschung/ssz/gesamtmanuskript/SSZQuarticPlateau.lean`, Zeile 210 (Aussage Zeilen 210–217, Kommentar Zeilen 208–209: „Additional target, not a proof or an axiom. Does not replace the original eight analytic targets. The identification with point capacity is separate.") |
| SHA-256 der Definitionsdatei | `88baa4ab740f6c721b1fcc434c34a569bed2703e7dce7a059210665e7df61e8d` |
| Torzeile | `SSZPlateauGate.lean`, Zeile 17: `#check (finite_plateau_closed : ∀ p : Parameters, FinitePlateauTarget p)` (dazu Zeile 21: `#print axioms SSZPaper.Plateau.finite_plateau_closed`); SHA-256 der Gate-Datei `890cfebbd5a15467d03a923c59f36da93defa5004ad7bbaf2d14b5571f9b448c` |
| Namensraum | `SSZPaper.Plateau`; `Parameters` ist `SSZPaper.Analytic.Parameters` (in der Zieldatei via `open SSZPaper.Analytic`, Zeile 167) |
| Sammeldossier | `hintergrund/ACHT_HAUPTVERPFLICHTUNGEN_BEWEISDOSSIER.md` (674 Zeilen, Abschnitte 0–10) enthält **keinen** Abschnitt und **keine** Erwähnung von `FinitePlateau`/`Plateau` (grep-geprüft); das Ziel steht nur in der Zieldatei und im Zusatztor |
| Status mathematisch | **OPEN** (plausibel, aber unbewiesen; Teilaspekte hängen an offenen analytischen Eingängen, siehe Abschnitt 7) |
| Status formal | **NOT_FORMALIZED** (es existiert kein Beweismodul; die Torzeile elaboriert nicht – Beweisversuch V06, Fehlerbild „unknown identifier `SSZPaper.Plateau.finite_plateau_closed`", Protokoll `V06_Torprobe.compile.log`, ENDE 1) |
| Status Verifikation | Für das Ziel selbst: weder LEAN_OK noch NANODA_OK. Für die Umgebungssätze der Zieldatei: LEAN_OK (Kernel, Replay Lauf 12; Axiombasen je Satz `propext, Classical.choice, Quot.sound`, dokumentiert am Ende von `SSZQuarticPlateau.lean`, Zeilen 221–235, und in der Typliste `SSZ-GM.txt` Zeilen 1778–1901) |

Stand der neun Ziele bleibt: **0 von 9 geschlossen.** Dieses Dossier ändert das nicht: kein Übersetzungsgegenstand
in `beweisversuche/T09` beweist das Ziel oder eine Teilformel der Torzeile.

## 1. Zielaussage

Wörtlich aus `SSZQuarticPlateau.lean`, Zeilen 210–217:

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

Mathematische Schreibweise (Quantoren in Quellreihenfolge; `p : Parameters` mit `0 < m(p)`, `0 < lam(p)`,
`lam(p) < m(p)²`, `0 < b(p)`, `0 < G(p)`, `0 < ell(p)`, Datei `SSZAnalyticTargets.lean` Zeilen 48–59):

Für alle `p` existieren reelle Zahlen `EStar > 0`, `QStar > 0` und eine Funktion `e : ℝ → ℝ` mit den fünf
Konjunktiven:

- **(A)** Für jedes `Q > 0` ist `e(Q)` ein Infimumszeuge des Funktionals `u ↦ quarticFunctional p Q u`
  (`InfimumWitness` nach `SSZVariationalLogic.lean` Zeile 15: `e(Q)` ist untere Schranke und kann beliebig
  scharf angenähert werden);
- **(B)** `EStar / m(p) < QStar` (äquivalent zu `EStar < m(p)·QStar`, da `m(p) > 0`);
- **(C)** Für jedes `Q` mit `0 < Q < QStar` gilt `e(Q) < EStar` und es existiert ein globales Minimierer
  `u : QuarticDomain p` von `quarticFunctional p Q`;
- **(D)** Für jedes `Q ≥ QStar` gilt `e(Q) = EStar` (das Infimum ist konstant — „Plateau");
- **(E)** Für jedes `Q > QStar` existiert kein globales Minimierer.

Das Tor verlangt dies als `∀ p : Parameters, FinitePlateauTarget p` **ohne zusätzliche Voraussetzungen**.

## 2. Vollständige Entfaltung

Alle Pfadangaben relativ zu `forschung/ssz/gesamtmanuskript/`; Zeilen am Quelltext geprüft.

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `SSZPaper.InfimumWitness E e` | `e` ist untere Schranke von `E` und wird beliebig scharf angenähert: `(∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e + eps)` | `SSZVariationalLogic.lean:15` |
| `SSZPaper.GlobalMinimum E x` | `x` ist globaler Minimierer: `∀ z, E x ≤ E z` | `SSZVariationalLogic.lean:12` |
| `SSZPaper.Plateau.energy J H s x` | abstrakte Energieform `s/(4·J x) + H x` (Energie als Funktion des quadrierten Ladungswerts `s`) | `SSZQuarticPlateau.lean:10` |
| `SSZPaper.Analytic.quarticFunctional p Q u` | das Zielfunktional `u ↦ quarticEnergy p Q u.1.1 u.1.2` auf `QuarticDomain p` | `SSZAnalyticTargets.lean:138` |
| `quarticEnergy p Q f y` | `gravityEnergy p Q f y + W4 p y` | `SSZAnalyticTargets.lean:120` |
| `gravityEnergy p Q f y` | `Q²/(4·weightedNorm f y) + matterT f + weightedV p f y + W2 p y` | `SSZAnalyticTargets.lean:116` |
| `weightedNorm f y` | `∫ e^(-4·y.y x)·density f x` (Ladungs-/Massekopplungsterm `J`) | `SSZAnalyticTargets.lean:80` |
| `matterT f` | `∫ ∑ i ((re/im-Gradientenkomponenten)²)` (kinetischer Materieterm) | `SSZAnalyticTargets.lean:76` |
| `weightedV p f y` | `∫ e^(-2·y.y x)·potential p (density f x)` (gewichtetes Potential) | `SSZAnalyticTargets.lean:82` |
| `W2 p y` | `(∫ ∑ i (grad_i y)²)/(8π·G p)` (Newton-Feldterm) | `SSZAnalyticTargets.lean:85` |
| `W4 p y` | `ell²/(8π·G)·∫ e^(2·y.y x)·(∑ i (grad_i y)²)²` (quartischer Feldterm) | `SSZAnalyticTargets.lean:87` |
| `normSq f`, `density f x` | `∫ (re.f² + im.f²)`, punktweise Dichte | `SSZAnalyticTargets.lean:75,66` |
| `matterGradientSq f x` | `∑ i ((re.grad i x)² + (im.grad i x)²)` — punktweise Gradientenquadratsumme des Materiefelds (Kern von `matterT` und der zweiten `FlatAdmissible`-Klausel) | `SSZAnalyticTargets.lean:69–70` |
| `fieldGradientSq y x` | `∑ i (y.grad i x)²` — punktweise Gradientenquadratsumme des Schwerefelds (Kern von `W2`, `W4` und den `Integrable`-Klauseln der Admissibilitäten) | `SSZAnalyticTargets.lean:72–73` |
| `potential p u` | `SSZPaper.saturatingPotential (m²−lam) lam b u = (m²−lam)·u + (lam/b)·log(1+b·u)` | `SSZAnalyticTargets.lean:63`; `SSZPotential.lean:10` |
| `mstar p` | `√(m²−lam)` | `SSZAnalyticTargets.lean:61` |
| `Space`, `MatterProfile`, `SegmentProfile`, `RealProfile` | Koordinatenraum `Fin 3 → ℝ`; Materiefeld (re/im mit schwachen Gradienten), Schwerefeld `y` mit L⁶-und-H¹-Daten | `SSZAnalyticTargets.lean:16,35,41,27` |
| `WeakGradient f g` | schwache Ableitung: `∀ i, ∀ glatte Testfunktionen mit kompakt unterstütztem Träger, ∫ f·∂ᵢtest = −∫ gᵢ·test` (das `weak`-Feld aller drei Profile) | `SSZAnalyticTargets.lean:20–24` |
| `FlatAdmissible p f` | `0 < normSq f` + drei Integrierbarkeiten | `SSZAnalyticTargets.lean:92` |
| `GravityAdmissible p f y` | `FlatAdmissible p f` + `0 < weightedNorm f y` + drei Integrierbarkeiten | `SSZAnalyticTargets.lean:97` |
| `QuarticAdmissible p f y` | `GravityAdmissible p f y` + Integrierbarkeit von `e^(2·y.y)·(fieldGradientSq y)²` | `SSZAnalyticTargets.lean:108` |
| `QuarticDomain p` | Subtyp `{u : MatterProfile × SegmentProfile // QuarticAdmissible p u.1 u.2}` — der Definitionsbereich des Zielfunktionals | `SSZAnalyticTargets.lean:129` |
| `Parameters` | `m, lam, b, G, ell` mit `0 < m`, `0 < lam`, `lam < m²`, `0 < b`, `0 < G`, `0 < ell` | `SSZAnalyticTargets.lean:48–59` |
| `J4 p u`, `H4 p u` | konkrete Zerlegung `J4 = weightedNorm u.1.1 u.1.2`, `H4 = matterT + weightedV + W2 + W4` | `SSZQuarticPlateau.lean:169,172` |
| `MinimizingSequence E e seq` | Zeuge + `Tendsto (E ∘ seq) atTop (nhds e)` (für T08; in T09 nicht vorkommend) | `SSZAnalyticTargets.lean:193` |

Zusammengenommen: das Zielfunktional ist auf `QuarticDomain p` der reelle Ausdruck
`Q²/(4·J4 p u) + H4 p u` mit `J4 p u > 0` (`concrete_J_positive`, `SSZQuarticPlateau.lean:175`) und der exakten
Identität `quarticFunctional p Q u = energy (J4 p) (H4 p) (Q²) u` (`concrete_energy_identity`, Zeile 178).
`energy` ist also die richtige abstrakte Form: der Ladungsparameter geht als `s = Q²` in eine affine
`s/(4J) + H`-Struktur ein (`affine_energy`, Zeile 13).

## 3. Trivialitäts- und Wahrheitsprüfung

**Nichtleere-Abhängigkeit (wichtigster Randfall).** Ist `QuarticDomain p` leer, so ist Konjunktiv (A) für jedes
`e` falsch (der zweite Teil von `InfimumWitness` fordert `∃ x, …`), also das gesamte Ziel für dieses `p` falsch.
Im Repo ist `Nonempty (QuarticDomain p)` **nirgends bewiesen**: es taucht ausschließlich als Hypothese auf
(`SSZEnergyBridges.lean` Zeilen 266 und 396; `Nonempty (FlatDomain p)` Zeile 250). Mathematisch ist die Klasse
nichtleer (glatter Kompaktträger-Bump als Materieprofil, Vakuumfeld `vacuum`, `SSZEnergyBridges.lean:276`,
via `flatToQuartic`, Zeile 314 — formalisiert als Brücke in V08 `nichtleer_von_flat`), aber das konkrete
Testprofil fehlt im Repo. Das Ziel ist also nicht trivial leer, hängt aber an diesem (überschaubaren) Eingang.

**Konjunktiv (E) ist redundant.** (E) folgt aus (A)+(D)+`QStar > 0` mit dem Mittelpunktargument: für
`Q > QStar` haben `(QStar+Q)/2` und `Q` beide Zeuge `EStar` (aus (D)), und `concrete_plateau_no_minimum`
(`SSZQuarticPlateau.lean:183`) schließt den Minimierer aus. Übersetzt in V02 `ausschluss_aus_plateau`. Das
Ziel ist dadurch nicht zu schwach formuliert — die fünfte Konjunktiv ist eine bequeme Explizitheit, keine
zusätzliche Behauptung.

**Konjunktiv (B) ist eigenständig.** (B) (`EStar < m·QStar`) wird von (A),(C),(D),(E) nicht geliefert: die
Struktursätze in V02 (`konstanten_eindeutig`, `plateau_unten_beschaenkt`) benutzen (B) nirgends, und keine
der vorhandenen Brücken vergleicht `EStar` mit der Geraden `m·Q`. Inhaltlich fordert (B), dass die Schwelle
strikt über dem Plateauwert in „Masseneinheiten" liegt (Sättigung setzt ein, solange noch strikte Bindung
herrscht). Ob (B) aus einer tieferen Analyse folgt oder eine echte Zusatzforderung ist, ist offen.

**Schwellwert `Q = QStar` selbst.** Das Ziel macht über Minimierer bei `Q = QStar` **keine** Aussage: (C) gilt
strikt unterhalb, (E) strikt oberhalb. Aus (A)+(D) folgt nur, dass `EStar` Zeuge bei `QStar` ist
(V02 `estar_ist_zeug`). Die physikalische Erwartung (Kollapsbild) ist: auch an der Schwelle kein Minimierer —
das Ziel ist dort bewusst schmäler als die vollständige Aussage. Eine Erweiterung um
`¬ ∃ u, GlobalMinimum … (quarticFunctional p QStar)` ist mit heutigem Bestand nicht beweisbar.

**`e : ℝ → ℝ` mit toten Werten.** Die Zeugfunktion wird auf ganz ℝ quantifiziert, benutzt werden nur Werte auf
`(0, ∞)`; für `Q ≤ 0` ist `e` frei. Harmlose Formulierungsschwäche (kein Einfluss auf die Stärke des Ziels).

**(A) ist schwächer als T06.** T06 (`QuarticPositiveInfimumTarget`, `SSZAnalyticTargets.lean:163`) fordert
Zeugen mit strikter Positivität; (A) nur Zeugen. T06 ⟹ (A) ist übersetzt (V01 `zeugfunktion_von_t06`); die
Umkehrung braucht die Positivität zusätzlich (V01 `t06_von_zeugfunktion`). Mit V08 (`zeugfunktion_aus_nichtleer`,
Hilfslemma) folgt (A) bereits aus der Nichtleere der Klasse — der reale Gehalt des Ziels liegt also vollständig
in (B)–(E).

**Keine leeren Konjunktive sonst; `EStar > 0` ist redundant.** Bei `QStar > 0` ist der Bereich `(0, QStar)` von (C)
nichtleer, `[QStar, ∞)` und `(QStar, ∞)` nichtleer. Der Randfall `EStar ≤ 0` ist aus den übrigen Konjunktiven
überhaupt nicht möglich: `e Q ≥ 0` gilt für jede totale Zeugfunktion (V07 `zeugfunktion_nichtnegativ`, aus der
punktweisen strikten Positivität des Funktionals, V07 `funktional_positiv`), also liefert die Strenge von (C) am
Punkt `Q = QStar/2 ∈ (0, QStar)` den Widerspruch `0 ≤ e(QStar/2) < EStar ≤ 0`. `EStar > 0` ist damit aus
(A) + (C-Strenge) + (`QStar > 0`) **herleitbar** und redundant wie (E); die Bereichsbedingung `∃ EStar > 0` trägt
keine eigenständige Forderung. Der Gegenprüfer hat dies als `GP09.gp4_estar_pos_redundant` gegen Lauf 12
kompiliert; die Koordination hat die Sonde zur Bestätigung selbst übersetzt (`T09Korrektur.estar_pos_herleitbar`,
ENDE 0, Axiombasis `propext, Classical.choice, Quot.sound`, Arbeitsbereich `dossier-korrektur-t09`). Eigenständig
tragend ist unter den Konjunktiven nur (B).

**Auch `QStar > 0` ist redundant (neu in der Gegenprüfung).** Aus (A) + (B) + (D) ist `QStar > 0` herleitbar
(`GP09.gp5_qstar_pos_redundant`; eigene Bestätigung `T09Korrektur.qstar_pos_herleitbar`, ENDE 0,
`propext, Classical.choice, Quot.sound`): wäre `QStar ≤ 0`, so liefert (B) `EStar < QStar·m ≤ 0`, während (D) am
Punkt `Q = max QStar 1 ≥ QStar` mit `Q > 0` den Wert `e Q = EStar` erzwingt und (A) mit der
Zeug-Nichtnegativität `e Q ≥ 0` liefert (Widerspruch). Beide
∃-Bereichsbedingungen (`EStar > 0`, `QStar > 0`) tragen also keine eigenständige Forderung; der reale Gehalt des
Ziels liegt in den Konjunktiven selbst, mit (B) als einziger eigenständiger Ungleichung.

**Keine ℚ/ℝ-Falle, kein Diskretisierungsartefakt.** Alle Größen sind ℝ-valued; es gibt keine Gitter- oder
Abzählbarkeitsquantoren. `e = 0`-Randfälle: der Ladungswert `Q = 0` ist aus (A),(C) ausgeschlossen; `EStar = 0`
ist durch (C) zusammen mit (A) und der punktweisen Positivität ausgeschlossen (Strenge `e Q < EStar` auf
`(0, QStar)` bei zugleich `e Q ≥ 0`). (B) dagegen schließt `EStar = 0` **nicht** aus: bei `EStar = 0` lautet (B)
genau `0 < QStar` und ist für jedes `QStar > 0` erfüllt — (B) schließt nur `EStar ≥ m·QStar` aus (Instanz von (B)
bei `EStar = 0` als Sonde `T09Korrektur.b_bei_estar_null` kompiliert; Berichtigung nach Beanstandung 2 der
Gegenprüfung, früher stand hier „durch (B)+`QStar > 0` indirekt ausgeschlossen").

**Verträglichkeit mit T06/T07/T08.** T07 liefert unterhalb eines (kleinen) `Q0` Zeugen, strikte Bindung
`e < m·Q` und Minimierer; T08 liefert die Kompaktheitsausgabe dahinter. (C) verlangt Minimierer für **jedes**
`Q ∈ (0, QStar)` — das ist eine Union über alle Q unterhalb der Schwelle, nicht nur kleiner Ladung; T07/T08
deckten ihren Bereich, nicht notwendig das ganze Intervall bis `QStar`. (D) macht eine Aussage **oberhalb**
der Schwelle, von der T07/T08 nichts behaupten. Widerspruchsfrei ist das Zusammenspiel; das Ziel ist aber
stärker als die Konjunktion der T06–T08-Aussagen (es verlangt unter anderem ein globales `EStar, QStar`-Paar
mit exakter Plateau-Konstanz).

**Zwei echte Wahrheitsrisiken (offen, nicht widerlegt).**
1. *Exakte Konstanz (D):* das Ziel behauptet, das monoton wachsende, in `Q²` konkave Infimum (V03) werde an
   einer **endlichen** Schwelle exakt konstant. Wäre das Infimum nur asymptotisch (`e Q < EStar` für alle
   endlichen Q), fiele (D) und mit ihm das ganze Ziel. Ein Gegenbeweis existiert ebensowenig wie ein Beweis;
   der Standardweg (Boden+Deckel an einem einheitlichen Wert, dann `plateau_from_upper_and_lower`) würde
   Konstanz liefern, wenn Boden und Deckel bewiesen wären (V08 `plateau_aus_boden_und_deckel`).
2. *Minimierer für jedes `Q < QStar` (C):* das verlangt Existenztheorie über den gesamten unteren Ladungsbereich.
   Scheitert sie für ein einziges `Q`, ist das Ziel für dieses `p` falsch. Auch hier: kein Beweis, keine Widerlegung.

## 4. Was in Lean bereits bewiesen ist

Aus der Typliste `SSZ-GM.txt` (vollständige Namen, abgeschrieben; alle mit Axiombasis
`[propext, Classical.choice, Quot.sound]`):

**Abstrakte Plateau-Theorie (`SSZQuarticPlateau.lean`).**
- `SSZPaper.Plateau.affine_energy` — `J x ≠ 0 → energy J H (a·s+(1−a)·t) x = a·energy J H s x + (1−a)·energy J H t x` (Affinität in `s`).
- `SSZPaper.Plateau.infimum_monotone` — `∀ x, 0 < J x → s ≤ t → Zeuge(s)=e → Zeuge(t)=d → e ≤ d`: das Infimum wächst in `Q²`.
- `SSZPaper.Plateau.infimum_concave` — `a·e + (1−a)·d ≤ k`: das Infimum ist konkav in `Q²`.
- `SSZPaper.Plateau.secant_controls_charge_term` — `(s−t)/(4·J x) ≤ energy J H s x − e`: Sekantenkontrolle.
- `SSZPaper.Plateau.plateau_excludes_attainment` — gleiches Infimum bei `t < s` schließt Minimierer bei `s` aus (Kern von (E)).
- `SSZPaper.Plateau.plateau_from_upper_and_lower` — Zeuge `e`, punktweiser Boden `C ≤ E x`, Deckel `e ≤ C` ⟹ `e = C` (Kern von (D)).

**Konkrete Brücken (`SSZQuarticPlateau.lean`).**
- `SSZPaper.Plateau.concrete_J_positive` — `0 < J4 p u` (aus der Admissibilität).
- `SSZPaper.Plateau.concrete_energy_identity` — `quarticFunctional p Q u = energy (J4 p) (H4 p) (Q²) u`.
- `SSZPaper.Plateau.concrete_plateau_no_minimum` — `0 < q < Q`, gleiches Infimum `E` bei `q` und `Q` ⟹ kein Minimierer bei `Q`.

**Abschätzungsbaukasten (`SSZQuarticPlateau.lean`).** `core_gap_inner` (Zeile 70), `core_gap_outer` (78),
`hardy_gap_combination` (89), `matter_energy_gap` (111), `plateau_lower_bound` (142), `plateau_strict_bound` (150)
— polynomial formulierte Kernungleichungen (Hardy-/AM-GM-artig), die in §8 des Sammeldossiers als
Abschätzungskette für den Morrey-Eingang gedacht sind; sie adressieren den Boden (L2), nicht (D)/(C) direkt.

**Infima-Brücken (`SSZEnergyBridges.lean`).**
- `SSZPaper.Analytic.infimum_witness_from_lower_bound` — `Nonempty X → (∀ x, a ≤ E x) → ∃ e ≥ a, InfimumWitness E e` (reelle Vollständigkeit; Typenspalte: `∀ {X} (E : X → ℝ), Nonempty X → ∀ (a : ℝ), (∀ (x : X), a ≤ E x) → ∃ e ≥ a, SSZPaper.InfimumWitness E e`).
- `SSZPaper.Analytic.quartic_functional_gap` — `LowEnergyLapse p Q E0 → min E0 (mstar p·Q/4) ≤ quarticFunctional p Q u`.
- `SSZPaper.Analytic.quartic_functional_positive_bound` — daraus `∃ a > 0, ∀ u, a ≤ quarticFunctional p Q u` **unter der Lapse-Hypothese**.
- `SSZPaper.Analytic.quartic_positive_infimum_from_lapse` — `Nonempty (QuarticDomain p) → (∀ Q > 0, ∃ E0 > 0, LowEnergyLapse p Q E0) → QuarticPositiveInfimumTarget p` (T06-Eingang).
- `SSZPaper.Analytic.quartic_positive_infimum_from_morrey` — dieselbe Reduktion über `MorreyCubeBound` (definiert `SSZEnergyBridges.lean:357`; `morrey_cube_yields_lapse`, Zeile 384: `0 < C → MorreyCubeBound p Q C → LowEnergyLapse p Q (1/(8·C))`).
- `SSZPaper.Analytic.flatToQuartic_energy`, `flatToQuartic._proof_1`, `vacuum_gravity_admissible`, `vacuum_weighted_norm`, `vacuum_weighted_potential`, `vacuum_field_energy` — das Vakuumfeld ist admissible und energiesensitiv korrekt eingebettet.
- `SSZPaper.Analytic.quartic_infimum_le_flat` — `InfimumWitness (quarticFunctional p Q) eR → InfimumWitness (flatFunctional p Q) eF → eR ≤ eF`.
- `SSZPaper.Analytic.gravity_energy_strict_positive` — `0 < Q → GravityAdmissible → 0 < gravityEnergy p Q f y`.
- Nichtnegativitäten: `matterT_nonnegative` (Zeile 46), `weightedV_nonnegative` (101), `W2_nonnegative` (58), `W4_nonnegative` (63), `weighted_integrand_nonnegative` (95), `concrete_potential_nonnegative` (42).

**Variationslogik (`SSZVariationalLogic.lean`).** `infimum_witness_unique` (Zeile 18: Eindeutigkeit des Zeugen),
`minimizer_attains_infimum` (31: Minimierer erreicht den Zeugenwert), `collapse_no_global_minimum` (41:
`(∀ x, 0 < E x) → (∀ eps > 0, ∃ x, E x < eps) → Zeuge 0 ∧ kein Minimierer`),
`lower_bound_excludes_zero_infimum` (55), `no_minimizer_below_threshold` (72), `binding_is_upward_closed` (62).

**Abgedeckt vs. nicht abgedeckt.** Abgedeckt (kernelgeprüft): die gesamte *Ordnungs- und Affinstruktur* des
Ziels — Monotonie (V03-1), Konkavität in `Q²` (V03-2), Minimierer-Ausschluss bei konstantem Infimum (V02-4),
Plateau-Fertigung aus Boden+Deckel (V08-3b), Zeugen-Fertigung aus Nichtleere+Boden (V08-2), Eindeutigkeiten
(V02-1, V02-5). **Nicht abgedeckt:** (i) `Nonempty (QuarticDomain p)`; (ii) ein einheitlicher Boden
`C ≤ quarticFunctional p Q u` für alle großen `Q` (die Lapse-/Morrey-Hypothese ist offen); (iii) der Deckel
`e Q ≤ C` oberhalb der Schwelle (explizite Kollaps-/Abschirmfamilien fehlen); (iv) Minimiererexistenz unterhalb
der Schwelle; (v) die Strenge `e Q < EStar` unterhalb; (vi) (B).

## 5. Die Lücke

Die fehlenden Aussagen, als Lean-Vorschläge (bewusst **unbewiesen**; Vor-schlag-Syntax, keine `axiom`-Deklaration,
kein Einzug in Beweisversuche), geordnet nach Abhängigkeit:

```lean
-- (L1) Einstieg: die zulässige Klasse ist nichtleer (konkretes Profil + Vakuumfeld).
--      Mathlib-Weg: glatter Bump (ContDiff, kompakter Träger) als RealProfile;
--      WeakGradient via Integrationsteils-Identität; dann flatToQuartic.
--      Schwierigkeit: gering, aber echter Arbeit (MemLp-Nachweise, IBP).
theorem quartic_domain_nonempty (p : SSZPaper.Analytic.Parameters) :
    Nonempty (SSZPaper.Analytic.QuarticDomain p) := sorry  -- Vorschlag, unbewiesen

-- (L2) Boden: ein einheitlicher positiver Wert C gilt punktweise oberhalb der Schwelle.
--      Schwierigkeit: hoch. Benötigt obere Kontrolle von weightedNorm (Lapse-Schranke
--      für y aus W2/W4 — Morrey-artige Abschätzung, der offene Eingang MorreyCubeBound/
--      LowEnergyLapse aus SSZEnergyBridges.lean:201,357) plus Skalierungsargument,
--      dass oberhalb QStar keine Konfiguration unter C kommt.
theorem plateau_boden (p : SSZPaper.Analytic.Parameters) (C QStar : ℝ) :
    0 < C → 0 < QStar →
    ∀ Q, QStar ≤ Q → ∀ u : SSZPaper.Analytic.QuarticDomain p,
      C ≤ SSZPaper.Analytic.quarticFunctional p Q u := sorry  -- Vorschlag, unbewiesen

-- (L3) Deckel: Kollaps-/Abschirmkonfigurationen (Feld Dip in y, Dichtekonzentration)
--      nähern C beliebig: explizite Testfamilie + Skalierungsrechnung.
--      Schwierigkeit: hoch (explizite Profile mit abgeschätzten Integrability + Grenzwert).
theorem plateau_deckel (p : SSZPaper.Analytic.Parameters) (C QStar : ℝ) :
    0 < C → 0 < QStar → ∀ Q, QStar ≤ Q → ∀ eps > 0,
      ∃ u : SSZPaper.Analytic.QuarticDomain p,
        SSZPaper.Analytic.quarticFunctional p Q u < C + eps := sorry  -- Vorschlag, unbewiesen

-- (L4) Minimiererexistenz unterhalb der Schwelle (Kern von (C), zweiter Teil).
--      Schwierigkeit: am höchsten. Direkte Methode der Variation: beschränkte
--      Minimiererfolgen, Nichtverschwinden (Konzentrierte Kompaktheit: aus (L2)-artigem
--      Boden + Ladungsstruktur), schwacher Limes bleibt admissible, Unteralternativität
--      (strikte Subadditivität in Q) schließt Vanishing/Dichotomy aus.
theorem quartic_minimierer_unterhalb (p : SSZPaper.Analytic.Parameters)
    (QStar EStar : ℝ) :
    0 < QStar → ∀ Q, 0 < Q → Q < QStar →
      ∃ u, SSZPaper.GlobalMinimum
        (SSZPaper.Analytic.quarticFunctional p Q) u := sorry  -- Vorschlag, unbewiesen

-- (L5) Strenge unterhalb (erster Teil von (C)): folgt typischerweise aus (L2)+(L3)-Baukasten
--      durch ein Skalierungsargument (Bindungszweig strikt unter dem Plateauwert).
theorem zeug_strikt_unterhalb (p : SSZPaper.Analytic.Parameters)
    (e : ℝ → ℝ) (C QStar : ℝ) :
    (∀ Q > 0, SSZPaper.InfimumWitness
        (SSZPaper.Analytic.quarticFunctional p Q) (e Q)) →
    0 < QStar → (∀ Q, QStar ≤ Q → e Q = C) →
    ∀ Q, 0 < Q → Q < QStar → e Q < C := sorry  -- Vorschlag, unbewiesen

-- (L6) (B): Schwelle über dem Plateauwert in Masseneinheiten (strikte Bindung an der Schwelle).
theorem schwelle_ueber_plateau (p : SSZPaper.Analytic.Parameters)
    (C QStar : ℝ) : 0 < C → 0 < QStar → C / p.m < QStar := sorry  -- Vorschlag, unbewiesen

-- (L7) Formale Fuge zwischen (L3) und `V08.plateau_aus_boden_und_deckel`:
--      aus (A) und der punktweisen Approximation (L3) folgt der Deckel
--      `e Q ≤ C` — genau die Voraussetzung `hdeckel` des Hilfslemmas
--      (V08_Reduktion.lean:76). Rein ordnungstheoretischer Schluss
--      (untere Schranke + `C + eps` für alle `eps > 0`), im Repo und in
--      den Beweisversuchen aber nicht kompiliert — deshalb als eigene
--      Lücke geführt (im Arbeitsbereich der Korrektur als Sonde
--      `T09Korrektur.deckel_aus_approximation` kompiliert, ENDE 0,
--      Standardaxiome).
theorem deckel_aus_approximation (p : SSZPaper.Analytic.Parameters)
    (e : ℝ → ℝ) (C QStar : ℝ) :
    (∀ Q > 0, SSZPaper.InfimumWitness
        (SSZPaper.Analytic.quarticFunctional p Q) (e Q)) →
    0 < QStar →
    (∀ Q, QStar ≤ Q → ∀ eps > 0,
      ∃ u : SSZPaper.Analytic.QuarticDomain p,
        SSZPaper.Analytic.quarticFunctional p Q u < C + eps) →
    ∀ Q, QStar ≤ Q → e Q ≤ C := sorry  -- Vorschlag, unbewiesen
```

Warum das schwer ist: (L2) verlangt eine **uniforme** Feldkontrolle (das Gewicht `e^(-4y)` darf den Ladungsterm
nicht beliebig drücken, weil `W2`/`W4` den Feldgradienten bestrafen — die notwendige Ungleichung ist
Morrey-artig und steht im Repo nur als offene Definition `MorreyCubeBound`/`LowEnergyLapse`);
(L3) verlangt eine explizite Testfamilie mit Kontrollgrenzwert (kein Standard-Mathlib-Baustein);
(L4) ist ein klassisches Konzentrierte-Kompaktheit-Programm (kein Teil davon ist in Mathlib oder im Repo
formalisiert); (L5)/(L6) sind Skalierungs-/Bindungsargumente, die auf (L2)/(L3) aufsitzen; (L7) ist kein
analytischer, sondern ein fehlender **formaler** Schluss (korrigiert nach Beanstandung 6 der Gegenprüfung, die
die Fuge zwischen (L3) und `V08.plateau_aus_boden_und_deckel` als unbenannt nachwies). Sobald
(L1)–(L3) für ein Paar `(C, QStar)` vorliegen, liefern (L7), `V08.zeugfunktion_aus_nichtleer`,
`V08.plateau_aus_boden_und_deckel` und `V07.ziel_aus_plateau` (Hilfslemma) die Fugen (A),(D),(E) — wobei (L7)
erst die Deckel-Voraussetzung `hdeckel` von `V08.plateau_aus_boden_und_deckel` bereitstellt;
(C) braucht zusätzlich (L4)/(L5), (B) braucht (L6).

## 6. Beweisversuche

Ordner `forschung/abdeckung/dossiers/beweisversuche/T09/`; alle gegen Replay Lauf 12 übersetzt
(`WERK=…/t09-bau`, `REPLAY=…/replay-voll-12/bau`), zwei Enddurchgänge in Abhängigkeitsreihenfolge; Protokolle
mit `QUELLE`-/`MITMODUL`-/`ENDE`-Zeilen; je Satz der übersetzten Dateien eine `#print axioms`-Zeile im Protokoll
(Registerprüfung bestanden, 29 Sätze in 7 geprüften Dateien, nur `propext, Classical.choice, Quot.sound`).

| Datei | Inhalt (Kurzform) | Kategorie | Ergebnis |
|---|---|---|---|
| `Kontrolle.lean` | Umgebungs-/Typenprobe (Zieltyp, Torzeile als Kommentar, Kernbausteine). Zählt laut Kurzanleitung nicht als Versuch. | – | ENDE 0; 0 Sätze |
| `V01_Zeugfunktion.lean` | `zeugfunktion_von_t06`: T06 + Auswahl ⟹ totale positive Zeugfunktion; `t06_von_zeugfunktion`: Rückrichtung; `zeugfunktion_von_lapse` (**Hilfslemma**, T06-Bausteine als Hypothese) | (a) neu (zwei Sätze) + Hilfslemma | ENDE 0; 3 Sätze; Axiome `propext, Classical.choice, Quot.sound` |
| `V02_Struktur.lean` | `zeug_energy`, `zeugfunktion_eindeutig`, `estar_ist_zeug`, `plateau_unten_beschaenkt` (e Q ≤ EStar unterhalb via Monotonie), `ausschluss_aus_plateau` ((E) aus (A)+(D)), `konstanten_eindeutig` | (a) neu | ENDE 0; 6 Sätze; nur Standardaxiome |
| `V03_Monotonie_Konkavitaet.lean` | `zeugfunktion_monoton` (jede totale Zeugfunktion wächst in Q), `zeugfunktion_konkav_in_Qquadrat` (konkav in Q²) | (a) neu | ENDE 0; 3 Sätze; nur Standardaxiome |
| `V04_AbstrakteReproduktion.lean` | Aussagen-identische Neuausweise der sechs abstrakten Plateau-Sätze (eigene `energyX`) | (b) Reproduktion | ENDE 0; 6 Sätze; nur Standardaxiome |
| `V05_KonkreteReproduktion.lean` | Aussagen-identische Neuausweise von `concrete_J_positive`, `concrete_energy_identity`, `concrete_plateau_no_minimum` über die Original-Objekte | (b) Reproduktion | ENDE 0; 3 Sätze; nur Standardaxiome |
| `V06_Torprobe.lean` | Direkter Anlauf auf die Torzeile; `exact ?reduktionsbasis_fehlt` + `#check finite_plateau_closed` | (c) gescheitert | ENDE 1; Fehlerbild: (i) `unknown identifier SSZPaper.Plateau.finite_plateau_closed` (Zeile 45), (ii) ungelöstes Ziel `⊢ FinitePlateauTarget p` an der Reduktionsbasis (Zeilen 31/40). Bestätigt gegen Lauf 12. |
| `V07_BedingteErzeugung.lean` | `ziel_aus_plateau` (**Hilfslemma**: (A)+(C)-Teile+(D)+Strenge+Minimierer ⟹ Ziel, (E) abgeleitet), `funktional_positiv` (punktweise strikt positiv für Q>0), `zeugfunktion_nichtnegativ`, `zeugfunktion_aus_ziel` | (a) neu (drei Sätze) + Hilfslemma | ENDE 0 (nach Korrektur dreier Fehlerstellen: fehlendes `Q`-Argument in zwei Anwendungen, fehlende `.2`-Projektion); 4 Sätze; nur Standardaxiome |
| `V08_Reduktion.lean` | `funktional_nichtnegativ` (0 ≤ Funktional punktweise, rein), `zeugfunktion_aus_nichtleer` (**Hilfslemma**: Konjunktiv (A) aus `Nonempty (QuarticDomain p)`), `nichtleer_von_flat` (Nichtleere vom Flat- auf den Quartic-Bereich), `plateau_aus_boden_und_deckel` (**Hilfslemma**: Boden+Deckel ⟹ (D) und (E)) | (a) neu (zwei Sätze) + zwei Hilfslemmata | ENDE 0; 4 Sätze; nur Standardaxiome |

Zu (c): der einzige gescheiterte Versuch ist V06; sein Fehlerbild ist die Kernbeobachtung des Dossiers — die
Torzeile existiert als Konstante nicht, und der fehlende Beweis zerfällt genau in die in Abschnitt 5 gelisteten
Eingänge (L1)–(L6). V07 war beim Auffinden des Dossiers fehlerhaft (Protokoll ENDE 1 vom 10. Dezember, mit
drei lokalisierten Fehlerstellen); die Fehler wurden repariert und der Versuch anschließend erfolgreich
übersetzt — kein Beweisfortschritt wurde dabei behauptet, das Hilfslemma trägt weiterhin alle analytischen
Teile als Hypothesen.

## 7. Mathematische Einschätzung

Nach heutigem Stand der Analysis ist das Ziel **plausibel, aber unbewiesen**. Es formalisiert das
kritische-Ladungs-Sättigungsphänomen: nach der plausibelsten Lesart wächst das Infimum unterhalb einer
kritischen Ladung (Bindungszweig) und wird oberhalb davon konstant, weil Feldkonfigurationen mit tiefem
`y`-Dip (Abschirmung via `e^(-4y)`-Gewicht) den Ladungsterm `Q²/(4·J)` zu einer festen Kostenkonstanten machen;
oberhalb der Schwelle nähern sich immer extremere Abschirmkonfigurationen dem Wert an, ohne ihn zu erreichen.
Kernelgeprüfte Struktur: `e` ist monoton und in `Q²` konkav (V03); konkave, monotone, nach oben beschränkte
Funktionen haben einen Grenzwert — die **exakte** Konstanz ab einem endlichen `QStar` (Konjunktiv (D)) ist die
harte Zusatzbehauptung und der wahrscheinlichste Bruchpunkt, falls das Ziel falsch sein sollte. Die
Literaturklasse, in der solche
Argumente geführt werden, ist die Variationsrechnung mit Ladungsnebenbedingung und kritischem Ladungswert
(strikte Subadditivitäts-/Bindungsungleichungen, konzentrierte Kompaktheit; die Standardbaukästen, ohne dass
hier ein konkreter Titel erfunden wird).

Realistisch fehlen **sechs Lemma-Familien**: (F1) konkrete Testprofile + schwache Ableitungen (L1);
(F2) uniforme Feldkontrolle/Morrey-Eingang für den Boden (L2 — im Repo als offene Definition
`MorreyCubeBound`/`LowEnergyLapse` bereits sauber isoliert); (F3) Kollaps-/Abschirm-Testfamilie für den Deckel
(L3); (F4) Existenz- und Kompaktheitstheorie unterhalb der Schwelle (L4; überlappt mit T07/T08);
(F5) Skalierungs-Strenge unterhalb (L5); (F6) Schwellwert-Bindung (L6). F1–F3 zusammen mit den übersetzten
Fugen (V07, V08) würden die Konjunktive (A), (D) und (E) liefern; (B) braucht zusätzlich F6; (C) braucht
zusätzlich F4 und F5.

## 8. Belege

Übersetzen (Zweig `research/prime-inversion-traversal`):

```
cd /home/error/.local/share/ssz-abdeckung/2026-12-10
WERK=/home/error/.local/share/ssz-abdeckung/2026-12-10/t09-bau \
REPLAY=/home/error/.local/share/lean-pruefung/scratch/replay-voll-12/bau \
bash dossier_bau.sh T09 <Modul>
```

Protokoll-Endecodes (zwei Enddurchgänge, 11. Dezember 2026): `Kontrolle 0`, `V01_Zeugfunktion 0`,
`V02_Struktur 0`, `V03_Monotonie_Konkavitaet 0`, `V04_AbstrakteReproduktion 0`, `V05_KonkreteReproduktion 0`,
`V06_Torprobe 1`, `V07_BedingteErzeugung 0`, `V08_Reduktion 0`.

SHA-256 der Beweisversuche (`beweisversuche/T09/`):

| Datei | SHA-256 |
|---|---|
| `Kontrolle.lean` | `3a3e4fe2d22b8aa74dceb338c511d521a48511e2b2366e3bd4076890789f1d96` |
| `V01_Zeugfunktion.lean` | `4b92d26b8f308783b0a0555ec9d940f1b0ef3625a44168a5581cd961c2ec0cc4` |
| `V02_Struktur.lean` | `81992cf3b44177ed5fe9e3ff31e3b3d8d71f9238845340247eb248c0cc01bccf` |
| `V03_Monotonie_Konkavitaet.lean` | `1de4c8c14c2273934f70c6d42add59d5c5fb6eae32d259a71cb5e15af091839a` |
| `V04_AbstrakteReproduktion.lean` | `5a94cb3e22a0af355e7984c5f2ec2fd789e1e30e1cb2d14d9e0e55f92c05983a` |
| `V05_KonkreteReproduktion.lean` | `042f5bdf9b2ebbcae4a837b9a53ffbf7cba59b418a9e9f3a7b503792483ee9f9` |
| `V06_Torprobe.lean` | `4408f4a768035e17bd58b4af6e1e41ccad164c91671badc8cda6a300a4356351` |
| `V07_BedingteErzeugung.lean` | `924cc4ad971f38715a664b69dfa0593a09e5a48208b01c35dbfbcb5c37a651f1` |
| `V08_Reduktion.lean` | `627fdcfce1f26597ebebac73452691f87542e929912e593fa40ad33916998a09` |

Register-Selbstprüfung (Auftrag Punkt 4): `beweisversuche` meldet 9 Dateien mit Endecodes (8× 0, 1× 1 für V06);
`versuchsaxiome` prüft 29 Sätze in 7 Dateien, alle nur mit `propext, Classical.choice, Quot.sound` — keine
Beanstandung. Quellen-Hashes der im Dossier zitierten Dateien: `SSZQuarticPlateau.lean`
`88baa4ab740f6c721b1fcc434c34a569bed2703e7dce7a059210665e7df61e8d`, `SSZAnalyticTargets.lean`
`be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5`, `SSZVariationalLogic.lean`
`fdc116093f46a897437704a5a9622cef2c39a631e673591de76730c3ffd9a160`, `SSZPotential.lean`
`61dc9de941e718db3a4243360e68af6fe804cf82310fe347d1f99ff430072a4a`, `SSZEnergyBridges.lean`
`567d82ddca3e24cca86575f071c50744773f270a05f33842038711dcedc90da9`, `SSZPlateauGate.lean`
`890cfebbd5a15467d03a923c59f36da93defa5004ad7bbaf2d14b5571f9b448c`.

## Nachtrag der Koordination nach der Gegenprüfung

Stand: 11. Dezember 2026, 00:54 UTC (`date -u`). Anlass: die Gegenprüfung `gegenpruefung/T09.md` (Urteil
FEHLERHAFT, sieben Beanstandungen: 2 substanzielle, 4 kleine, 1 Lücke). Alle sieben Beanstandungen wurden vor der
Berichtigung selbst nachgeprüft — am Lean-Quelltext unter `forschung/ssz/gesamtmanuskript/`, an den Typlisten
`/home/error/.local/share/ssz-abdeckung/2026-12-10/lean/typen/`, an den Protokollen und durch Nachzählen
(`grep -n`, `wc`, `sha256sum`) — und alle sieben treffen zu; es gibt keinen Eintrag „STEHT LASSEN“. Für die zwei
substanziellen Beanstandungen wurden die Sonden des Gegenprüfers (`GP09.gp4_estar_pos_redundant`,
`GP09.gp5_qstar_pos_redundant` aus `GP09Sonde.lean` im Ordner `gegenpruefung-t09/`) gelesen, auf vollständige
Aussage und fehlende Zusatzvoraussetzungen geprüft und zur eigenen Bestätigung im Arbeitsbereich
`/home/error/.local/share/ssz-abdeckung/2026-12-10/dossier-korrektur-t09/` neu übersetzt
(`T09KorrekturSonde.lean`, SHA-256
`b15dc7dcbf974fb75e1b5a6636fd4175c176106ec396e0d1436c7051e2a898e8`; gegen die Bauausgaben von Lauf 12, gleicher
Suchpfad wie `dossier_bau.sh`, `-DwarningAsError=true`): ENDE 0, alle sechs Sätze der Sonde
(`funktional_strikt_positiv`, `zeug_nichtnegativ`, `estar_pos_herleitbar`, `qstar_pos_herleitbar`,
`b_bei_estar_null`, `deckel_aus_approximation`) mit Axiombasis `propext, Classical.choice, Quot.sound`, kein
`sorryAx`. **Unverändert bleiben** die Status auf den drei Achsen (OPEN / NOT_FORMALIZED / LEAN_OK nur je
Umgebungssatz), der Zähler „0 von 9 Zielen geschlossen“, die Bewertung der Beweisversuche und alle
Beweisversuchsdateien samt Protokollen (keine `.lean`-Datei geändert, keine Nacharbeit vom Protokoll verlangt).

| Nr. | Was stand | Was steht jetzt | Beleg |
|---|---|---|---|
| 1 | Abschnitt 3, Absatz „Keine leeren Konjunktive sonst“: „`EStar > 0` ist also keine überflüssige, sondern eine tragende Forderung.“ | Absatz umformuliert: `EStar > 0` ist aus (A) + (C-Strenge) + (`QStar > 0`) **herleitbar** (Widerspruch `0 ≤ e(QStar/2) < EStar ≤ 0`) und damit redundant wie (E); eigenständig tragend ist nur (B). Dazu neuer Absatz: auch `QStar > 0` ist redundant, aus (A)+(B)+(D) herleitbar (neue Einsicht der Gegenprüfung, `GP09.gp5_qstar_pos_redundant`, eigene Bestätigung `T09Korrektur.qstar_pos_herleitbar`). | `gegenpruefung-t09/GP09Sonde.lean` (gp2–gp5); eigene Sonde `T09Korrektur.estar_pos_herleitbar`/`qstar_pos_herleitbar`, ENDE 0, Standardaxiome; Dossier Abschnitt 3 |
| 2 | Abschnitt 3, Absatz „Keine ℚ/ℝ-Falle …“: „`EStar = 0` durch (B)+`QStar > 0` indirekt ausgeschlossen.“ | Berichtigt: `EStar = 0` ist durch (C) zusammen mit (A) und der punktweisen Positivität ausgeschlossen; (B) ist bei `EStar = 0` gerade `0 < QStar` und schließt nur `EStar ≥ m·QStar` aus. | (B)-Instanz bei `EStar = 0` kompiliert als `T09Korrektur.b_bei_estar_null` (ENDE 0, Standardaxiome); Herleitung wie in Beanstandung 1 über `zeug_nichtnegativ` |
| 3 | Abschnitt 2, Tabellenzeile `FlatAdmissible`: „0 < normSq f + vier Integrierbarkeiten“ | „0 < normSq f + **drei** Integrierbarkeiten“ | `SSZAnalyticTargets.lean:92–95` (genau drei `Integrable`-Klauseln, Zeilen 93–95) |
| 4 | Abschnitt 2, Tabellenzeile „Space, MatterProfile, …“: `SSZAnalyticTargets.lean:16,34,41,27` | `SSZAnalyticTargets.lean:16,35,41,27` (Zeile 34 ist der Docstring) | `SSZAnalyticTargets.lean:34–35` |
| 5 | Abschnitt 2, Definitionstabelle: Kettenglieder fehlten | Drei Tabellenzeilen ergänzt: `matterGradientSq` (:69–70), `fieldGradientSq` (:72–73), `WeakGradient` (:20–24) | `SSZAnalyticTargets.lean:20–24,69–70,72–73`; Abhängigkeiten `matterT` (:76), `W2` (:85–86), `W4` (:87–89), `GravityAdmissible` (:101), `QuarticAdmissible` (:111) |
| 6 | Abschnitt 5, „Warum das schwer ist“: „Sobald (L1)–(L3) … liefern … die Fugen (A),(D),(E)“ — übersprang die nicht formalisierte Fuge zwischen (L3) und `V08.plateau_aus_boden_und_deckel` (dort Voraussetzung `hdeckel : ∀ Q, QStar ≤ Q → e Q ≤ C`) | Als eigene Lücke **(L7)** benannt (`deckel_aus_approximation`, Vorschlag mit `sorry`-Auszeichnung) und die Fugenbehauptung berichtigt: (L7) stellt erst die Deckel-Voraussetzung bereit | `V08_Reduktion.lean:76`; Schluss als `T09Korrektur.deckel_aus_approximation` kompiliert (ENDE 0, Standardaxiome); Dossier Abschnitt 5 |
| 7 | Abschnitt 0, Status Verifikation: „Typliste `SSZ-GM.txt` Zeilen 1778–1900“ | „Zeilen **1778–1901**“ (Axiomzeile des letzten Plateau-Satzes `secant_controls_charge_term` bei 1901) | `SSZ-GM.txt:1898–1901` (Überschrift 1898, Typzeilen 1899–1900, Axiomzeile 1901) |

Außerdem, aus der nicht zählenden Anmerkung der Gegenprüfung zu Abschnitt 0 übernommen: das Docstring-Zitat im
Kopf um den Nachsatz „The identification with point capacity is separate." vervollständigt (Zeilenangabe 208–209
war bereits korrekt). Keine weitere Stelle wurde geändert; Abschnitte 1, 4, 6, 7 und die restlichen Teile von 0,
2, 3, 5, 8 stehen nach Prüfung zu Recht (Bestätigungen der Gegenprüfung).
