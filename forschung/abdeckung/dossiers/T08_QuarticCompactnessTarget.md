# Einzeldossier T08: `QuarticCompactnessTarget`

**Stand:** 10. Dezember 2026 (Europe/Berlin). Verfasser: Arbeitsplatz `error` (kein root).
**Arbeitszweig:** `research/prime-inversion-traversal` im Repo `/home/error/Dokumente/beweise`.

## 0. Kopf

| Feld | Wert |
|---|---|
| Ziel-ID | T08 |
| Vollständiger Lean-Name | `SSZPaper.Analytic.QuarticCompactnessTarget` |
| Definition | `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`, Zeilen 216–227 |
| SHA-256 der Zieldatei | `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` |
| Torzeile | `SSZExactClosureGate.lean`, Zeile 20: `#check (quartic_compactness_closed : ∀ p : Parameters, QuarticCompactnessTarget p)` |
| Torstatus (Replay Lauf 8) | **FEHLER an Zeile 20**: `unknown identifier 'quartic_compactness_closed'` (Log: `/home/error/.local/share/lean-pruefung/scratch/replay-voll-8/logs/SSZ-GM__SSZExactClosureGate.compile.log`). Es gibt kein Zertifikat; das Tor ist rot, wie erwartet. |
| Status mathematisch | **CONDITIONAL** – nach Sammeldossier V3 (§4–6, §8.3) in einem Sobolev-Rahmen mit einem noch nicht formalisierten Morrey-Interpolationssatz wahr; kein Kernelbeweis, keine gründliche Unabhängigkeitsprüfung. Nicht PROVEN_ANALYTIC, nicht REFUTED. |
| Status formal | **NOT_FORMALIZED** – kein Satz der Typlisten berührt die drei Distanzintegrale oder `FieldUniformConvergence` (geprüft per grep über `SSZ-GM.txt`); das Tor kennt den Bezeichner nicht. |
| Verifikation | **LEAN_OK** für die 37 öffentlichen Hilfssätze der Versuche V01–V06 nebst dem privaten Hilfslemma `squeeze_zero` in V02 (jeweils `#print axioms` = `propext, Classical.choice, Quot.sound`); NANODA_OK nicht geprüft (kein Nanoda-Lauf in dieser Umgebung für die Versuche). Das **Ziel selbst** ist durch keinen der Versuche verifiziert. |
| Zählstand | Es bleiben **0 von 9 Zielen geschlossen**; dieses Dossier ändert das nicht (kein übersetzter Zielbeweis vorhanden). |

## 1. Zielaussage

Wörtlich aus `SSZAnalyticTargets.lean` (Zeilen 216–227):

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

Torform (Zeile 20 des Gates): `∀ p : Parameters, QuarticCompactnessTarget p` – ohne zusätzliche
Voraussetzungen; `Parameters` trägt bereits `0 < m`, `0 < lam`, `lam < m^2`, `0 < b`, `0 < G`,
`0 < ell` (Zeilen 48–59).

In mathematischer Schreibweise (Quantorreihenfolge exakt wie im Lean-Text):

> Es gibt eine Ladungsschwelle `Q0 > 0`, sodass für jede Ladung `Q` mit `0 < Q < Q0` gilt:
> Für jeden reellen Wert `e` und jede Folge `seq` zulässiger Paare `(f, y)` mit
> `InfimumWitness E e` und `E(seq n) → e` (d. h. `MinimizingSequence E e seq`, `E = quarticFunctional p Q`)
> existieren ein zulässiges Paar `u`, eine streng monotone Teilfolgenauswahl `index` und
> Verschiebungen `shift : ℕ → ℝ³` mit
> 1. `u` ist globaler Minimierer von `E`,
> 2. die Summe der drei Distanzintegrale (L²-Materieabstand inkl. Gradienten, L²-Feldgradientabstand,
>    quartischer Feldgradientabstand, jeweils `(seq (index n))` gegen `u` mit Verschiebung `shift n`)
>    konvergiert gegen 0,
> 3. das Feld der Teilfolge konvergiert entlang derselben Verschiebungen im wesentlichen Supremum
>    gegen das Feld von `u` (`FieldUniformConvergence`).

## 2. Vollständige Entfaltung

Alle Pfadangaben relativ zu `forschung/ssz/gesamtmanuskript/`; Zeilen geprüft am Quelltext vom 10.12.2026.

### 2.1 Grundobjekte

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `Space` | `Fin 3 → ℝ` in Koordinaten | `SSZAnalyticTargets.lean:16` |
| `WeakGradient f g` | schwache Ableitung getestet gegen glatte kompakt getragene Testfunktionen (Produkt-Lebesgue-Maß) | `SSZAnalyticTargets.lean:20` |
| `RealProfile` | reelles H¹-Profil: `f`, `grad`, `MemLp f 2 volume`, `MemLp (grad i) 2 volume`, `weak` | `SSZAnalyticTargets.lean:27–32` |
| `MatterProfile` | zwei reelle Komponenten (re/im) | `SSZAnalyticTargets.lean:35–37` |
| `SegmentProfile` | homogenes H¹-Feld: `y`, `grad`, `MemLp y 6 volume`, `MemLp (grad i) 2 volume`, `weak` (Vakuumrandwert im L⁶-Sinn) | `SSZAnalyticTargets.lean:41–46` |
| `Parameters` | `m, lam, b, G, ell` mit den sechs Positivitäts-/Schrankenfeldern | `SSZAnalyticTargets.lean:48–59` |
| `mstar p` | `√(m² − λ)` | `SSZAnalyticTargets.lean:61` |
| `potential p u` | `saturatingPotential (m²−λ) λ b u` | `SSZAnalyticTargets.lean:63–64` |
| `saturatingPotential m2 lam b u` | `m2*u + lam/b*log(1+b*u)` | `SSZPotential.lean:10–11` |
| `potential_lower` / `potential_upper` | `m2*u ≤ P(u) ≤ (m2+lam)*u` für `u ≥ 0` | `SSZPotential.lean:16–23` bzw. `25–37` |
| `density f x` | `(re.f x)² + (im.f x)²` | `SSZAnalyticTargets.lean:66–67` |
| `matterGradientSq f x`, `fieldGradientSq y x` | Gradientenquadratsummen | `SSZAnalyticTargets.lean:69–73` |

### 2.2 Energieterme und Zulässigkeit

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `normSq f` | `∫ density f` | `SSZAnalyticTargets.lean:75` |
| `matterT f` | `∫ matterGradientSq f` | `SSZAnalyticTargets.lean:76` |
| `matterV p f` | `∫ potential p (density f)` | `SSZAnalyticTargets.lean:77–78` |
| `weightedNorm f y` | `∫ e^(−4y) · density f` | `SSZAnalyticTargets.lean:80–81` |
| `weightedV p f y` | `∫ e^(−2y) · P(density f)` | `SSZAnalyticTargets.lean:82–84` |
| `W2 p y` | `(∫ fieldGradientSq)/(8πG)` | `SSZAnalyticTargets.lean:85–86` |
| `W4 p y` | `ℓ²/(8πG) · ∫ e^(2y)·(fieldGradientSq)²` | `SSZAnalyticTargets.lean:87–89` |
| `FlatAdmissible` | `0 < normSq` + vier Integrabilitäten | `SSZAnalyticTargets.lean:92–95` |
| `GravityAdmissible` | `FlatAdmissible` + `0 < weightedNorm` + drei Integrabilitäten (inkl. `fieldGradientSq`) | `SSZAnalyticTargets.lean:97–101` |
| `QuarticAdmissible` | `GravityAdmissible` + `Integrable (e^(2y)·(fieldGradientSq)²)` | `SSZAnalyticTargets.lean:108–111` |
| `QuarticDomain p` | Subtyp `{u : MatterProfile × SegmentProfile // QuarticAdmissible p u.1 u.2}` | `SSZAnalyticTargets.lean:129–130` |
| `gravityEnergy p Q f y` | `Q²/(4·weightedNorm) + matterT + weightedV + W2` | `SSZAnalyticTargets.lean:116–118` |
| `quarticEnergy p Q f y` | `gravityEnergy + W4` | `SSZAnalyticTargets.lean:120–122` |
| `quarticFunctional p Q` | `quarticEnergy` auf `QuarticDomain p` | `SSZAnalyticTargets.lean:138–139` |

### 2.3 Variationslogik (Zielbestandteile)

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `InfimumWitness E e` | `(∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e + eps)` | `SSZVariationalLogic.lean:15–16` |
| `GlobalMinimum E x` | `∀ z, E x ≤ E z` | `SSZVariationalLogic.lean:12–13` |
| `MinimizingSequence E e seq` | `InfimumWitness E e ∧ Tendsto (fun n => E (seq n)) atTop (nhds e)` | `SSZAnalyticTargets.lean:193–195` |

### 2.4 Kompaktheitsbegriffe des Ziels (alle drei nur als Definitionen)

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `matterDistanceSq f g a` | `∫ ((re.f(x+a)−re.f x)² + (im.f(x+a)−im.f x)²) + ∫ Σᵢ ((re.grad i(x+a)−re.grad i x)² + …)` – L²-Abstand inklusive Gradientenanteil | `SSZAnalyticTargets.lean:175–178` |
| `fieldDistanceSq y z a` | `∫ Σᵢ (y.grad i (x+a) − z.grad i x)²` | `SSZAnalyticTargets.lean:180–181` |
| `fieldDistanceFourth y z a` | `∫ (Σᵢ (y.grad i (x+a) − z.grad i x)²)²` – quartischer Gradientabstand | `SSZAnalyticTargets.lean:183–184` |
| `FieldUniformConvergence seq y shift` | `∀ eps > 0, ∃ N, ∀ n ≥ N, ∀ᵐ x, |(seq n).y (x+shift n) − y.y x| ≤ eps` – Konvergenz im wesentlichen Supremum entlang Folgen von Verschiebungen | `SSZAnalyticTargets.lean:188–191` |

Bemerkung zum Kommentar der Quelle (Zeilen 186–187): die Definition ist bewusst im
Wesentlichen-Supremum-Sinn gehalten, „so representatives on null sets cannot spoil a
compactness statement" – diese Absicht ist in der Definitionskette realisiert, aber kein
einziger Lean-Satz benutzt sie (Abschnitt 4).

## 3. Trivialitäts- und Wahrheitsprüfung

**Leere Quantorstellen (formal verifiziert in V01):**

1. Der Quantor `∀ e : ℝ` ist außerhalb eines einzigen Werts **leer**: `MinimizingSequence E e seq`
   enthält `InfimumWitness E e`, und Infimumzeugen sind eindeutig
   (`SSZPaper.infimum_witness_unique`, `SSZVariationalLogic.lean:18`). Zwei Werte `e ≠ d`
   können nicht beide eine Minimierungsfolge tragen – bewiesen als
   `T08.V01.minimizing_sequence_value_unique`. Damit trägt pro Ladung `Q` genau der
   Infimumswert die Aussage; für jedes andere `e` ist die Prämisse des Implikationskörpers
   für jede Folge falsch, die Implikation wahr.
2. Aus der strikten Positivität des quartischen Funktionals für `Q ≠ 0`
   (`T08.V01.quartic_functional_strict_positive`, neu bewiesen) folgt
   `0 ≤ e` für jeden Wert `e`, der eine Minimierungsfolge trägt
   (`T08.V01.infimum_nonneg_of_strictly_positive`,
   `T08.V01.minimizing_value_nonneg`). Negative `e` treten also nicht auf.
3. `Q ≤ 0` und `Q ≥ Q0` sind ausgeschlossen; nur `0 < Q < Q0` wird gefordert.
4. **Leerer zulässiger Klasse:** Wäre `QuarticDomain p` leer, so wäre `InfimumWitness` für
   jedes `e` falsch (die Approximationskonjunktiv braucht ein `x`), also jede
   Minimierungsfolge leer und das gesamte Ziel trivial wahr. Umgekehmt: Nichtleerheit
   macht das Ziel nicht-trivial und ist selbst **nicht formalisiert** – es gibt in den
   Quellen kein konstruiertes nichttriviales Materieprofil (`vacuum` existiert nur als
   `SegmentProfile`, `SSZEnergyBridges.lean:276`; `flatToQuartic` braucht ein
   `FlatDomain`-Element). Nichtleerheit ist damit ein offener Vorabbaustein, den T06/T08
   gemeinsam brauchen (vgl. Zielfile zu T06, „Ist `QuarticDomain` nichtleer?").

**Formulierungsrisiken (nominell geprüft, nicht formalisiert):**

5. **Das Fenster `Q < Q0` ist tragend, nicht Zierat.** Für Ladungen oberhalb des Plateaus
   existiert nachweislich kein Minimierer:
   `SSZPaper.Plateau.concrete_plateau_no_minimum`
   (`SSZQuarticPlateau.lean:183–206`, Typliste SSZ-GM) schließt `GlobalMinimum` für
   `q < Q` aus, sobald beide Infimumswerte übereinstimmen. Ein Kompaktheitsanspruch ohne
   kleine-Ladungs-Fenster kollidierte also direkt mit dem Plateauergebnis; die
   Verträglichkeit von T08 mit T09 (`FinitePlateauTarget`) beruht genau auf diesem Fenster.
6. **Unabhängigkeit der Konjunktiven 2 und 3:** `FieldUniformConvergence` (wesentliches
   Supremum entlang Verschiebungen) und die L²-/L⁴-Distanzintegrale kontrollieren sich
   auf dem unbeschränkten Maßraum **nicht gegenseitig**: wandernnde Träger geben
   a.e.-uniforme Konvergenz ohne L¹/L⁴-Konvergenz; gegenläufige Nadeln geben
   L⁴-Konvergenz ohne uniforme a.e.-Konvergenz. Beide Konjunktiven tragen damit
   eigenständige analytische Last. Formalisiert habe ich nur die positive Richtung der
   Summenkonjunktiv (V02) und die Teilfolgenstabilität von `FieldUniformConvergence`
   (V04); die Gegenbeispiele sind **nicht** in Lean konstruiert (Dokumentation hier und
   im Kopfbegriff von V04; dies ist eine explizit deklarierte Formalisierungslücke).
7. **Vertreterwahl:** `FieldUniformConvergence` bezieht sich auf die konkrete Funktion
   `(seq n).y` des Strukturfeldes. Da die Forderung a.e. ist, sind Vertreteränderungen
   auf Nullmengen unschädlich – konsistent mit dem Quellkommentar. Die
   Distanzintegrale dagegen sind echte Zahlenwerte; Vertreter auf Nullmengen ändern sie
   nicht (Integral über Nullmengen), sofern die Integranden integrierbar sind. Für
   Minimierungsfolgen ist diese Integrierbarkeit Teil des herzustellenden
   Energiebundes (Sammeldossier §4), nicht der Aussage selbst.
8. **Der Wert `e` ist nicht als positiv gefordert** und braucht es auch nicht (Punkt 2).
   Ebenso verlangt die Aussage für `e` keinen Zusammenhang mit `p.m*Q`; der wird erst
   von T07 über `quartic_existence_from_compactness` hereingenommen.
9. **Schiefstelle (nominell):** Die Konklusion fordert `Tendsto … (nhds 0)` für die
   *Summe* der drei Distanzintegrale. Wegen V02 ist das äquivalent zur getrennten
   Konvergenz – die Formulierung ist also scharf, aber nicht minimal-präzise; ein
   formaler Beweis darf (und wird) die Summe zerlegen.
10. **Wahrheit für alle `p`:** Die Zielform quantifiziert über alle `Parameters`. Das
    Sammeldossier begründet die Aussage für jeden Parametervektor mit `0 < λ < m²`,
    `b, G, ℓ > 0` (§8.3 gibt explizit `Q0 = ℓ/(48√3·G·m)` an). Eine formale Prüfung für
    „alle p" existiert nicht; der Status CONDITIONAL trägt das.

## 4. Was in Lean bereits bewiesen ist

Aus den Typlisten (`/home/error/.local/share/ssz-abdeckung/2026-12-10/lean/typen/SSZ-GM.txt`,
vollständige Namen und Typen abgeschrieben; alle mit Axiombasis `propext, Classical.choice, Quot.sound`):

**Direkt variationslogisch (Bausteine der Konklusion):**

- `SSZPaper.infimum_witness_unique : ∀ {X} (E : X → ℝ) (e d : ℝ), InfimumWitness E e → InfimumWitness E d → e = d`
  – Fixiert den eindeutigen Nichtleerwert des `∀ e`-Quantors. (V01 nutzt ihn.)
- `SSZPaper.minimizer_attains_infimum : ∀ {X} (E : X → ℝ) (e : ℝ) (x : X), InfimumWitness E e → GlobalMinimum E x → E x = e`
- `SSZPaper.minimizing_sequence_from_witness : ∀ {X} (E : X → ℝ) (e : ℝ), InfimumWitness E e → ∃ seq, MinimizingSequence E e seq`
  – Gegenrichtung des Ziels: Minimierungsfolgen existieren immer; das Ziel muss über
  *jede* von ihnen sprechen.
- `SSZPaper.Analytic.quartic_existence_from_compactness : ∀ (p : Parameters),
  QuarticPositiveInfimumTarget p → (∀ Q > 0, ∃ u, quarticFunctional p Q u < p.m * Q) →
  QuarticCompactnessTarget p → QuarticSmallChargeTarget p`
  – T08 ist als Hypothese einer Brücke formal verdrahtet; das Tor scheitert trotzdem an
  Zeile 20, weil `quartic_compactness_closed` nirgends existiert.

**Energiebünde auf dem quartischen Bereich (alle nutzbar, keines genügt):**

- `SSZPaper.Analytic.gravity_energy_strict_positive` – Striktheit des gravitativen Teils.
- `SSZPaper.Analytic.matterT_nonnegative`, `weightedV_nonnegative`, `W2_nonnegative`,
  `W4_nonnegative`, `fieldGradient_nonnegative` – Nichtnegativität aller Terme
  (in V01 zur strikten Positivität des Gesamtfunktionals zusammengebaut).
- `SSZPaper.Analytic.quartic_functional_gap : … (hL : LowEnergyLapse p Q E0) (u : QuarticDomain p),
  min E0 (mstar p*Q/4) ≤ quarticFunctional p Q u` und
  `quartic_functional_positive_bound : … (hL : LowEnergyLapse p Q E0) → ∃ a > 0, ∀ u, a ≤ quarticFunctional p Q u`
  – Untere Energiebünde, **sobald** `LowEnergyLapse` (die Morrey-artige Inputaussage,
  `SSZEnergyBridges.lean:201–203`) geliefert wird.
- `SSZPaper.Analytic.morrey_cube_yields_lapse : … (hM : MorreyCubeBound p Q C) → LowEnergyLapse p Q (1/(8*C))`
  und `quartic_positive_infimum_from_morrey` – die komplette Reduktion von T06 auf die
  Würfelabschätzung `MorreyCubeBound` (`SSZEnergyBridges.lean:357–359`). Analog existiert
  `two_sided_lapse_from_morrey` für `TwoSidedMorreyCubeBound` (`SSZClosureLogic.lean:157–159`)
  mit der beidseitigen Lapse-Schranke `1/4 ≤ e^y ≤ 9/4` bei kleiner Energie – genau die
  Eingabe, aus der der Sammeldossier-Weg (§8.3) die Normbünde für das Kompaktheitsargument
  zieht. **Die Würfelabschätzung selbst ist in Lean nur als Definition (Proposition),
  nicht als Satz vorhanden.**
- `SSZPaper.Analytic.quartic_infimum_le_flat` und `flatToQuartic_energy` – Infimumsvergleich
  mit dem flachen Modell über das Vakuumprofil.
- `SSZPaper.Analytic.minimizing_sequence_from_witness` (oben), `capped_infimum_lower`,
  `flat_infimum_lower` – Infimumzeugen aus reeller Vollständigkeit bei Nichtleerheit.

**Plateauseite (Grenze des Gültigkeitsfensters):**

- `SSZPaper.Plateau.concrete_plateau_no_minimum` – s. Abschnitt 3, Punkt 5.
- `SSZPaper.Plateau.concrete_energy_identity`, `J4`, `H4` – Energiezerlegung
  `E = s/(4J) + H` mit `s = Q²`, Grundlage der Plateauargumente.

**Abdeckungsbilanz:** Die gesamte *Infimums-/Schranken-*Seite des Ziels ist auf die beiden
unbewiesenen Würfelabschätzungen (`MorreyCubeBound`, `TwoSidedMorreyCubeBound`) reduziert;
die gesamte *Folgen-/Konvergenz-*Seite – die drei Distanzintegrale, `FieldUniformConvergence`,
`StrictMono`-Teilfolgen, der Übergang Konvergenz → `GlobalMinimum` – ist vor diesen Versuchen
**überhaupt nicht formalisiert** (grep-Befund, Abschnitt 0). Vorhandene Sätze decken damit
lediglich den Rahmen ab, in dem die Lücke liegt; keine Teilformel der Konklusion war vorher
bewiesen.

## 5. Die Lücke

Die fehlenden Aussagen, als präzise formulierte **Vorschläge** (Lean-Syntax; sämtlich
*unbewiesen* – keine davon existiert in den Typlisten, und keine wurde von mir bewiesen;
sie sind Anforderungsprofile, keine Ergebnisse):

1. **Schwelle (kleine-Ladungs-Fenster)** – erfordert die beidseitige Würfelabschätzung:
```lean
/-- VORSCHLAG, UNBEWIESEN. -/
theorem t08_window (p : Parameters) :
    ∃ Q0 > 0, ∀ Q, 0 < Q → Q < Q0 → ∃ e, InfimumWitness (quarticFunctional p Q) e ∧ e < p.m*Q
```
   (Sammeldossier §8.3: `Q0 = ℓ/(48√3 G m)` aus `E* = 1/(8C₊)`; benötigt strikte Bindung
   §2.2 als weitere offene Eingabe.)
2. **Beidseitige Würfelabschätzung (der harte Kern):**
```lean
/-- VORSCHLAG, UNBEWIESEN. Analog zu TwoSidedMorreyCubeBound (existiert als Prop). -/
theorem two_sided_morrey_cube_bound (p : Parameters) (Q : ℝ) :
    ∃ C > 0, ∀ u : QuarticDomain p, ∀ᵐ x ∂volume,
      |min 1 (Real.exp (u.1.2.y x/2) - 1)|^3 ≤ C * quarticFunctional p Q u
```
   Kernanalysis: radiale Hölder-Interpolation mit getrennten Exponenten 4/4/3 (innen) und
   2/2 (außen), konstante `6√3 G/ℓ` (Sammeldossier §8.3, dort als `C₊` mit
   `E* = 1/(8C₊)`; die Formel (M) aus §8.1 trägt die reine Konstante `6√3/π`); Erweiterung von
   `C_c^∞` auf den Profilraum über Abschneiden + Glätten mit den Fehlern aus §5.2.
3. **Energiebund der Minimierungsfolgen:** aus `e ≤ e(Q) ≤ mQ < E*` folgt schließlich
   `quarticFunctional p Q (seq n) ≤ E*`, also (per Würfelabschätzung) ein
   beidseitiger Lapse-Bund `1/4 ≤ e^{y_n} ≤ 9/4` a.e., daraus L⁶-/L⁴-Gradientenbünde
   für `y_n` und Normbünde für `f_n` (§4 des Sammeldossiers).
4. **Vanishing-Ausschluss** (§5.1): Würfel-Interpolation
   `∫|f_n|^{10/3} ≤ C·(sup_a ∫_{B_2(a)}|f_n|²)^{2/3}·‖f_n‖_{H¹}²` und Interpolation
   gegen L⁶; formal schwer wegen der Würfelüberdeckung mit beschränkter Überlappung.
5. **Dichotomy-Ausschluss** (§5.3): annularer Schnitt, exakte Ladungsaufteilung
   `Q²/(4(Jⁱ+Jᵒ)) = q²/(4Jⁱ) + r²/(4Jᵒ)`, Widerspruch zur strikten Subadditivität des
   Infimums (`strict_subadditivity_excludes_split` ist als Ordnungslemma vorhanden, die
   analytische Aufteilung nicht).
6. **Energiegrenzwert entlang der Teilfolge** (§6): schwache Kompaktheit in L²/L⁶,
   schwache unterhalbstetige Gradiententerme, Kettenregel `v = e^{y/2}−1` für W₄,
   dann `E(seq (index n)) → E(u)`. Mit **V03** (`global_minimum_of_energy_limit`) ist
   formalisiert, dass genau diese Konvergenz die `GlobalMinimum`-Konjunktiv liefert;
   sie selbst ist die offene Analysis.
7. **Starke Gradientenkompaktheit** (§6): uniforme Konvexität von L² und L⁴ (Clarkson),
   Zerlegung `∇y_n − ∇y = 2e^{−y_n/2}(∇v_n−∇v) + 2(e^{−y_n/2}−e^{−y/2})∇v` und
   dominierte Konvergenz → `Tendsto` der drei Distanzintegrale. Mit **V02** ist die
   Summenform zerlegt; die einzelne Kontrolle fehlt.
8. **Uniforme Feldkonvergenz** (§6, letzter Schritt): Interpolationssatz (M) angewandt auf
   `y_n − y` mit den starken Gradientenkonvergenzen → `FieldUniformConvergence`.
   Mit **V04** steht die Teilfolgen-Stabilität bereit; der Interpolationsschluss fehlt.
9. **Verschiebungsinvarianz der Zulässigkeit** (Standardwerkzeug, nicht Teil der Aussage):
   **V05/V06** liefern Integralinvarianz aller fünf Energiebausteine sowie
   `MemLp`-Erhalt für q = 2 und q = 6. Der schwache Gradient unter Translation
   (Kettenregel mit der substituierten Testfunktion) und der Aufbau
   verschobener `RealProfile`/`SegmentProfile`-Objekte sind **bereits
   bewiesen** — in `T05Verschiebung.lean`, dem Beweisversuch V2 des
   T05-Dossiers (ENDE 0, Standardaxiome): `weakGradient_shift` (ab Zeile 41),
   `shiftSegment`/`shiftMatter` (Zeilen 78/86, mit `MemLp`-Zertifikaten) und
   `capAdmissible_shift` (Zeile 142). **Offen bleibt nur die
   QuarticAdmissible-Invarianz als Gesamtaussage** (Zusammensetzen aus
   `capAdmissible_shift` und den V05/V06-Bausteinen).

**Warum das schwer ist:** konzentrierte Kompaktheit (Vanishing + Dichotomy) auf
`ℝ³` mit unbeschränktem Maß, ein Interpolationssatz mit ausgerechneter Konstante,
Uniformkonvexitätsschlüsse in zwei verschiedenen Exponenten (L² und L⁴) und eine
Vertreter-empfindliche wesentliche-Supremum-Konvergenz. Kein Schritt ist eine
Ordnungsrechnung; jeder braucht echte Maß- und Integrationsmaschinerie in Lean.

## 6. Beweisversuche

Alle Dateien unter
`/home/error/Dokumente/beweise/forschung/abdeckung/dossiers/beweisversuche/T08/`;
Übersetzen mit `bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T08 <Modul>`;
Kompilierung mit `-DwarningAsError=true` (Ende 0 = ohne Warnungen, insbesondere ohne
`sorry`, ohne Linterverstöße). Axiombasen jeweils aus `#print axioms` im Compile-Log.

| Versuch | Datei (SHA-256, Ende) | Aussagen (Auswahl) | Ergebnis | Kategorie |
|---|---|---|---|---|
| V01 | `V01_Grundlagen.lean` `6bfb51ae…bef473119`, **ENDE 0** | `minimizing_sequence_value_unique`, `minimizing_sequence_subsequence`, `minimizing_sequence_eventually_close`, `quartic_functional_nonnegative`, `quartic_functional_strict_positive`, `infimum_nonneg_of_strictly_positive`, `minimizing_value_nonneg`, `quartic_domain_nonempty_of_flat` | 9 Sätze übersetzt; steuert die Nichtleer-Analyse des `∀ e`-Quantors bei (Abschnitt 3, Punkte 1–2) | **(a)** neu (keine der Aussagen in den Typlisten) |
| V02 | `V02_Summenzerlegung.lean` `529f6253…7b7cef`, **ENDE 0** | `sum_three_tendsto_zero_iff`, `matterDistanceSq_nonneg`, `fieldDistanceSq_nonneg`, `fieldDistanceFourth_nonneg`, `target_distance_decomposition` | Die Summen-Konjunktiv des Ziels ist für nichtnegative Folgen zur getrennten Konvergenz äquivalent; die drei Distanzintegrale sind ohne Integrabilitätsvoraussetzung nichtnegativ – erster überhaupt übersetzter Satz über diese Integrale | **(a)** neu |
| V03 | `V03_Energiegrenzwert.lean` `650748d9…b62168b96e64`, **ENDE 0** | `global_minimum_of_energy_limit` (Hilfslemma: Energiekonvergenz entlang der Teilfolge ⇒ `GlobalMinimum`), `t08_conclusion_of_inputs` (Hilfslemma), `t08_conclusion_from_minimizer` (Hilfslemma) | Der Konvergenz-übergang ist vollständig formal; die Eingabe (Energiekonvergenz) ist als Voraussetzung offen markiert | **(a)** für die Beweisführung; die tragenden Aussagen sind **Hilfslemmata mit Zusatzvoraussetzungen** (so benannt im Dateikopf) |
| V04 | `V04_Feldkonvergenz.lean` `e02b4d7a…2598`, **ENDE 0** | `strict_mono_id_le`, `fieldUniformConvergence_subsequence`, `fieldUniformConvergence_id`, `fieldUniformConvergence_le_eps` | `FieldUniformConvergence` vererbt sich auf genau die Teilfolgengestalt, die die Zielkonklusion fordert | **(a)** neu |
| V05 | `V05_Verschiebung.lean` `08e429dd…05760`, **ENDE 0** | `integral_shift_eq`, `integrable_shift`, `weightedNorm_shift`, `weightedV_shift`, `matterGradientSq_shift`, `fieldGradientSq_shift`, `fieldGradientFourth_shift`, `W2_shift_integrand`, `W4_shift_integrand` | Alle fünf Integralbausteine des quartischen Funktionals sind translationsinvariant (über `integral_add_right_eq_self`) | **(a)** neu |
| V06 | `V06_MemLpShift.lean` `7144275391…7287e63`, **ENDE 0** | `eventually_add_right`, `ae_shift_eq`, `measurable_enorm_pow`, `eLpNormShift`, `memLp_shift` (endliches q), `memLp2_shift`, `memLp6_shift` | `MemLp f q volume → MemLp (fun x => f (x+a)) q volume` für `q ≠ ∞` – vollständig aus Mathlib-Bausteinen aufgebaut (`AEStronglyMeasurable.comp_measurePreserving`, Explizitform `eLpNorm'`, `lintegral_map`, `eventually_add_right_iff`); Mathlib 4.35 hatte dafür keine fertige Instanz | **(a)** neu (echter neuer Formalisierungsinhalt über Mathlib hinaus) |
| — | `Kontrolle.lean` `7134fb53…23`, ENDE 1 | API-Sonden (`#check`/`exact?`), kein Beweis | zählt gemäß Kurzanleitung nicht; ENDE 1 ist erwartbar (Sonden auf nicht existierende Namen) | zählt nicht |

**Nicht unternommen** (und daher kein Versuch im obigen Sinne): die Würfelabschätzung
selbst (Nummer 2 in Abschnitt 5) sowie der komplette Konzentrierungs-Teil (Nummern
3–8). Das sind Größenordnungen von mehreren hundert bis tausend Lean-Zeilen pro Punkt;
ich habe sie eingehend analysiert (Abschnitt 5), aber nicht angefasst. Es gibt in diesem
Dossier **keinen** Versuch, das Ziel oder eine der acht Konklusions-Konjunktiven als
Ganzes zu beweisen.

**Zwischenstände:** Ein earlier V02-Entwurf enthielt einen `sorry` und wurde vor der
Kompilierung vollständig ersetzt; die abgelegte Fassung ist nicht Teil der Versuche.
Kompilierfehlerbilder (Reihenfolge der `le_trans`-Argumente, implizite Binder von
`StrictMono`, `Eventually.trans` existiert nicht, Blockkommentar-Falle durch die
Zeichenfolge `-/` in `L²-/L⁴`, kombinierende Diakritika wie `f̃` sind keine gültigen
Lean-Bezeichner, `if_pos/if_neg` sind in Lean 4.35 deprecatet zugunsten
`ite_eq_left/ite_eq_right`) sind in den `.compile.log`-Dateien dokumentiert.

## 7. Mathematische Einschätzung

Nach heutigem Stand der Analysis gilt das Ziel als **wahr im intendierten Sobolev-Rahmen**
– aber bedingt: die Begründung des Sammeldossiers (V3, §4–6 und §8.3) ist die klassische
Konzentrierte-Kompaktheits-Argumentation für ladungsgekoppelte Feldmodelle auf `ℝ³`,
abgesichert durch

- einen expliziten Interpolationssatz vom Morrey-Typ mit ausgerechneter Konstante
  (`‖v‖∞³ ≤ C‖∇v‖₂‖∇v‖₄²`, Formel (M) in §8.1) – der eigentliche Analysekern;
- Sobolev-Einbettung `H¹ ↪ L⁶` und lokale Rellich-Kompaktheit für den Vanishing-Teil;
- exakte Ladungsaufteilung plus strikte Subadditivität des Infimums für den
  Dichotomy-Teil;
- uniforme Konvexität von L² und L⁴ (Clarkson-Ungleichungen) für den Übergang von
  schwacher zu starker Gradientenkonvergenz;
- erneut (M), angewandt auf Felder-Differenzen, für die wesentliche Supremum-Konvergenz
  des Feldes.

Literaturklasse (ohne Titelerfindung): die Standardliteratur zu konzentrierter
Kompaktheit bei Variationsproblemen mit Ladungs- bzw. Massenbeschränkung (Lions-Schule),
Lehrbuchdarstellungen der Sobolev-Räume und ihrer Kompaktheitssätze sowie Monographien
zu elliptischen Variationsproblemen mit nicht-quadratischer Oberenergie (hier: quartischer
Gradiententerm, De Giorgi-Typ-Methoden entbehrlich, da direkte Variationsrechnung).

Realistisch fehlen, geordnet nach Aufwand: (i) die Würfelabschätzung mit Approximation
(des Sammeldossiers §8.1) – ein großes, in sich geschlossenes Projekt; (ii) der
Vanishing-Block mit Würfelüberdeckung; (iii) der annulare Schnitt mit exakter
Ladungsaufteilung; (iv) die Uniformkonvexitätsschlüsse inklusive Kettenregel
`e^{y/2}−1`; (v) der Interpolationschluss zur Feldkonvergenz; (vi) die
QuarticAdmissible-Invarianz unter Translation als Gesamtaussage — der schwache
Gradient unter Translation und verschobene Profilobjekte stehen bereits in
`T05Verschiebung.lean` des T05-Dossiers (`weakGradient_shift`,
`shiftSegment`/`shiftMatter`, `capAdmissible_shift`); (vii) konstruierte nichttriviale
Testprofile (Nichtleerheit). Sechs bis acht Lemmafamilien mit jeweils starkem
Maßtheorie-Anteil – grob geschätzt mehrere Tausend Lean-Zeilen. Kurzfristig
schließbar sind dagegen die Verdrahtungsstücke: mit V03 + V02 + V04 genügt für den
Schlussblock des Ziels genau die Konklusions-Eingabe „Energiekonvergenz entlang der
Teilfolge + Distanzkonvergenz + uniforme Feldkonvergenz".

Verträglichkeit mit T09: das Fenster `0 < Q < Q0` ist nötig, denn oberhalb des Plateaus
ist nach `concrete_plateau_no_minimum` kein Minimierer vorhanden – T08 und T09 sind
also nicht nur verträglich, sondern bedingen einander inhaltlich.

## 8. Belege

Befehle (jeweils im Verzeichnis `/home/error`):

```
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T08 V01_Grundlagen   # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T08 V02_Summenzerlegung  # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T08 V03_Energiegrenzwert # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T08 V04_Feldkonvergenz   # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T08 V05_Verschiebung     # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T08 V06_MemLpShift       # ENDE 0
```

SHA-256 der Beweisversuche (volle Werte):

| Datei | SHA-256 |
|---|---|
| `beweisversuche/T08/V01_Grundlagen.lean` | `6bfb51ae8e548a70b153501b1df0ef473f2369bdf5f815e76acf260bef473119` |
| `beweisversuche/T08/V02_Summenzerlegung.lean` | `529f6253ad5a9ead2f9c59a2643b8e7159d2f394f4ed406379aea4aabc7b7cef` |
| `beweisversuche/T08/V03_Energiegrenzwert.lean` | `650748d9387aca03753c1d8bbcd5d58d132421b48bc0d9f06edba62168b96e64` |
| `beweisversuche/T08/V04_Feldkonvergenz.lean` | `e02b4d7afeea7071b5abbe11c80c9512d44a767ad3b56a7858b857ac8aed2598` |
| `beweisversuche/T08/V05_Verschiebung.lean` | `08e429dd09e985c26105be661c900882d75d316f2de99b41b6bb70ea68605760` |
| `beweisversuche/T08/V06_MemLpShift.lean` | `7144275391dbef938c6b6ece6ff1db64bc9b2821aa528de197206a23f7287e63` |
| `beweisversuche/T08/Kontrolle.lean` (zählt nicht) | `7134fb531cb5636fb947cb85b70148a3069d47edbf3367fb2d427c90236d3523` |

Protokoll-Endecodes: siehe Tabelle in Abschnitt 6; jedes `*.compile.log` endet mit
`ENDE <Code>` (V01–V06: `ENDE 0`; Kontrolle: `ENDE 1` wegen der Namenssonden).
Axiombasen aller bewiesenen Sätze in V01–V06 (37 öffentliche plus ein privates
Hilfslemma `squeeze_zero` in V02): `propext, Classical.choice, Quot.sound`
(kein `sorryAx`, kein zusätzliches Axiom) – nachlesbar in den `.compile.log`-Dateien.

Tor-Kontrolle: `SSZExactClosureGate.lean` (SHA-256
`eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a`) scheitert in
Zeile 20 mit `unknown identifier 'quartic_compactness_closed'`
(`/home/error/.local/share/lean-pruefung/scratch/replay-voll-8/logs/SSZ-GM__SSZExactClosureGate.compile.log`,
Zeilen 8 und 16 des Logs). Damit ist der Gesamtstand unverändert: **0 von 9 Zielen geschlossen.**

---

## 9. Nachtrag der Koordination nach der Gegenprüfung

Die Gegenprüfung (`gegenpruefung/T08.md`, Urteil FEHLERHAFT, 6 Beanstandungen)
wurde am 11. Dezember 2026 Eintrag für Eintrag am Quelltext, an den Protokollen
und am Sammeldossier nachgeprüft; alle sechs trafen zu. Keine Änderung an den
drei Statusachsen, am Zähler „0 von 9 Zielen geschlossen" oder an der
Bewertung der Beweisversuche. Es wurde keine `.lean`-Datei geändert.

| Nr. | Was stand | Was steht jetzt | Beleg |
|---|---|---|---|
| 1 | Abschnitt 6-Tabelle und Abschnitt 8: V02-Hash `50bc2f42…39eb8aad` | `529f6253…7b7cef` (voll: `529f6253ad5a9ead2f9c59a2643b8e7159d2f394f4ed406379aea4aabc7b7cef`); V02 gemäß Nacharbeitsauftrag in zwei Durchgängen neu übersetzt — alle sieben Protokolle tragen jetzt `QUELLE` = aktueller Datei-Hash, V01–V06 je fünf `MITMODUL`-Zeilen mit aktuellen Hashes, Kontrolle sechs; Endecodes unverändert (V01–V06 ENDE 0, Kontrolle ENDE 1) | `sha256sum beweisversuche/T08/V02_Summenzerlegung.lean`; `V02_Summenzerlegung.compile.log` (QUELLE-Zeile); Bauausgabe `dossier-korrektur/dossier-bau/T08/` |
| 2 | Kopf §0: „LEAN_OK für die neun Hilfssätze der Versuche V01–V06" | „LEAN_OK für die 37 öffentlichen Hilfssätze der Versuche V01–V06 nebst dem privaten Hilfslemma `squeeze_zero` in V02" | Zählung am Quelltext: V01 9, V02 5+1 privat, V03 3, V04 4, V05 9, V06 7 — Summe 37+1; Axiomzeilen in den `.compile.log`-Dateien |
| 3 | Abschnitt 5 Punkt 9 und Abschnitt 7 (vi): schwacher Gradient unter Translation und verschobene Profilobjekte als offen erklärt | beide als bereits bewiesen ausgewiesen (`T05Verschiebung.lean` des T05-Dossiers, ENDE 0: `weakGradient_shift` ab Zeile 41, `shiftSegment`/`shiftMatter` Zeilen 78/86, `capAdmissible_shift` Zeile 142); offen bleibt nur die QuarticAdmissible-Invarianz als Gesamtaussage | `beweisversuche/T05/T05Verschiebung.lean` und `T05Verschiebung.compile.log` (ENDE 0) |
| 4 | Abschnitt 5 Punkt 3: „aus `e ≤ e(Q) ≤ m*Q < E*` folgt …" | „aus `e ≤ e(Q) ≤ mQ < E*` folgt …" (strikte Bindung gegen `mQ`, wie das Sammeldossier §8.3) | Sammeldossier `ACHT_HAUPTVERPFLICHTUNGEN_BEWEISDOSSIER.md` §8.3 (Zeilen 611–622) |
| 5 | Abschnitt 5 Punkt 2: Konstante `6√3 G/ℓ` mit Quelle „Sammeldossier §8.1, Formel (M)" | Quelle berichtigt: `6√3 G/ℓ` ist §8.3s `C₊` (`E* = 1/(8C₊)`); Formel (M) aus §8.1 trägt die reine Konstante `6√3/π` | Sammeldossier Zeile 552 (`6\sqrt3/\pi`, Formel (M)) und Zeile 611 (`C_+=6\sqrt3 G/\ell`) |
| 6 | Abschnitt 2.1: `potential_lower` mit „SSZPotential.lean:15–27" | „SSZPotential.lean:16–23" (`potential_upper` 25–37 unverändert) | SSZPotential.lean, Zeilen 16–23 (`theorem potential_lower`) |
