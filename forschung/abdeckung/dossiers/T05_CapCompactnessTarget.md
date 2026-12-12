# Einzeldossier T05 — CapCompactnessTarget

Stand: 10. Dezember 2026 (Europe/Berlin). Bearbeiter: `error`. Sprache: Deutsch.

---

## 0. Kopf

| Feld | Wert |
|---|---|
| Ziel-ID | T05 |
| Vollständiger Lean-Name | `SSZPaper.Analytic.CapCompactnessTarget` |
| Definition | `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`, Zeilen 206–214 |
| SHA-256 der Zieldatei | `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` |
| Torzeile | `SSZExactClosureGate.lean`, Zeile 17: `#check (cap_compactness_closed : ∀ p : Parameters, CapCompactnessTarget p)` |
| Hilfsdefinitionen im Ziel | `matterDistanceSq` (Zeile 175), `fieldDistanceSq` (Zeile 180), `MinimizingSequence` (Zeile 193) |
| Status mathematisch | **CONDITIONAL** — der Standardweg (Konzentrations-Kompaktheit) führt nach heutiger Analysis zum Ziel, aber unter zwei analytischen Eingaben (strikte Bindung, Nichtleere der Cap-Domäne), die im Sammeldossier skizziert, dort selbst nicht in allen Schritten ausgeschrieben und im Lean-Korpus nicht vorhanden sind. |
| Status formal | **NOT_FORMALIZED** — die Torzeile übersetzt nicht (kein `cap_compactness_closed` im Korpus); kein Beweis des Ziels existiert in den Bauausgaben des Replays (Lauf 8). |
| Verifikation | Kein Satz des Ziels selbst ist LEAN_OK. Die drei neuen Beweisversuch-Module dieses Dossiers sind übersetzt und prüfen: `T05Basis.lean` ENDE 0, `T05Verschiebung.lean` ENDE 0, `T05Reduktion.lean` ENDE 0, jeweils mit Axiombasis `[propext, Classical.choice, Quot.sound]`. |
| Gesamtnote | 0 von 9 Zielen sind geschlossen; dieses Dossier ändert das nicht: T05 bleibt offen. Es werden neue echte Teilbeweise nachgewiesen (Abschnitt 6), aber nicht das Ziel selbst. |

---

## 1. Zielaussage

Wörtlich aus `SSZAnalyticTargets.lean`, Zeilen 206–214 (Namespace `SSZPaper.Analytic`):

```lean
def CapCompactnessTarget (p : Parameters) : Prop :=
  ∀ cap > 0, ∀ Q > 0, ∀ e : ℝ, ∀ seq : ℕ → CapDomain p cap,
    MinimizingSequence (capFunctional p cap Q) e seq →
    ∃ (u : CapDomain p cap) (index : ℕ → ℕ) (shift : ℕ → Space),
      StrictMono index ∧ SSZPaper.GlobalMinimum (capFunctional p cap Q) u ∧
      Filter.Tendsto (fun n =>
        matterDistanceSq (seq (index n)).1.1 u.1.1 (shift n) +
        fieldDistanceSq (seq (index n)).1.2 u.1.2 (shift n))
        Filter.atTop (nhds 0)
```

In mathematischer Schreibweise, alle Quantoren in Reihenfolge: Für alle
`cap > 0`, für alle Ladungen `Q > 0`, für alle `e ∈ ℝ`, für alle Folgen
`seq = ((fₙ, yₙ))ₙ` in der Kap-Domäne (jede `(fₙ, yₙ)` erfüllt
`CapAdmissible p cap fₙ yₙ`, also insbesondere `-cap ≤ yₙ ≤ 0` f.ü.) mit

* `InfimumWitness (capFunctional p cap Q) e`, d. h.
  `e ≤ E(u) ∀u` und `∀ε > 0 ∃u: E(u) < e + ε` (Exaktheit des Infimumswerts), und
* `E(seq n) → e` (`MinimizingSequence` = Exaktheit und Energiekonvergenz),

existieren eine zulässige Grenzkonfiguration `u = (f, y)` in der Cap-Domäne,
eine streng monotone Indexfolge `index` und Verschiebungen `shift n = aₙ ∈ ℝ³`
mit

1. **Minimierereigenschaft:** `E(u) ≤ E(z) ∀z ∈ CapDomain p cap`
   (`GlobalMinimum`; da `E(seq (index n)) → e`, erzwingt `E(u) ≤ e` zugleich `E(u) = e`), und
2. **starke Konvergenz modulo Translationen:**
   `∫‖fₙ(·+aₙ) − f‖² + ∫‖∇fₙ(·+aₙ) − ∇f‖² + ∫‖∇yₙ(·+aₙ) − ∇y‖² → 0` —
   genauer die in Lean niedergeschriebene Summe aus
   `matterDistanceSq (fₙ) f aₙ` (L²-Distanz der Werte beider Komponenten plus
   L²-Distanz aller sechs schwachen partiellen Ableitungen) und
   `fieldDistanceSq yₙ y aₙ` (L²-Distanz der drei Feldgradienten).

Bemerkungen zur Form: `CapDomain p cap := {u : MatterProfile × SegmentProfile //
CapAdmissible p cap u.1 u.2}` (Untertyp); `(seq (index n)).1.1` ist der
Materieanteil, `.1.2` der Segmentanteil. `Space := Fin 3 → ℝ`,
`capFunctional p cap Q u = gravityEnergy p Q u.1.1 u.1.2`.

---

## 2. Vollständige Entfaltung

Alle Definitionen bis zu den Mathlib-Objekten. Pfade relativ zu
`forschung/ssz/gesamtmanuskript/`.

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `Parameters` | `m, lam, b, G, ell : ℝ` mit `0 < m, 0 < lam, lam < m², 0 < b, 0 < G, 0 < ell` | SSZAnalyticTargets.lean:48–59 |
| `Space` | `abbrev Space := Fin 3 → ℝ` (Koordinaten-ℝ³, Produkt-Lebesgue-`volume`) | SSZAnalyticTargets.lean:16 |
| `WeakGradient f grad` | schwache Ableitung getestet gegen `ContDiff ℝ ⊤`-Testfunktionen mit kompaktem Träger | SSZAnalyticTargets.lean:20–24 |
| `RealProfile` | `f`-Komponente: Funktion + 3 Felder + `MemLp · 2 volume` ×4 + `WeakGradient` | SSZAnalyticTargets.lean:27–32 |
| `MatterProfile` | Real/Imaginärteil je `RealProfile` (komplexes H¹-Feld) | SSZAnalyticTargets.lean:35–37 |
| `SegmentProfile` | Feld `y`: `MemLp y 6 volume`, 3 Gradienten in L², `WeakGradient` | SSZAnalyticTargets.lean:41–46 |
| `mstar p` | `√(m² − lam)` > 0 | SSZAnalyticTargets.lean:61 |
| `saturatingPotential m2 lam b u` | `m2·u + (lam/b)·log(1 + b·u)` | SSZPotential.lean:10–11 |
| `potential p u` | `saturatingPotential (m²−lam) lam b u`; Schranken `(m* )²·u ≤ P(u) ≤ m²·u` für `u ≥ 0` | SSZAnalyticTargets.lean:63–64; SSZPotential.lean:16–37 |
| `density f` | `f.re.f² + f.im.f²` ≥ 0 | SSZAnalyticTargets.lean:66–67 |
| `matterGradientSq f` | `Σᵢ (f.re.grad i)² + (f.im.grad i)²` | SSZAnalyticTargets.lean:69–70 |
| `fieldGradientSq y` | `Σᵢ (y.grad i)²` | SSZAnalyticTargets.lean:72–73 |
| `normSq f` | `∫ density f` (= I) | SSZAnalyticTargets.lean:75 |
| `matterT f` | `∫ matterGradientSq f` (= T ≥ 0) | SSZAnalyticTargets.lean:76 |
| `matterV p f` | `∫ potential p ∘ density f` | SSZAnalyticTargets.lean:77–78 |
| `weightedNorm f y` | `∫ exp(−4·y)·density f` (= J ≥ I ≥ 0) | SSZAnalyticTargets.lean:80–81 |
| `weightedV p f y` | `∫ exp(−2·y)·potential p (density f)` (= V_y) | SSZAnalyticTargets.lean:82–84 |
| `W2 p y` | `(∫ fieldGradientSq y)/(8π·G)` (= W₂ ≥ 0) | SSZAnalyticTargets.lean:85–86 |
| `FlatAdmissible p f` | `0 < normSq f ∧` Integrabilität von Dichte, Gradientquadrat, Potential | SSZAnalyticTargets.lean:92–95 |
| `GravityAdmissible p f y` | `FlatAdmissible ∧ 0 < weightedNorm ∧` Integrabilität der gewichteten Integranden und von `fieldGradientSq` | SSZAnalyticTargets.lean:97–101 |
| `CapAdmissible p cap f y` | `GravityAdmissible ∧ ∀ᵐ x, −cap ≤ y.y x ≤ 0` (Kappbedingung a.e.) | SSZAnalyticTargets.lean:103–106 |
| `gravityEnergy p Q f y` | `Q²/(4·weightedNorm f y) + matterT f + weightedV p f y + W2 p y` | SSZAnalyticTargets.lean:116–118 |
| `CapDomain p cap` | Untertyp aller `CapAdmissible`-Paare | SSZAnalyticTargets.lean:127–128 |
| `capFunctional p cap Q` | `gravityEnergy` auf `CapDomain p cap` | SSZAnalyticTargets.lean:136–137 |
| `GlobalMinimum E x` | `∀ z, E x ≤ E z` | SSZVariationalLogic.lean:12–13 |
| `InfimumWitness E e` | `(∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e + eps)` | SSZVariationalLogic.lean:15–16 |
| `MinimizingSequence E e seq` | `InfimumWitness E e ∧ Tendsto (E ∘ seq) atTop (nhds e)` | SSZAnalyticTargets.lean:193–195 |
| `matterDistanceSq f g a` | `∫[(f.re.f(·+a) − g.re.f)² + (f.im.f(·+a) − g.im.f)²] + ∫Σᵢ[(f.re.grad i(·+a) − g.re.grad i)² + (f.im.grad i(·+a) − g.im.grad i)²]` | SSZAnalyticTargets.lean:175–178 |
| `fieldDistanceSq y z a` | `∫ Σᵢ (y.grad i(·+a) − z.grad i)²` (nur Gradienten, kein y-Wert!) | SSZAnalyticTargets.lean:180–181 |
| `capFunctional`-Schranke | `mstar p · e^{−cap} · Q + matterT + W2 ≤ E(u)` für alle `u ∈ CapDomain` | SSZEnergyBridges.lean:162–171 (`capped_functional_lower`) |

Nicht Teil von T05 (aber Schwesterziel T08): `fieldDistanceFourth` (Zeile 183) und
`FieldUniformConvergence` (Zeile 188–191) treten nur im
`QuarticCompactnessTarget` auf.

Zur Admissibilität im Detail: `GravityAdmissible p f y` verlangt sechs
Integrabilitätszertifikate (`density f`, `matterGradientSq f`,
`potential p ∘ density f`, `exp(−4y)·density f`, `exp(−2y)·potential ∘ density`,
`fieldGradientSq y` — sechs insgesamt, aufgeteilt auf `FlatAdmissible` und den
gravitativen Zusatz), plus `0 < weightedNorm f y`. Die Potentialschranken
`(m* )²·u ≤ P(u) ≤ m²·u` für `u ≥ 0` (bewiesen in `SSZPotential.lean`, Zeilen
16–37) liefern die Koerzivität.

---

## 3. Trivialitäts- und Wahrheitsprüfung

**Für welche `e` ist die Aussage leer?** Der Voraussetzungsquantor ist
`∀ seq, MinimizingSequence … → …`; die Aussage ist vacuously wahr, sobald keine
minimierende Folge existiert. Zwei Fälle:

* **Fall A: `CapDomain p cap` ist leer.** Dann gilt `(∀ x, e ≤ E x)` leer wahr,
  aber `(∃ x, E x < e + eps)` falsch für jedes `e`; `InfimumWitness E e` ist
  für kein `e` erfüllt, also gibt es zu keinem `e` eine minimierende Folge,
  und T05 ist für **jedes** `e : ℝ` vacuously wahr. Ob die Cap-Domäne
  nichtleer ist, ist im Lean-Korpus **offen**: `Nonempty (CapDomain p cap)`
  kommt nur als Hypothese vor (`SSZEnergyBridges.lean:257`,
  `SSZClosureLogic.lean:188`) und wird nirgends entladen. Die expliziten
  Testprofile `h0(x) = (1−r²)₊²`, `ζ` aus Sammeldossier §1 existieren nicht im
  Lean-Korpus; der einzige konstruierte `SegmentProfile`-Wert ist `vacuum`
  (SSZEnergyBridges.lean:276), und `vacuum` allein liefert keine
  `MatterProfile`-Komponente mit `0 < normSq`.
* **Fall B: `CapDomain p cap` ist nichtleer.** Dann ist
  `E = capFunctional p cap Q` nach unten beschränkt
  (`capped_functional_lower`: `E ≥ mstar·e^{−cap}·Q`), das reelle Infimum
  existiert (`infimum_witness_from_lower_bound`, Vollständigkeit von ℝ), und
  nach `infimum_witness_unique` gibt es **genau ein** `e` — den
  Infimumswert `e_cap(Q)` — mit `InfimumWitness E e`. Für jedes `e ≠ e_cap(Q)`
  existiert keine minimierende Folge (`MinimizingSequence` erzwingt
  `InfimumWitness E e` per Definition), T05 ist vacuously wahr. Für
  `e = e_cap(Q)` existieren minimierende Folgen
  (`minimizing_sequence_from_witness`) — **genau dort ist T05 nicht-vakuum**,
  und dort enthält es den vollen Inhalt: Minimiererexistenz plus starke
  Konvergenz modulo Translationen für jede minimierende Folge.

**Kleinste Ladungen.** Es gibt keinen Ladungsbereich, in dem das Ziel leer
wird: `Q > 0` ist frei quantifiziert, und die untere Schranke
`mstar p·e^{−cap}·Q` ist positiv für jedes `Q > 0`; am Infimumwert gilt
`e_cap(Q) ≥ mstar p·e^{−cap}·Q > 0` (positiv, falls Fall B). Insbesondere wird
T05 im Gegensatz zu `QuarticSmallChargeTarget` nicht auf ein
`∃ Q0 > 0`-Intervall beschränkt.

**Die Kappbedingung unter Verschiebungen.** Die Folgenglieder liegen von
vornherein in der Domäne; entscheidend ist das **Limit** `u`. Verschiebung um
`a` erhält die a.e.-Schranke `-cap ≤ y ≤ 0` — das ist jetzt ein
übersetzter Satz dieses Dossiers (`T05Verschiebung.capBound_shift`,
Abschnitt 6). Inhaltlich: die Schranke ist verschiebungsinvariant und
abgeschlossen, wird also vom a.e.-Limes erhalten. Zusätzlich ist
`CapAdmissible` unter gemeinsamer Verschiebung ganz invariant
(`capAdmissible_shift`), und die Energie ist verschiebungsinvariant
(`gravityEnergy_shift`) — deshalb sind Translationen die einzige
Entartungsrichtung, gegen die das Ziel die Konvergenz moduliert.

**Ist die Aussage für jedes `e : ℝ` richtig?** Ja — im Fall B vacuously für
alle `e ≠ e_cap(Q)`, im Fall A vacuously für alle `e`; der echte Gehalt liegt
am eindeutigen Infimumwert. Quantorenschief: `e` wird **vor** der Folge
quantifiziert, aber `InfimumWitness E e` im Voraussetzungsteil bindet `e`
eindeutig — die Formulierung ist also so stark wie die schwächere Variante
„für den Infimumswert e_cap(Q)“; kein Trivialitätsproblem.

**`StrictMono index` ist eine freie Konjunktion.** Für `index := id` gilt
`StrictMono id`; das Ziel verlangt nur Existenz irgendeines streng monotonen
Indexvektors. Die Subsequenz-Bildung schränkt den Gehalt nicht ein; die echte
Last liegt in der Existenz von `u` und `shift`.

**Beobachtungen zur Stärke/Schiefe der Formulierung.**

1. `fieldDistanceSq` kontrolliert **nur die Gradienten** von `y`, nicht `y`
   selbst. T05 fordert keine Wertekonvergenz des Feldes (anders als T08, das
   zusätzlich `FieldUniformConvergence` verlangt). Im Cap-Modell ist das
   unschädlich (dort ist `e^y ∈ [e^{−cap}, 1]` beschränkt), aber es zeigt:
   die Aussage ist schwächer als volle Feldkonvergenz; als Schwäche des
   Ziels, nicht als Überstrenge.
2. T05 impliziert den Minimiererexistenzteil von T03: bewiesen als
   `T05Basis.cap_minimum_from_compactness` (Abschnitt 6). Mit der
   Bindungs-Testprofil-Aussage aus Sammeldossier §2.2 und der Domänen-Nichtleere
   §1 ergibt das `cap_existence_from_compactness` die ganze T03. Umgekehrt
   gilt nicht T03 ⇒ T05; die Konvergenz der Folgen ist der harte Kern.
3. Wäre die Dichotomie nicht ausgeschlossen (Teilmasse driftet davon), wäre
   die Aussage **falsch**, nicht nur unbewiesen: der Tendsto-Teil würde
   scheitern, während `GlobalMinimum` noch rettbar wäre. Die Wahrheit des
   Ziels hängt also wesentlich an der strikten Subadditivität
   `e_cap(Q) < e_cap(q) + e_cap(Q−q)` (Sammeldossier §§4–5.3), die aus der
   strikten Bindung je Ladung (§2.2) folgt — beides analytisch skizziert,
   nicht Lean-verifiziert.
4. ℚ/ℝ: alle numerischen Quantoren laufen über ℝ (`e : ℝ`, `cap Q : ℝ`); kein
   ℚ/ℝ-Problem. `e = 0` ist kein Sonderfall: `E > 0` überall
   (`capped_functional_positive`), also `e_cap(Q) > 0` im Fall B und T05 bei
   `e = 0` vacuously wahr.
5. Die Definition `MinimizingSequence` verlangt `Tendsto (E ∘ seq) (nhds e)`
   — reellwertige Energiekonvergenz; sie folgt nicht aus `InfimumWitness`
   allein, aber existiert für den wahren Infimumswert
   (`minimizing_sequence_from_witness`). Die Zielvoraussetzung ist also
   nicht leer, sobald die Domäne nichtleer ist.

**Fazit der Wahrheitsprüfung:** kein Parameterwert macht T05 falsch oder
leer-unter-Falschbehauptung; die Aussage ist exakt so konstruiert, dass ihr
nicht-vakuumer Kern der Konzentrations-Kompaktheitssatz des Cap-Modells ist.
Alle Vorbehauptungen des Sammeldossiers zu T05 (Abschnitte 4–6) sind mit dem
Lean-Quelltext verträglich; nichts davon ist über das bereits Formalisierte
hinaus verifiziert.

---

## 4. Was in Lean bereits bewiesen ist

Quelle: Typlisten `SSZ-GM.txt` und `SSZ-Core.txt` (vollständige Namen
abgeschrieben; mit `Compact`, `Cap`, `Split`, `Vanish`, `Dichotomy`, `Field`,
`Distance`, `Shift`, `Minim`, `Tendsto` durchsucht — Treffer in den unten
genannten Ordnungstheorie- und Brücken-Sätzen sowie in den drei skalaren
Hilfslemmata `SSZPaper.cap_energy_lower` (SSZ-GM.txt:1903),
`SSZPaper.cap_energy_positive` (:1907) und `SSZPaper.cap_scaling_energy`
(:1912), die für T05 nicht tragend sind; **kein** Korpus-Satz erwähnt
`matterDistanceSq` oder `fieldDistanceSq`, und `Vanish`, `Dichotomy`, `Split`,
`Rellich` treten in keiner Typliste auf).

Ordnungstheoretische Basis (alle `[Axiome: propext, Classical.choice, Quot.sound]`):

| Satz | Typ (gekürzt wo mehrzeilig) | Beitrag zu T05 |
|---|---|---|
| `SSZPaper.infimum_witness_unique` | `∀ {X} (E : X → ℝ) (e d : ℝ), InfimumWitness E e → InfimumWitness E d → e = d` | bestimmt das nicht-vakuume `e` eindeutig (Abschnitt 3, Fall B) |
| `SSZPaper.minimizing_sequence_from_witness` | `∀ {X} (E : X → ℝ) (e : ℝ), InfimumWitness E e → ∃ seq, SSZPaper.Analytic.MinimizingSequence E e seq` | minimierende Folgen existieren am wahren `e`; macht den Voraussetzungsbereich von T05 nichtleer |
| `SSZPaper.minimizer_attains_infimum` | `InfimumWitness E e → GlobalMinimum E x → E x = e` | Gegenrichtung des Minimiererschlusses |
| `SSZPaper.lower_bound_excludes_zero_infimum` | `0 < a → (∀ x, a ≤ E x) → ¬ InfimumWitness E 0` | `e_cap(Q) ≠ 0` |
| `SSZPaper.collapse_no_global_minimum` | Kollapsmuster (Infimum 0, kein Minimierer) | Gegenbild: zeigt, wovon T04/T05 sich abheben |
| `SSZPaper.conservation_stability` | abstract Lyapunov/compactness pattern mit expliziter Hypothese `hcompact` („not an axiom“) | formale Vorlage für Kompaktheitsschlüsse; `hcompact` muss analytisch geliefert werden |

Brücken am Cap-Funktional (`SSZPaper.Analytic`):

| Satz | Typ (gekürzt) | Beitrag |
|---|---|---|
| `capped_functional_lower` | `∀ p cap Q u, mstar p * exp(−cap) * Q + matterT (↑u).1 + W2 p (↑u).2 ≤ capFunctional p cap Q u` | Koerzivität unter dem Kap (AM-GM); untere Schranke des Infimums |
| `capped_functional_positive` | `0 < Q → ∀ u, 0 < capFunctional p cap Q u` | Energie strikt positiv |
| `gravity_energy_lower_of_lapse` | `GravityAdmissible p f y → 0 < d → (∀ᵐ x, d ≤ exp(y.y x)) → mstar p * d * Q + matterT f + W2 p y ≤ gravityEnergy p Q f y` | Beweismotor hinter `capped_functional_lower` (d = e^{−cap}) |
| `infimum_witness_from_lower_bound` | `Nonempty X → ∀ a, (∀ x, a ≤ E x) → ∃ e ≥ a, InfimumWitness E e` | Existenz des Infimumswerts (Vollständigkeit von ℝ) im Fall B |
| `capped_infimum_lower` | `Nonempty (CapDomain p cap) → ∃ e ≥ mstar p * exp(−cap) * Q, InfimumWitness (capFunctional p cap Q) e` | fixiert `e_cap(Q)` und seine Schranke |
| `capped_infimum_le_flat` | `0 ≤ cap → InfimumWitness (capFunctional …) eC → InfimumWitness (flatFunctional …) eF → eC ≤ eF` | Vergleich Cap/flat (Testprofileinschub) |
| `flatToCap_energy` | `capFunctional p cap Q (flatToCap p cap hc f) = flatFunctional p Q f` | Ober Schranke durch das flache Infimum |
| `cap_existence_from_compactness` | `(∀ cap > 0, Nonempty (CapDomain p cap)) → (∀ cap > 0, ∀ Q > 0, ∃ u, capFunctional p cap Q u < p.m * Q) → CapCompactnessTarget p → CappedGravityExistenceTarget p` | **T05 ⇒ T03**: die offizielle Weiterverwendung dieses Ziels |

Damit abgedeckt sind: untere Energie- und Infimumschranken, Existenz und
Eindeutigkeit des Infimumswerts bei Nichtleere der Domäne, Positivität,
Ordnungstheorie der minimizing sequences und die Brücke T05 ⇒ T03.
**Nicht abgedeckt** (die eigentliche Lücke, Abschnitt 5): jegliche Aussage
über Konvergenz von Profilfolgen — es gibt im Korpus keinen Satz über
`matterDistanceSq`, `fieldDistanceSq`, schwache Teilfolgen, Rellich-Kompaktheit,
Unterhalbstetigkeit von `weightedNorm`/`weightedV`, Vanishing, Dichotomy oder
Aufspaltung; auch die Nichtleere der Domänen und die strikte Bindung
`E < m·Q` sind nur Hypothesen.

---

## 5. Die Lücke — fehlende Aussagen als präzise formulierte Lemmata

Alle folgenden Lemmata sind **Vorschläge, unbewiesen** (weder im Korpus noch
in den Beweisversuchen; keine davon ist als axiom/sorry-Datei angelegt).
Geordnet nach Abhängigkeit; `open SSZPaper.Analytic`, `open MeasureTheory`.

**L1 — Nichtleere der Domänen (Testprofile, Sammeldossier §1).**

```lean
theorem flatDomain_nonempty (p : SSZPaper.Analytic.Parameters) :
    Nonempty (SSZPaper.Analytic.FlatDomain p)

theorem capDomain_nonempty (p : SSZPaper.Analytic.Parameters) (cap : ℝ) (hcap : 0 < cap) :
    Nonempty (SSZPaper.Analytic.CapDomain p cap)
```

Schwierigkeit: es muss ein konkretes `MatterProfile` mit `0 < normSq`
konstruiert werden (Bump `(1−r²)₊²`-artig), d. h. reelle Integrale über ℝ³,
schwache Ableitung des stückweise definierten Profils (Fubini + 1D partielle
Integration), Integrabilität in allen benötigten `L^p`. Kein
`native_decide`-Ersatz möglich; das ist ein echtes Konstruktionsprojekt.

**L2 — Vanishing-Ausschluss (Sammeldossier §5.1).**

```lean
theorem nonvanishing_of_minimizing (p : SSZPaper.Analytic.Parameters)
    (cap Q : ℝ) (hcap : 0 < cap) (hQ : 0 < Q)
    (hbind : SSZPaper.InfimumWitness (capFunctional p cap Q) e → e < p.m * Q)
    (seq : ℕ → CapDomain p cap) (e : ℝ)
    (hs : SSZPaper.Analytic.MinimizingSequence (capFunctional p cap Q) e seq) :
    ∃ (index : ℕ → ℕ) (a : ℕ → Space), StrictMono index ∧
      ∃ c > 0, ∃ R > 0, ∀ n ≥ N, R^3 ≤ ∫ x in ball 0 2,
        density ((seq (index n)).1.1 ∘ (· + a n))
```

(in präziser Form: Ausschluss von `sup_a ∫_{B_2(a)} |fₙ|² → 0` unter
beschränkter Energie; hier bewusst als Formulierungs-Vorschlag mit freiem
`N`.) Schwierigkeit: lokale Sobolev-Interpolation
`∫|fₙ|^{10/3} ≤ C·(sup Ball)²ᐟ³·H¹²` — Mathlib besitzt die
Gagliardo-Nirenberg-Sobolev-Ungleichung nur für `C¹`-Funktionen mit kompaktem
Träger (`Mathlib/Analysis/FunctionalSpaces/SobolevInequality.lean`,
`lintegral_pow_le_pow_lintegral_fderiv`); die Übertragung auf
`MemLp`-Profile mit schwachen Gradienten, die Würfelüberdeckung mit
beschränkter Überlappung und das Diagonalargument fehlen.

**L3 — Dichotomie-Ausschluss (Sammeldossier §§5.2–5.3, benötigt §§2.2, 4).**

```lean
theorem strict_subadditivity_cap (p : SSZPaper.Analytic.Parameters)
    (cap : ℝ) (hcap : 0 < cap)
    (hbind : ∀ q > 0, ∃ u : CapDomain p cap, capFunctional p cap q u < p.m * q)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r) :
    capFunctional_infimum p cap (q + r) < capFunctional_infimum p cap q
      + capFunctional_infimum p cap r
```

(nebst einer Definition des Infimumswerts `capFunctional_infimum p cap q` —
in Lean über `capped_infimum_lower` als `Classical.choice`-Auswahl oder als
`sInf` des Wertebereichs.) Schwierigkeit: Skalierungsidentität (S) auf den
konkreten Integralen (Jacobi-Faktor `L³`, Verschiebung der Testintegrale —
hier ist `T05Verschiebung.weakGradient_shift` der Vorläufer), Trägerfunktion-
Aufspaltung `(ηₙfₙ, ηₙyₙ) + ((1−ηₙ)fₙ, (1−ηₙ)yₙ)` mit annularer Ringwahl und
Exakt-Addition außerhalb des Übergangsrings, `Rₙ⁻²∫_{Aₙ}|fₙ|² → 0` und die
exakte Ladungsteilung `Q²/(4(Jᵢ+Jₒ)) = q²/(4Jᵢ) + r²/(4Jₒ)`. Das ist der
klassische Brezis-Lieb/Lions-Apparat; in Mathlib nicht vorhanden.

**L4 — Schwache Kompaktheit und Unterhalbstetigkeit (Sammeldossier §§5.2, 6).**

```lean
theorem weak_subsequence_and_lsc (p : SSZPaper.Analytic.Parameters)
    (cap Q e : ℝ) (hcap : 0 < cap) (hQ : 0 < Q)
    (seq : ℕ → CapDomain p cap)
    (hs : SSZPaper.Analytic.MinimizingSequence (capFunctional p cap Q) e seq) :
    ∃ (index : ℕ → ℕ) (a : ℕ → Space) (u : MatterProfile × SegmentProfile),
      StrictMono index ∧
      (∀ i, Filter.Tendsto (fun n =>
          ∫ x, ((seq (index n)).1.1.grad i (x + a n) * φ x)) … ) ∧
      capFunctional p cap Q u ≤ e
```

(präziser: schwache L²-Konvergenz der verschobenen Gradienten gegen
`u.1.grad` bzw. `u.2.grad`, schwache/a.e.-Konvergenz der Werte, und
`E(u) ≤ e` aus schwacher Unterhalbstetigkeit der quadratischen Terme plus
Konvergenz von `weightedNorm` und `weightedV`.) Schwierigkeit: schwache
sequenzielle Kompaktheit beschränkter Ball-Folgen in `L²(ℝ³)` — Mathlib hat
schwache Topologien, aber den sequenziellen Schluss für konkrete
`pi 3 → ℝ`-Lebesgue-Folgen nicht; die Kopplung `∫ e^{−4y}|f|²` konvergiert,
weil `fₙ` lokal-stark und die Gewichte gleichmäßig beschränkt und stetig in
`y` sind — ein dominierte-Konvergenz-Argument über eine Diagonalauswahl.

**L5 — Starke Gradientenkonvergenz (Sammeldossier §6, Abschluss von T05).**

```lean
theorem strong_gradient_convergence (…) :
    Filter.Tendsto (fun n =>
      matterDistanceSq (seq (index n)).1.1 u.1.1 (a n)
        + fieldDistanceSq (seq (index n)).1.2 u.1.2 (a n)) Filter.atTop (nhds 0)
```

Schwierigkeit: uniforme Konvexität von `L²` (Mathlib hat eine allgemeine
uniforme Konvexitäts-API; ob `L^p`-spezifisch ausgeprägt, unklar), Rademacher-
Sprecher-Fehlerschranken `‖∇(χfₙ − f)‖² → 0` auf Abschneidungsradien, und der
Schluss aus `‖∇fₙ − ∇f‖₂ + ‖fₙ − f‖₂ → 0` auf das konkrete
Distanzintegral über die verschobenen Profile — letzteres verläuft über
`T05Verschiebung`-Bausteine (Verschiebungsinvarianz der Integranden).

**Zusammensetzung.** L4 liefert `u ∈ Gr Admissible`-Grenzwert mit `E(u) ≤ e`;
die Kappbedingung des Limes folgt aus der a.e.-Abschlossenheit plus
`capBound_shift`; `T05Reduktion.cap_global_minimum_of_energy_le_infimum`
liefert daraus `GlobalMinimum`; L5 liefert den `Tendsto`-Teil mit
`shift := a ∘ index`. Die logische Reihenfolge der Lücken ist damit:
L1 → L2 → L3 → L4 → L5 → T05.

Warum das alles schwer ist: hier ist die volle Konzentrations-Kompaktheit
(Methode der Klasse „Variationsrechnung in Sobolev-Räumen, zweite Methode“)
zu formalisieren — schwache kompakte Folgen, lokale Rellich-Extraktion,
Aufspaltung und strikte Subadditivität. Keine dieser Theorembanken existiert
in Mathlib (Stichproben: keine Treffer für Rellich, Brezis-Lieb,
Konzentrations-Kompaktheit).

---

## 6. Beweisversuche

Bauumgebung: `bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T05 <Modul>`
(gegen das Replay Lauf 8, `-DwarningAsError=true`; `sorry`/Axiome/Linter-Warnungen
melden Ende ≠ 0). Ordner:
`/home/error/Dokumente/beweise/forschung/abdeckung/dossiers/beweisversuche/T05/`.

**V1 — `T05Basis.lean` — (a) neue Teilbeweise.** Ergebnis: **übersetzt, ENDE 0**.
SHA-256: `ff7e5642571f98dea720e4e5357a136c0bcd2e7bc9a0e2e9b248faa2c7dee6ed`.
Enthält sechs Sätze, alle nicht in den Typlisten:

1. `T05Basis.fieldDistanceSq_nonneg : 0 ≤ fieldDistanceSq y z a` —
   Summe von Quadraten unter dem Integral.
2. `T05Basis.matterDistanceSq_nonneg : 0 ≤ matterDistanceSq f g a`.
3. `T05Basis.capCompactnessDistance_nonneg : 0 ≤ (Summe der im Ziel-Tendsto
   auftretenden Distanzen)`.
4. `T05Basis.global_minimum_of_le_infimum : InfimumWitness E e → E x ≤ e →
   GlobalMinimum E x` — der abstrakte Minimiererschluss, der im
   Kompaktheitsbeweis am Ende aus dem Energie-Limes den Minimierer macht.
5. `T05Basis.cap_minimum_from_compactness : 0 < cap → 0 < Q →
   InfimumWitness (capFunctional p cap Q) e → CapCompactnessTarget p →
   ∃ u, GlobalMinimum (capFunctional p cap Q) u` — **T05 liefert die
   Minimiererexistenz-Klausel (K4) von T03** (über `minimizing_sequence_from_witness`).
6. `T05Basis.minimizing_sequence_determines_e : MinimizingSequence E e seq →
   MinimizingSequence E d seq' → e = d`.

Axiombasis (aus `#print axioms`, Protokoll-Zeilen im Log): für alle sechs
`[propext, Classical.choice, Quot.sound]`.

**V2 — `T05Verschiebung.lean` — (a) neue Teilbeweise.** Ergebnis:
**übersetzt, ENDE 0**.
SHA-256: `bea05455324790e2b0acadc323087932f1342c43bbc1191d62d8d7a6f78c4dc2`.
Enthält 13 Deklarationen, alle nicht in den Typlisten:

1. `shift_preserving : MeasurePreserving (fun x : Space => x + a) volume volume`.
2. `eventually_shift : (∀ᵐ u, P u) → (∀ᵐ x, P (x + a))` — a.e.-Transport
   entlang der Verschiebung (über `Measure.tendsto_ae_map` und
   `map_add_right_eq_self`).
3. `weakGradient_shift : WeakGradient F grad → WeakGradient (F ∘ (·+a))
   (grad ∘ (·+a))` — **schwache Kettenregel an der verschobenen
   Testfunktion**: ContDiff- und `HasCompactSupport`-Transfer
   (`Homeomorph.subRight`), `fderiv`-Kettenregel an `u ↦ u − a`
   (`HasFDerivAt.comp`, `ContinuousLinearMap.comp_id`), Substitution beider
   Integrale via `integral_add_right_eq_self`.
4. `shiftSegment (y) (a) : SegmentProfile` — MemLp-Transfer (L⁶ für `y`,
   L² für Gradienten) via `MemLp.comp_measurePreserving`, `weak` via (3).
5. `shiftMatter (f) (a) : MatterProfile` — analog für beide RealProfile.
6. `integrable_comp_shift : Integrable g → Integrable (g ∘ (·+a))`.
7. `capBound_shift : (∀ᵐ x, −cap ≤ y.y x ∧ y.y x ≤ 0) →
   ∀ᵐ x, −cap ≤ (shiftSegment y a).y x ∧ … ≤ 0` — **die Kappbedingung bleibt
   unter Verschiebungen erhalten** (Direktfrage aus dem Dossier-Auftrag).
8.–11. `weightedNorm_shift`, `weightedV_shift`, `matterT_shift`, `W2_shift`:
   die vier Energieterme sind verschiebungsinvariant.
12. `gravityEnergy_shift : gravityEnergy p Q (shiftMatter f a)
    (shiftSegment y a) = gravityEnergy p Q f y` — Energie-Invarianz; der
    Grund, warum in T05 nur Translationen als Entartung auftreten.
13. `capAdmissible_shift : CapAdmissible p cap f y →
    CapAdmissible p cap (shiftMatter f a) (shiftSegment y a)` — **volle
    Verschiebungsinvarianz der Admissibilität** (Direktfrage aus dem
    Auftrag), inkl. aller Integrabilitätszertifikate und der `0 < weightedNorm`-
    Erhaltung.

Axiombasis: für alle 13 `[propext, Classical.choice, Quot.sound]`.

**V3 — `T05Reduktion.lean` — (a) neue Teilbeweise.** Ergebnis:
**übersetzt, ENDE 0** (importiert `T05Basis`).
SHA-256: `27060eabfd15367b45dbf00e2cd58a251ae9dc4adc5eb90d2a348093ebd5fb02`.

1. `cap_global_minimum_of_energy_le_infimum : InfimumWitness (capFunctional
   p cap Q) e → capFunctional p cap Q u ≤ e → GlobalMinimum …` — die
   instanziierte Schnittstelle zwischen Konvergenz (Limes `u` mit
   `E(u) ≤ e` aus L4) und Minimiererschluss.
2. `cap_infimum_at_exp_bound : Nonempty (CapDomain p cap) → ∃ e ≥
   mstar p * exp(−cap) * Q, InfimumWitness … ∧ (∀ d, InfimumWitness … → d = e)`
   — Charakterisierung der einzigen nicht-vakuumen Stelle des Ziels.

Axiombasis: beide `[propext, Classical.choice, Quot.sound]`.

**Sondierungen (keine Beweisversuche).** `NamenProbe.lean`,
`NamenProbe2.lean`, `NamenProbe3.lean` (reine `#check`-Batterien; ENDEN 1)
dokumentieren die Namensfindung und die verworfenen Kandidaten:
`ContDiff.sub_const`, `HasCompactSupport.comp_tendsto`,
`HasCompactSupport.of_comp`, `IsCompact.of_preimage_continuOn`,
`Integrable.comp_measurePreserving`, `MeasurableSet.measurableSet_le` —
stattdessen verwendet: `contDiff_id.sub contDiff_const`,
`HasCompactSupport.comp_homeomorph`, `MeasurePreserving.integrable_comp`,
`Measure.tendsto_ae_map`, `map_add_right_eq_self volume a`,
`integral_add_right_eq_self`, `MemLp.comp_measurePreserving`,
`Homeomorph.subRight`, `HasFDerivAt.comp/congr_fderiv/fderiv`,
`ContinuousLinearMap.comp_id`, `hasFDerivAt_id`, `ContDiff.differentiable`
(Hypothese `n ≠ 0`, nicht `1 ≤ n`).

**Zwischenstände von V2 (erste Fassung, ENDE 1) — Fehlerbilder, die zum
Endstand führten:** Blockkommentar-Sonderfall (`Segment-/` beendet `/-!`
vorzeitig); `tendsto_ae_map` lebt in `MeasureTheory.Measure`;
`ContDiff.differentiable` erwartet hier `⊤ ≠ 0`; `rw [integral_add_right_eq_self]`
ohne explizite Argumente matcht nicht (explizite Lambda-Argumente nötig);
`MeasurePreserving.integrable_comp` ist ein If-and-only-if (Richtung `.mpr`);
`W2`-Invarianz braucht `unfold W2; congr 1` statt `exact` (Division ist nicht
definitional-injektiv); `refine ⟨…⟩` über die `Integrable`-Definitionskonjunktion
hinweg zuversichtlich falsch (Integrable = `HasFiniteIntegral ∧
AEStronglyMeasurable`) — gelöst durch benannte `have`-Bausteine plus ein
einziges abschließendes `exact ⟨…⟩`.

Kein `axiom`, kein `sorry`, kein `native_decide`, keine
`maxHeartbeats`-Erhöhung, keine Zusatzvoraussetzungen in den Aussagen; die
Kontrolle `Kontrolle.lean` wurde für T05 nicht benötigt (alle Module ENDE 0).

---

## 7. Mathematische Einschätzung

**Gilt das Ziel nach heutigem Stand der Analysis?** Ja, in diesem Sinn: der
Satz ist nach der im Sammeldossier §§4–6 ausgeschriebenen Methode beweisbar,
**sobald** zwei Eingaben stehen — (i) die Domänen-Nichtleere (§1: explizite
C¹-Testprofile mit berechneten Integralen) und (ii) die strikte Bindung
`E_cap(Q) < m·Q` für jede Ladung `Q > 0` (§2.2, Verdünnungsprofil mit
negativem linearem Term). Beides ist dort analytisch skizziert; das Dossier
deckt die restlichen Schritte (§§4–6: Koerzivität, Nichtverschwinden,
Aufspaltung, Minimierer und starke Konvergenz) so detailliert, dass keine
neue Idee fehlt. Aber: es sind Papiersätze dieses einen Dossiers, nicht
independenter Stand der Literatur — der Status des Ziels bleibt daher
CONDITIONAL, und formal bleibt es NOT_FORMALIZED.

**Standardweg:** Konzentrations-Kompaktheit (zweite Methode) mit den drei
Stufen Nichtverschwinden, Dichotomie-Ausschluss via strikter Subadditivität,
Kompaktheit modulo Translationen; danach schwache Unterhalbstetigkeit und
starke Konvergenz aus uniformer Konvexität der `L²`-Normen. Für das
Cap-Modell sind die Gewichte `e^{−4y}, e^{−2y}` mit `y ∈ [−cap, 0]` gleichmäßig
von 0 weg beschränkt, das Modell ist also „flaches Modell mit beschränkten
Faktoren“ — der technische Vorteil gegenüber dem quartischen Fall (keine
`L⁴`-Aufspaltung, keine Morrey-Approximation). Literaturklasse (ohne
Einzeltitel-Erfindung): Lehrbuch-/Monographie-Literatur zu Variationsmethoden
und Konzentrations-Kompaktheit, Sobolev-Räume und elliptischen
Variationsproblemen; im Lean-Umfeld die Mathlib-Dateien
`Analysis/FunctionalSpaces/SobolevInequality.lean` (Gagliardo-Nirenberg-Sobolev
für `C¹_c`) und `MeasureTheory/Group/*` (Haar/Verschiebung — von diesem
Dossier bereits benutzt).

**Realistisch fehlende Lemma-Familien** (aus Abschnitt 5):
L1 Testprofile (explizite Integrale, schwache Ableitung), L2 Würfel-
Interpolation + Vanishing, L3 Aufspaltung + strikte Subadditivität,
L4 schwache Kompaktheit + Kopplungs-Unterhalbstetigkeit, L5 starke
Konvergenz + Distanzintegrale. Größenordnung: fünf Familien mit je einem
Dutzend bis etlichen Dutzend Hilfslemmata — mehrere Monate Formalisierungsarbeit
mit Mathlib-Erweiterungen (Rellich-Extraktion und schwache
Sequentialkompaktheit in `L²(ℝ³)` sind die größten Einzelblöcke).

**Nächste konkrete Schritte** (Antrag an den nächsten Arbeiter):
1. L1 angreifen: ein einziges konkretes `FlatDomain`-Element konstruieren
   (Polynom-Bump auf `Fin 3 → ℝ`, `Integrable`-Zertifikate via
   `Real.intervalIntegral`/Produktmaß-Fubini) — das schaltet
   `capped_infimum_lower` und damit die Existenz von `e_cap(Q)` frei.
2. Die Bindung `∃ u, capFunctional p cap Q u < p.m * Q` als Hilfslemma mit
   explizitem Profil (Sammeldossier §2.2, Konstanten `Z2 = 384π/35`,
   `δ = 35GmQ/96`) formalisieren — erlaubt als Hilfslemma, muss so heißen.
3. Danach L2: Würfelüberdeckung + GN-Sobolev auf `MemLp` übertragen.

---

## 8. Belege

**Befehle.**

```bash
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T05 T05Basis
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T05 T05Verschiebung
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T05 T05Reduktion
```

**SHA-256 der Beweisversuche** (Quellstand = Protokollstand):

| Datei | SHA-256 |
|---|---|
| `beweisversuche/T05/T05Basis.lean` | `ff7e5642571f98dea720e4e5357a136c0bcd2e7bc9a0e2e9b248faa2c7dee6ed` |
| `beweisversuche/T05/T05Verschiebung.lean` | `bea05455324790e2b0acadc323087932f1342c43bbc1191d62d8d7a6f78c4dc2` |
| `beweisversuche/T05/T05Reduktion.lean` | `27060eabfd15367b45dbf00e2cd58a251ae9dc4adc5eb90d2a348093ebd5fb02` |
| `beweisversuche/T05/NamenProbe.lean` | `af1f0330cd9a75caf51dac010b16c03433d6d323f27805429cc543d421250970` |
| `beweisversuche/T05/NamenProbe2.lean` | `8e8a9530ff78abad0db40cf91e6e9341214ac0a5539e7ebc26a734c765d46fbd` |
| `beweisversuche/T05/NamenProbe3.lean` | `6b58da672922026e2e143dce801859d28985a3291764bbbee8d8fb2f4548a414` |

**Protokoll-Endecodes** (letzte Zeile je `*.compile.log`):
`T05Basis.compile.log: ENDE 0`, `T05Verschiebung.compile.log: ENDE 0`,
`T05Reduktion.compile.log: ENDE 0`; Sondierungen `NamenProbe*.compile.log:
ENDE 1` (nur fehlgeschlagene Namensraten, kein Beweisinhalt).
Die `*.olean`-Ausgaben liegen unter
`/home/error/.local/share/ssz-abdeckung/2026-12-10/dossier-bau/T05/`.

**Zieldatei und Gate.**
`SSZAnalyticTargets.lean`: SHA-256
`be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5`;
`SSZExactClosureGate.lean`: SHA-256
`eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a`, Torzeile 17.
Das Gate übersetzt nicht (kein `cap_compactness_closed` im Korpus) — das Ziel
wird in diesem Dossier **nicht** als bewiesen ausgegeben.

**Unsicherheiten, offen benannt.** (i) Die mathematische Einschätzung
(CONDITIONAL) beruht auf dem Sammeldossier als einziger Quellvorarbeit; dessen
§§1–2.2 sind dort selbst nicht bis in jede Restabschätzung ausgeschrieben.
(ii) Ob Mathlibs uniforme Konvexitäts-API für konkrete `L^p`-Räume ausreicht
(L5), wurde nicht verifiziert. (iii) Die Nichtleere der Cap-Domäne ist
unbewiesen; alle Aussagen über das nicht-vakuume `e` sind bedingt darauf.

---

## 9. Nachtrag der Koordination nach der Gegenprüfung

Die Gegenprüfung (`gegenpruefung/T05.md`, Urteil FEHLERHAFT, 5 Beanstandungen)
wurde am 11. Dezember 2026 Eintrag für Eintrag am Quelltext und an den
Typlisten nachgeprüft; alle fünf trafen zu. Keine Änderung an den drei
Statusachsen, am Zähler „0 von 9 Zielen geschlossen" oder an der Bewertung der
Beweisversuche.

| Nr. | Was stand | Was steht jetzt | Beleg |
|---|---|---|---|
| 1 | Ziel-ID „T04" für das Ziel hinter `cap_existence_from_compactness` (Abschnitt 3 Punkt 2, Abschnitt 4 Tabelle und Fazit) | „T03" an allen drei Stellen — der zitierte Typ endet in `CappedGravityExistenceTarget p`, das Dossier dafür ist `T03_CappedGravityExistenceTarget.md`; T04 ist `FlatCompactnessTarget` | SSZClosureLogic.lean:187–199 (`… CapCompactnessTarget p → CappedGravityExistenceTarget p`); SSZAnalyticTargets.lean:157–161 und 197–204 |
| 2 | Ziel-ID „T07" für das Ziel mit `fieldDistanceFourth`/`FieldUniformConvergence` (Abschnitt 2 Ende, Abschnitt 3 Punkt 1) | „T08" an beiden Stellen — `QuarticSmallChargeTarget` (T07, Zeilen 167–171) benutzt diese Begriffe nicht; nur `QuarticCompactnessTarget` (Zeilen 216–227) tut es | SSZAnalyticTargets.lean:167–171 und 216–227 |
| 3 | Abschnitt 2: „verlangt fünf Integrabilitätszertifikate … — sechs insgesamt" (selbstwidersprüchlich) | „verlangt sechs Integrabilitätszertifikate" | SSZAnalyticTargets.lean:92–101 (3 Zertifikate in `FlatAdmissible`, 3 im gravitativen Zusatz) |
| 4 | Abschnitt 4: Suchbehauptung „Treffer **nur** in den unten genannten … Sätzen" | „nur" gestrichen; die drei skalaren Cap-Treffer `SSZPaper.cap_energy_lower` (SSZ-GM.txt:1903), `cap_energy_positive` (:1907), `cap_scaling_energy` (:1912) mit dem Vermerk „für T05 nicht tragend" aufgenommen | Typliste SSZ-GM.txt, Zeilen 1903/1907/1912 |
| 5 | Strukturbereiche um je eine Zeile zu weit: RealProfile 27–33, MatterProfile 36–38, SegmentProfile 41–47 | RealProfile 27–32, MatterProfile 35–37, SegmentProfile 41–46 | SSZAnalyticTargets.lean:27–32, 35–37, 41–46 |

Daneben wurde dieselbe falsche Ziel-ID, die Beanstandung 1 betrifft, an einer
vierten, von der Gegenprüfung nicht eigens genannten Stelle mitberichtigt:
Abschnitt 6, V1 Pos. 5 („T05 liefert die Minimiererexistenz von T04") nennt
jetzt die Minimiererexistenz-Klausel (K4) **von T03**, da
`T05Basis.cap_minimum_from_compactness` in `GlobalMinimum (capFunctional
p cap Q) u` mündet (T05Basis.lean:65–72, nachgeprüft). Die lockere
Kontrastbemerkung in der Tabelle zu `collapse_no_global_minimum` (Abschnitt 4)
blieb unverändert, da die Gegenprüfung sie ausdrücklich nicht beanstandet hat.
