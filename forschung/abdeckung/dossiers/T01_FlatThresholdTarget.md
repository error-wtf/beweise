# Einzeldossier T01 — FlatThresholdTarget

Stand: 10. Dezember 2026 (Europe/Berlin). Verfasser: Arbeitsagent `error` im Rahmen der
SSZ-Abdeckungspruefung. Kurzanleitung: `/home/error/.local/share/ssz-abdeckung/2026-12-10/dossier-kurzanleitung.md`.
Dieses Dossier veraendert keine andere Datei als sich selbst und die eigenen Beweisversuche unter
`beweisversuche/T01/`.

---

## 0. Kopf

| Feld | Wert |
|---|---|
| Ziel-ID | **T01** |
| Vollstaendiger Lean-Name | `SSZPaper.Analytic.FlatThresholdTarget` |
| Definition | `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`, Zeilen 143–150 (`def FlatThresholdTarget (p : Parameters) : Prop`) |
| SHA-256 der Definitionsdatei | `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` (SSZAnalyticTargets.lean) |
| Torzeile | `SSZExactClosureGate.lean`, Zeile 13: `#check (flat_threshold_closed : ∀ p : Parameters, FlatThresholdTarget p)`; SHA-256 der Gate-Datei `eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a` |
| Torstatus | **Nicht uebersetzt.** Das Symbol `flat_threshold_closed` existiert im Quellbestand nicht; das strikte Replay (Lauf 8/9) bricht an Zeile 13 mit `error(lean.unknownIdentifier): Unknown identifier 'flat_threshold_closed'` ab (`forschung/belege/replay-20261211/logs/SSZ-GM__SSZExactClosureGate.compile.log`; gleichlautend die Umgebungskontrolle `beweisversuche/T01/Kontrolle.lean`, ENDE 1) |
| Status mathematisch | **CONDITIONAL** — ein vollstaendiger analytischer Beweisplan liegt im Sammeldossier (Abschnitte 1, 2.1, 4, 5, 6, 7); er ruht aber auf der identifizierten Uebertragung der Standard-Analysis-Werkzeuge (Sobolev, Rellich, konzentrierte Kompaktheit, affine Massetransformation, schwache Kettenregel) auf die formal definierte Koordinatenraum-Messstruktur und ist fuer die formale Zielformulierung nicht vollzogen. Weder ein formal widerlegter noch ein formal bewiesener Sachverhalt. |
| Status formal | **PARTIALLY_FORMALIZED** — Zielaussage und alle abhaengigen Definitionen sind vollstaendig in Lean formalisiert und kompilieren (Bestandteil des geprueften Replays); von den fuenf Zielklauseln ist keine bewiesen. Order-theoretische Huellen fuer Klausel 2/3 (`positive_binding_phase_boundary`) und Klausel 4 (`no_minimizer_below_threshold`) existieren mit sichtbaren, offenen analytischen Hypothesen. |
| Status Verifikation | **Kein Satz belegt das Ziel** (also kein LEAN_OK fuer T01 selbst). Bruecken- und Teilbeweis-Sätze sind LEAN_OK: alle Sätze der Bestanddateien (Axiombasis durchgaengig `propext, Classical.choice, Quot.sound`, siehe `#print axioms` am Ende jeder Bestanddatei) sowie die fuenf in diesem Dossier neu uebersetzten Module (je ENDE 0, Axiombasis ebenso, s. Abschnitt 6 und 8). |
| Zaehler | Es bleiben **0 von 9 Zielen geschlossen**; dieses Dossier aendert den Zaehler nicht (kein Torbeweis). |

---

## 1. Zielaussage

Woertlich aus `SSZAnalyticTargets.lean`, Zeilen 143–150:

```lean
def FlatThresholdTarget (p : Parameters) : Prop :=
  ∃ Qc > 0, ∃ e : ℝ → ℝ,
    (∀ Q > 0, SSZPaper.InfimumWitness (flatFunctional p Q) (e Q)) ∧
    (∀ Q, 0 < Q → Q ≤ Qc → e Q=p.m*Q) ∧
    (∀ Q, Qc < Q → e Q<p.m*Q) ∧
    (∀ Q, 0 < Q → Q < Qc →
      ¬ ∃ f, SSZPaper.GlobalMinimum (flatFunctional p Q) f) ∧
    (∀ Q, Qc ≤ Q → ∃ f, SSZPaper.GlobalMinimum (flatFunctional p Q) f)
```

Mit `SSZPaper.InfimumWitness E e := (∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e + eps)`
(`SSZVariationalLogic.lean`, Zeilen 15–16) und
`SSZPaper.GlobalMinimum E x := ∀ z, E x ≤ E z` (`SSZVariationalLogic.lean`, Zeilen 12–13)
lautet die Aussage in mathematischer Schreibweise, Quantoren in exakter Reihenfolge:

> Es gibt eine Ladung `Qc > 0` und eine Funktion `e : (0,∞)→ℝ` (in Lean `ℝ → ℝ`, außerhalb
> `(0,∞)` unbenutzt), sodass fuenf Klauseln gleichzeitig gelten:
>
> * **K1 (Zeuge fuer alle Ladungen):** Fuer jedes `Q > 0` ist `e(Q)` der Infimumswert des
>   freien Funktionals `E_Q : {f // FlatAdmissible p f} → ℝ`, `f ↦ Q²/(4·normSq f) + matterT f + matterV p f`,
>   d. h. `e(Q) ≤ E_Q(f)` fuer alle zulässigen `f`, und fuer jedes `ε > 0` gibt es ein zulässiges `f`
>   mit `E_Q(f) < e(Q) + ε`.
> * **K2 (Gleichheit unterhalb inkl. Schwelle):** Fuer alle `Q` mit `0 < Q ≤ Qc` gilt `e(Q) = m·Q`.
> * **K3 (strikte Bindung oberhalb):** Fuer alle `Q > Qc` gilt `e(Q) < m·Q`.
> * **K4 (kein Minimierer unterhalb):** Fuer alle `Q` mit `0 < Q < Qc` gibt es **kein** globales
>   Minimum von `E_Q` (auf der zulässigen Klasse).
> * **K5 (Minimierer ab der Schwelle inkl. kritischer Ladung):** Fuer alle `Q ≥ Qc` existiert ein
>   globales Minimum von `E_Q`.

Bemerkung zur Lesart: `flatFunctional p Q` ist auf `FlatDomain p = {f : MatterProfile // FlatAdmissible p f}`
definiert; „globales Minimum“ ist immer auf dieser Klasse gemeint. Der Konstantenparameter `p.m`
ist die reine Masse; `m*` (`mstar p = Real.sqrt (m² − lam)`) kommt im Zieltext **nicht** vor.

---

## 2. Vollstaendige Entfaltung

Alle Pfadangaben relativ zu `/home/error/Dokumente/beweise/forschung/ssz/gesamtmanuskript/`
sofern nichts anderes steht.

### 2.1 Definitionskette des Ziels

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `SSZPaper.Analytic.Space` | `abbrev Space := Fin 3 → ℝ` (Koordinatenraum R³) | SSZAnalyticTargets.lean:16 |
| `SSZPaper.Analytic.WeakGradient f g` | Schwache Ableitung: `∀ i test, ContDiff ℝ ⊤ test → HasCompactSupport test → (∫ x, f x * (fderiv ℝ test x) (Pi.single i 1)) = -(∫ x, g i x * test x)` | SSZAnalyticTargets.lean:20–24 |
| `SSZPaper.Analytic.RealProfile` | Reelles H¹-Profil: Felder `f : Space → ℝ`, `grad : Fin 3 → Space → ℝ`, Beweisfelder `fL2 : MemLp f 2 volume`, `gradL2`, `weak : WeakGradient f grad` | SSZAnalyticTargets.lean:27–32 |
| `SSZPaper.Analytic.MatterProfile` | Zwei reelle Komponenten (`re im : RealProfile`) eines komplexen H¹-Feldes | SSZAnalyticTargets.lean:35–37 |
| `SSZPaper.Analytic.Parameters` | `m, lam, b, G, ell : ℝ` mit Beweisfeldern `0 < m`, `0 < lam`, `lam < m²`, `0 < b`, `0 < G`, `0 < ell` | SSZAnalyticTargets.lean:48–59 |
| `SSZPaper.saturatingPotential m2 lam b u` | `m2*u + lam/b*Real.log (1+b*u)` — das logarithmische Saettigungspotential | SSZPotential.lean:10–11 |
| `SSZPaper.Analytic.mstar p` | `Real.sqrt (p.m^2 - p.lam)` — Sattigungsmasse `m*` | SSZAnalyticTargets.lean:61 |
| `SSZPaper.Analytic.potential p u` | `saturatingPotential (m²−lam) lam b u`, also `P(u) = m*²·u + (λ/b)·log(1+b·u)` | SSZAnalyticTargets.lean:63–64 |
| `SSZPaper.Analytic.density f` | `f.re.f x ^ 2 + f.im.f x ^ 2` — Punktweise Dichte `u(x)` | SSZAnalyticTargets.lean:66–67 |
| `SSZPaper.Analytic.matterGradientSq f` | `∑ i, ((re.grad i x)² + (im.grad i x)²)` | SSZAnalyticTargets.lean:69–70 |
| `SSZPaper.Analytic.normSq f` | `∫ x, density f x` — L²-Masse `I` | SSZAnalyticTargets.lean:75 |
| `SSZPaper.Analytic.matterT f` | `∫ x, matterGradientSq f x` — kinetische Energie `T` | SSZAnalyticTargets.lean:76 |
| `SSZPaper.Analytic.matterV p f` | `∫ x, potential p (density f x)` — Potentialenergie `∫ P(|f|²)` | SSZAnalyticTargets.lean:77–78 |
| `SSZPaper.Analytic.flatEnergy p Q f` | `Q^2/(4*normSq f) + matterT f + matterV p f` — der Energiesachverhalt `E_Q(f) = Q²/(4I) + T + ∫P` | SSZAnalyticTargets.lean:113–114 |
| `SSZPaper.Analytic.FlatAdmissible p f` | `0 < normSq f ∧ Integrable (density f) ∧ Integrable (matterGradientSq f) ∧ Integrable (fun x => potential p (density f x))` — die zulaessige Klasse (nichttriviale Masse, endliche Terme) | SSZAnalyticTargets.lean:92–95 |
| `SSZPaper.Analytic.FlatDomain p` | `abbrev := {f : MatterProfile // FlatAdmissible p f}` — Subtype-Domaene des Funktionals | SSZAnalyticTargets.lean:124 |
| `SSZPaper.Analytic.flatFunctional p Q` | `fun f => flatEnergy p Q f.1 : FlatDomain p → ℝ` | SSZAnalyticTargets.lean:132–133 |
| `SSZPaper.Analytic.FlatThresholdTarget p` | das Ziel (K1–K5) | SSZAnalyticTargets.lean:143–150 |
| `SSZPaper.InfimumWitness E e` | `(∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e + eps)` — exakte Infimumsdefinition (untere Schranke + Approximation) | SSZVariationalLogic.lean:15–16 |
| `SSZPaper.GlobalMinimum E x` | `∀ z, E x ≤ E z` — globales Minimum auf dem Typ | SSZVariationalLogic.lean:12–13 |

Fuer das Ziel selbst werden **keine** Gravitationsgroessen benoetigt; `SegmentProfile`,
`weightedNorm`, `weightedV`, `W2`, `W4`, `GravityAdmissible`, `CapAdmissible`,
`QuarticAdmissible` gehoeren nicht zur Definitionskette von T01 (sie werden nur in den
anderen Zielen und in den Brueckenspeichern benutzt).

### 2.2 Das Potential bis zu Mathlib

`SSZPaper.saturatingPotential` ist eine reelle Funktion `ℝ⁴ → ℝ`; alles darunter ist Mathlib:
`Real.log`, `Real.sqrt`, die Lebesgue-Integrale (`MeasureTheory.volume` auf `Fin 3 → ℝ`,
in Mathlib produktweise definiert), `MemLp`, `ContDiff`, `fderiv`, `HasCompactSupport`.
Vorhandene Potentialsaetze (alle LEAN_OK):

* `SSZPaper.potential_lower` (`m*²·u ≤ P(u)` fuer `u ≥ 0`) — SSZPotential.lean:16–23.
* `SSZPaper.potential_upper` (`P(u) ≤ (m*²+λ)·u = m²·u`) — SSZPotential.lean:25–37.
* `SSZPaper.potential_attraction_identity`, `SSZPaper.attraction_nonnegative`,
  `SSZPaper.attraction_linear_bound` — SSZPotential.lean:39–55 (attraktiver Anteil
  `H(u) = λu − (λ/b)·log(1+b·u)`).

### 2.3 Admissibilitaet und Energieterme im Einzelnen

`FlatAdmissible p f` verlangt genau vier Dinge: strikt positive L²-Masse (`0 < normSq f`),
Integrabilitaet der Dichte, des Gradientenquadrats und der Potentieldichte. Die Energieterme
sind dann dreistufig: Ladungsterm `Q²/(4·normSq f)` (Dilatationsskala 1/I), kinetischer Term
`matterT f` (Skala T) und Potentialterm `matterV p f` (Skala ∫P). Der Ladungsterm
`SSZPaper.chargeTerm Q I := Q²/(4*I)` mit der quadratischen Abschätzung
`SSZPaper.charge_lower_bound : m·Q ≤ Q²/(4I) + m²·I` (`I > 0`) liegt in
SSZMatterEnergy.lean:11 und :14–22; daraus ist die Koerzivitaet
`flat_functional_coercive` gebaut (`m*·Q + matterT f ≤ E_Q(f)`, SSZEnergyBridges.lean:87–93).

---

## 3. Trivialitaets- und Wahrheitspruefung

**Ist das Ziel fuer alle `p : Parameters` wahr?** Analytisch: ja nach Beweisplan des
Sammeldossiers (§7), und zwar fuer jeden Parametersatz, denn alle Felder sind strikt positiv
und `lam < m²`. Formal: nicht entschieden (CONDITIONAL). Es gibt keinen parametrischen
Gegenfall und keinen Hinweis auf Falschheit; REFUTED ist ausgeschlossen, solange der
analytische Beweisplan nicht widerlegt ist. Im Einzelnen:

1. **Quantorenreihenfolge ist schief-sicher:** `∃ Qc > 0, ∃ e, K1 ∧ … ∧ K5`. `e` ist durch K1
   eindeutig festgelegt, sobald es existiert: zwei Zeugen sind nach
   `SSZPaper.infimum_witness_unique` (Typliste SSZ-GM.txt:2661) identisch. Damit ist das Ziel
   aequivaleut zur Aussage ueber die kanonische Infimumsfunktion `Q ↦ e₀(Q)`; keine Wahlmoeglichkeit
   in `e` kann das Ziel trivial machen.
2. **`Qc` ist eindeutig bestimmt.** Neu bewiesen in diesem Dossier
   (`t01_flat_threshold_unique`, Abschnitt 6): zwei positive Schwellen mit K2∧K3 fuer dieselbe
   Funktion `e` sind gleich. Die Zielkonjunktion ist also scharf: sie erzwingt, dass die
   Bindungsmenge `{Q > 0 : e₀(Q) < m·Q}` genau `(Qc, ∞)` ist, inklusive Randgleichheit `e₀(Qc) = m·Qc`.
3. **Randfall `Q = Qc`:** K2 verlangt `e(Qc) = m·Qc` **und** K5 verlangt einen Minimierer bei
   `Qc`, gleichzeitig; K4 und K3 sind strikt (`<`), greifen bei `Qc` also nicht. Das ist
   konsistent (ein Minimierer bei `Qc` hat nach `SSZPaper.minimizer_attains_infimum`
   Energie `e(Qc) = m·Qc`) — und ist analytisch der schwerste Punkt (Sammeldossier §7.2:
   Masseerhaltungsargument an der kritischen Ladung). Formell besonders bemerkenswert: die
   vorhandene Bruecke `SSZPaper.Analytic.flat_minimum_from_compactness` braucht
   `e < p.m * Q` **strikt** und ist deshalb an der kritischen Ladung **nicht anwendbar**;
   K5 an `Q = Qc` ist durch keinen vorhandenen Lean-Satz gedeckt.
4. **Leere zulaessige Klasse:** Wenn `FlatDomain p` leer waere, waere K1 falsch (der
   Approximationsteil von `InfimumWitness` verlangt reale Profile), das Ziel also falsch.
   Neu bewiesen (`t01_witness_implies_nonempty`, Abschnitt 6): **K1 allein erzwingt
   `Nonempty (FlatDomain p)`.** Die Nichtleere ist in Lean **nicht** bewiesen (es existiert
   kein konkretes `MatterProfile` im Bestand; das Vakuumprofil `vacuum` ist ein
   `SegmentProfile`). Das Ziel ist folglich nicht leer-wahr; es zwingt zur Konstruktion
   eines echten Testprofils.
5. **`e = 0` und andere Trivialitaeten:** K2 erzwingt `e(Q) = m·Q > 0` auf einem nichtleeren
   Intervall, da `Qc > 0`. `e ≡ 0` ist ausgeschlossen. Ebenso ist `Qc = 0` durch `Qc > 0`
   ausgeschlossen. Mit dem neu bewiesenen Satz `t01_flat_energy_strict_positive`
   (`0 < Q ≠ 0 → 0 < E_Q(f)` auf der zulaessigen Klasse) gibt es zudem keinen Weg, K1 mit
   einem nichtpositiven Wert zu erfuellen.
6. **ℚ versus ℝ:** Alle Quantoren laufen ueber `ℝ`; es gibt keine verdeckten
   rationalen Randmengen. `∀ Q > 0` ist in Lean `∀ Q, Q > 0 → …`.
7. **Leere Klausel wegen fehlender minimierender Folge?** Nein: K4 ist eine
   Nichtexistenzaussage (kann nicht „leer“ werden); K1 verlangt Approximationsfolgen, und
   `SSZPaper.minimizing_sequence_from_witness` (Typliste SSZ-GM.txt:306) erzeugt sie aus
   jedem Zeugen. Der einzige Leerheitsmechanismus ist die in Punkt 4 behandelte
   Nichtleerheit.
8. **Vertraeglichkeit der Koerzivitaet:** Die bewiesene untere Schranke ist `m*·Q ≤ e(Q)`
   (`flat_functional_coercive` + `t01_flat_infimum_at_least_mstar`). Da `lam > 0` ist
   `m* < m`, also `m*·Q < m·Q` — K2 widerspricht der Koerzivitaetsschranke nicht, aber K2
   ist auch **nicht** aus ihr ableitbar; sie gibt nur `e(Q) ≥ m*·Q`. Die Aussage
   `e(Q) = m·Q` unterhalb der Schwelle ist genuine analytische Beweislast (Sammeldossier
   §7.1: Interpolation sticht die Dilatation bis `q_low`; erst `§2.1` liefert die obere
   Schranke `e₀(Q) ≤ m·Q`).
9. **Moeglichst schwach/stark:** Zu schwach ist nichts; jede Klausel hat analytischen Gehalt.
   Zu stark koennte K5 erscheinen (Minimierer fuer **alle** `Q ≥ Qc`, auch beliebig gross) —
   analytisch ist das dieselbe Kompaktheitsschranke wie fuer grosses, aber endliches Q
   (Sammeldossier §5–6), also kein zusaetzlicher Fall. K2 an `Qc` verlangt
   Linksstetigkeit/Genauigkeit des Infimumswerts an der Schwelle; ein Beweis, der nur die
   offenen Seiten behandelt, reicht nicht.
10. **Fehlermoeglichkeit der Formulierung:** keine gefunden. Insbesondere ist das Ziel
    nicht aequivaleut zu einer blossen „Existenz einer Schwellenladung“-Aussage; es verlangt
    exakt die fuenf Klauseln und ist mit der Einzigartigkeit (Punkt 1–2) der
    schaerfste plausible Schwellensatz fuer dieses Funktional.

**Zwischenergebnis:** Keine Formulierungsschaeden gefunden; zwei harte Randanforderungen
(Nichtleere, kritischer Minimierer) sind identifiziert und formal nicht gedeckt.

---

## 4. Was in Lean bereits bewiesen ist

Alle Namen wortgetreu aus den Typlisten (`/home/error/.local/share/ssz-abdeckung/2026-12-10/lean/typen/SSZ-GM.txt`,
abgeschrieben; alle mit Axiombasis `propext, Classical.choice, Quot.sound`):

| Satz (vollstaendiger Name) | Typ (gekuerzt, wortgetreu) | Beitrag zu T01 |
|---|---|---|
| `SSZPaper.Analytic.flat_functional_coercive` (SSZ-GM.txt:858) | `∀ p Q (f : FlatDomain p), mstar p * Q + matterT ↑f ≤ flatFunctional p Q f` | untere Koerzivitaet `m*·Q` je Profil; Basis von K1-Unterschranke |
| `SSZPaper.Analytic.flat_integrated_lower` (:869) | `FlatAdmissible p f → (mstar p)² * normSq f ≤ matterV p f` | Potential unterer Schranke (Beweisinput der Koerzivitaet) |
| `SSZPaper.Analytic.flat_integrated_upper` (:875) | `FlatAdmissible p f → matterV p f ≤ p.m ^ 2 * normSq f` | obere Potentialabschaetzung (Input fuer Testprofile, selbst noch nicht gebaut) |
| `SSZPaper.Analytic.mstar_positive`, `mstar_square` | `0 < mstar p`, `(mstar p)² = m² − lam` | Strengkeit und Algebra der Sattigungsmasse |
| `SSZPaper.Analytic.flat_infimum_lower` (:863) | `Nonempty (FlatDomain p) → ∃ e ≥ mstar p * Q, InfimumWitness (flatFunctional p Q) e` | K1-Existenz **modulo Nichtleere** (offen) |
| `SSZPaper.Analytic.infimum_witness_from_lower_bound` (:905) | `Nonempty X → (∀ x, a ≤ E x) → ∃ e ≥ a, InfimumWitness E e` | reelle Vollstaendigkeitsmechanik hinter dem vorigen Satz |
| `SSZPaper.infimum_witness_unique` (:2661) | `InfimumWitness E e → InfimumWitness E d → e = d` | Eindeutigkeit von `e` in K1 |
| `SSZPaper.minimizer_attains_infimum` (:2669) | `InfimumWitness E e → GlobalMinimum E x → E x = e` | verbindet K5/K4-Werte mit K1/K2 |
| `SSZPaper.minimizing_sequence_from_witness` (:306) | `InfimumWitness E e → ∃ seq, Analytic.MinimizingSequence E e seq` | Approximationsfolgen existieren |
| `SSZPaper.no_minimizer_below_threshold` (:2673) | `Q < Qc → (∀ q, Q ≤ q → q < Qc → ∀ f, m*q ≤ E q f) → (∀ f q, Q < q → q < Qc → E Q f = m*Q → ∃ g, E q g < m*q) → ¬∃ f, E Q f = m*Q` | **order-theoretische Huelle von K4**; die zweite Hypothese (Dilatation) ist offen |
| `SSZPaper.positive_binding_phase_boundary` (:341) | unter fuenf Hypothesen `∃ qc ≥ qmin, (∀ q > 0, q ≤ qc → e q = m*q) ∧ (∀ q, qc < q → e q < m*q)` | **order-theoretische Huelle von K2∧K3** (ohne K4/K5); alle fuenf Hypothesen (frei, klein, gross, aufwaerts, links-offen) sind analytisch offen |
| `SSZPaper.binding_is_upward_closed` (:2635) | `0 < q → q ≤ Q → (fallende Quotienten) → e q < m*q → e Q < m*q` | „mit q bindet jede groessere Ladung“ (Input von K3 aus der Skalierung) |
| `SSZPaper.strict_subadditivity_excludes_split` (:2680), `SSZPaper.strict_subadditive_of_ratio` (:352), `SSZPaper.strict_subadditivity_of_ratio` (:1327) | Subadditivitaetslogik | Werkzeuge fuer §5 des Sammeldossiers (kein T01-Abschluss) |
| `SSZPaper.charge_lower_bound` (SSZ-GM.txt:1254; SSZMatterEnergy.lean:14) | `0 < I → m*Q ≤ Q²/(4I) + m²·I` | algebraischer Kern der Koerzivitaet |
| `SSZPaper.matter_coercivity`, `SSZPaper.no_binding_small_norm`, `SSZPaper.proportional_charge_split` | skalare Reduktionen | Werkzeuge; `proportional_charge_split` ist die exakte Ladungsteilung fuer §5.3 |
| `SSZPaper.exact_threshold_mass_remainder` (:2657) | Restabschaetzung an der Schwelle | Hilfswerkzeug fuer §7.2 (nicht anwendbar ohne Kompaktheit) |
| `SSZPaper.Analytic.flat_minimum_from_compactness` (:273) | `0 < Q → e < p.m*Q → InfimumWitness … → FlatCompactnessTarget p → ∃ f, GlobalMinimum …` | **Huelle von K5 nur fuer strikt gebundene Ladungen**; an `Q = Qc` (dort `e = m·Qc`) unanwendbar |
| `SSZPaper.lower_bound_excludes_zero_infimum` (:2665) | `0 < a → (∀ x, a ≤ E x) → ¬ InfimumWitness E 0` | positiver Wert ist kein Nullinfimum (Randwerkzeug) |

**Abdeckungsbilanz je Klausel:**

* **K1** — infrastrukturell fast vollstaendig (Existenz aus Nichtleere, Eindeutigkeit,
  Approximationsfolgen). **Nicht gedeckt:** `Nonempty (FlatDomain p)` und die obere
  Schranke `e(Q) ≤ m·Q` (Testprofile). Ohne Nichtleere ist K1 *formal* unbewiesenermassen offen.
* **K2** — nichts Konkretes. Die Huelle `positive_binding_phase_boundary` braucht fuenf
  Hypothesen; keine davon ist fuer das konkrete Funktional bewiesen.
* **K3** — nichts Konkretes. Strikte Bindung fuer grosses Q (Sammeldossier §2.1) ist formal offen.
* **K4** — Huelle vorhanden (`no_minimizer_below_threshold`); der analytische Kern
  (Dilatationsidentitaet auf Profilebene; `T > 0` fuer jede zulaessige Profilklasse) fehlt.
* **K5** — Huelle nur unter der strikten Bindungsvoraussetzung (`flat_minimum_from_compactness`
  + `FlatCompactnessTarget`), die an der kritischen Ladung `Q = Qc` **verletzt ist**
  (`e(Qc) = m·Qc`, nicht `<`). Die Kompaktheitsaussage selbst ist nicht bewiesen.

---

## 5. Die Luecke

Die fehlenden Aussagen, in Abhaengigkeitsordnung, als praezise Vorschlaege (Lean-Syntax;
**alle ausdruecklich unbewiesen** — sie sind Vorschlaege, keine Deklarationen; bewusst ist
kein `sorry` verwendet und keine Datei damit uebersetzt):

**L0 — Nichtleere der zulaessigen Klasse** (Voraussetzung fuer K1 ueberhaupt):
```lean
-- VORSCHLAG, unbewiesen
theorem flat_domain_nonempty (p : Parameters) : Nonempty (FlatDomain p)
```
Braucht ein konkretes kompakt getragenes C¹-Profil (Polynomprofil `h₀(x) = (1−|x|²)₊²` aus
Sammeldossier §1): MemLp-Nachweise fuer Feld und Gradient, und die schwache Gradientenidentitaet
aus eindimensionaler partieller Integration plus Fubini fuer den Koordinatenraum
`Fin 3 → ℝ` mit `volume`. Kein Mathlib-Satz liefert das fertig fuer diese Subtype-Struktur.

**L1 — Testprofil-Schranke (obere Infimumsschranke)**:
```lean
-- VORSCHLAG, unbewiesen (analytischer Gehalt: Sammeldossier §2.1)
theorem flat_energy_profile_bound (p : Parameters) (Q : ℝ) (hQ : 0 < Q) (eps : ℝ) (heps : 0 < eps) :
    ∃ f : FlatDomain p, flatFunctional p Q f < p.m * Q + eps
```
Verduennte Profile `f_R` mit `I = Q/(2m)`, `T = 11Q/(2mR²)`; benoetigt L0-artige
Profilkonstruktion mit skalierbaren Integralen. Daraus folgt mit
`t01_flat_infimum_le_of_profile` (vorhanden) `e(Q) ≤ m·Q`.

**L2 — Dilatation auf der Profilebene** (Kern aller Skalierungsschluessen):
```lean
-- VORSCHLAG, unbewiesen (analytischer Gehalt: Sammeldossier §1, Identitaet (S))
theorem flat_dilation_exists (p : Parameters) (f : MatterProfile) (L : ℝ) (hL : 0 < L) :
    ∃ g : MatterProfile,
      normSq g = L ^ 3 * normSq f ∧ matterT g = L * matterT f ∧
      matterV p g = L ^ 3 * matterV p f ∧
      (FlatAdmissible p f → FlatAdmissible p g)
```
Benötigt ein affines Lebesgue-Transformationslemma in 3D und die schwache
Kettenregel/Produktregel fuer `WeakGradient`. Die skalaren Identitaeten
`SSZPaper.scale_energy` und `SSZPaper.cap_scaling_energy`/`quartic_scaling_energy`
existieren, aber die Profil-Erzeugung nicht.

**L3 — Strikte Bindung fuer grosse Ladung** (Voraussetzung von K3 und Nichtleere der
Bindungsmenge in der Phasenrand-Huelle):
```lean
-- VORSCHLAG, unbewiesen (Sammeldossier §2.1: Amplituden- und Radiuswahl, dominierte Konvergenz)
theorem flat_binding_large_charge (p : Parameters) (Q : ℝ) (hQ : 0 < Q) :
    ∃ f : FlatDomain p, flatFunctional p Q f < p.m * Q
```

**L4 — Koerzivitaet unterhalb einer kleinen Ladung** (Voraussetzung von K2):
```lean
-- VORSCHLAG, unbewiesen (Sammeldossier §7.1: H(u) ≤ C·u^{5/3}, Sobolev-Interpolation ∫|f|^{10/3} ≤ C·I^{2/3}·T)
theorem flat_free_bound_small_charge (p : Parameters) :
    ∃ qLow > 0, ∀ Q, 0 < Q → Q ≤ qLow → ∀ f : FlatDomain p, p.m * Q ≤ flatFunctional p Q f
```
Wird zusammen mit L1 zu `e(Q) = m·Q` auf `(0, qLow]` — dem `hsmall`-Baustein der
Phasenrand-Huelle. Schwierigkeit: die Interpolation muss in der Sprache
`WeakGradient/MemLp/volume` ausgeformt werden (Konstante `C_H C_S` explizit).

**L5 — Stetigkeit des Infimumswerts in Q**:
```lean
-- VORSCHLAG, unbewiesen (Sammeldossier §4; Profilseite ist bewiesen: t01_flat_energy_Q_difference)
theorem flat_infimum_locally_lipschitz_in_Q (p : Parameters) (Q0 : ℝ) (hQ0 : 0 < Q0) :
    ∃ C > 0, ∀ Q, 0 < Q → |e Q - e Q0| ≤ C * |Q ^ 2 - Q0 ^ 2|
```
Braucht gleichmaessige untere Normschranken fuer fast-minimierende Folgen (aus L4-artiger
Koerzivitaet) — der Profilterm ist exakt (Modul QSkalierung), aber die Uebertragung von
Profil zu Infimum braucht den Normschnitt.

**L6 — Phasenrand-Anwendung** (ordnungstheoretisch vorhanden, Hypothesen aus L1/L3/L4/L5 +
Aufwaerts-/Linksabschluss aus L2; dann liefert `SSZPaper.positive_binding_phase_boundary`
K2∧K3 mit `Qc := sInf der Bindungsmenge`).

**L7 — Kein Minimierer unterhalb** (K4):
```lean
-- VORSCHLAG, unbewiesen: Positivitaet der kinetischen Energie
theorem matterT_positive (p : Parameters) (f : FlatDomain p) : 0 < matterT f
```
Braucht „Gradient 0 a.e. ⇒ f konstant a.e.“ (auf `Fin 3 → ℝ` zusammenhaengend) und
„L²-Konstante auf ganz R³ ⇒ 0“, also `normSq f = 0` im Widerspruch zu `f.2.1`. In Mathlib
gibt es dafuer keinen fertigen Satz fuer die schwache Gradientenstruktur `WeakGradient`.
Zusätzlich den `hscale`-Baustein aus L2 (Dilatation + T > 0), danach liefert
`SSZPaper.no_minimizer_below_threshold` K4 (Vorlage dafuer ist das Hilfslemma
`t01_flat_no_minimizer_with_dilation_hypothesis` in Abschnitt 6).

**L8 — Kompaktheit / Minimierer fuer alle `Q ≥ Qc`** (K5):
```lean
-- VORSCHLAG, unbewiesen (Sammeldossier §5–6)
theorem flat_minimizers_above_threshold (p : Parameters) (Q : ℝ) (hQ : 0 < Q)
    (hQc : ∃ Qc > 0, …) : ∃ f : FlatDomain p, SSZPaper.GlobalMinimum (flatFunctional p Q) f
```
Realistisch ueber `FlatCompactnessTarget p` + `flat_minimum_from_compactness` fuer die
strikte Seite und ein separates Argument an `Q = Qc`. Enthaltene Analysis:
konzentrierte Kompaktheit (Wuerfelueberdeckung + Sobolev-Interpolation, §5.1),
annularer Schnitt (§5.2), exakte Ladungsteilung mit `proportional_charge_split` (§5.3),
schwache Unterhalbstetigkeit und uniforme Konvexitaet (§6).

**L9 — Kritischer Minimierer an `Q = Qc`** (§7.2): Grenzuebergang aus Minimierern bei
`Q_n ↓ Qc` mit Masseerhalt; die vorhandenen Saetze decken genau diesen Fall **nicht**
(strikte Bindung fehlt), deshalb ist das ein eigenes Lemma. Schwierigkeit:
keine strikte Bindung mehr als Energiepuffer; das Argument muss die
„wenn Masse verlorene ginge, gaebe es einen Minimierer unterhalb Qc“-Kontraposition
formalisieren (benutzt L7).

**Warum das schwer ist:** Es ist kein einzelnes fehlendes Lemma, sondern der komplette
Standardapparat der Variationsrechnung im H¹(R³) — Sobolev-Interpolation mit expliziten
Konstanten, lokale Rellich-Kompaktheit, schwache Folgenkompaktheit und uniforme Konvexitaet,
konzentrierte Kompaktheit, affine Massetransformation mit schwacher Kettenregel, dominierte
Konvergenz fuer das logarithmische Potential, plus zwei echte Analysesaetze
(`T > 0` und Linksstetigkeit an der Schwelle). Mathlib enthaelt Bausteine (Sobolev-Ungleichungen
fuer `ℝⁿ`, Transformationsformeln, Lp-Kompaktheitsresultate), aber nicht fuer die hier
definierte `WeakGradient`-Struktur auf `Fin 3 → ℝ`; jede Uebertragung ist eigener Arbeit.
Realistisch sind es **acht bis zehn Lemmafamilien** (L0–L9), davon vier gewichtig
(L2, L4, L8, L9).

---

## 6. Beweisversuche

Alle unter `/home/error/Dokumente/beweise/forschung/abdeckung/dossiers/beweisversuche/T01/`;
jede Datei endet mit `#print axioms` fuer jeden Satz; Kompilierprotokoll je Datei
`<Name>.compile.log` mit Endecode. Build: `bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T01 <Modul>`
gegen den strikten Replay-Bau (Lauf 8). Die Umgebungskontrolle `Kontrolle.lean`
(Vorhandensein) zaehlt nicht und schlaegt zu Recht mit ENDE 1 fehl (`unknown identifier
flat_threshold_closed`) — das Tor ist offen.

**(a) Neue Teilbeweise** — nicht in den Typlisten (gegen SSZ-GM.txt geprueft am 10.12.2026):

1. `Vorzeichen.lean` (SHA-256 `2944403053b9847282dea2f6e8fddf73b5ade21a199337d6b3f786d1c179bfad`,
   ENDE 0):
   * `t01_matterV_nonnegative : ∀ p (f : MatterProfile), 0 ≤ matterV p f`
   * `t01_charge_term_nonnegative : ∀ p Q (f : FlatDomain p), 0 ≤ Q ^ 2 / (4 * normSq f.1)`
   * `t01_flat_energy_nonnegative : ∀ p Q (f : FlatDomain p), 0 ≤ flatEnergy p Q f.1`
   * `t01_flat_energy_strict_positive : ∀ p Q, Q ≠ 0 → ∀ f : FlatDomain p, 0 < flatEnergy p Q f.1`
   Axiome je Satz: `[propext, Classical.choice, Quot.sound]`. Erstversuch scheiterte
   (fehlendes `open MeasureTheory` fuer `integral_nonneg`; linarith sah `f.2.1` nicht) — im
   Protokoll `Vorzeichen.compile.log` nur der erfolgreiche Endstand, der Fehlerscreen ist im
   Arbeitstext Abschnitt 8 beschrieben.
2. `UntereSchranke.lean` (SHA-256 `1c187de62a7785d10f9695044b5f8ab3e148841153c278b955a8ca871bda907a`,
   ENDE 0):
   * `t01_flat_infimum_at_least_mstar : ∀ p Q e, InfimumWitness (flatFunctional p Q) e → mstar p * Q ≤ e`
     — die untere Schranke fuer den Infimumswert **ohne** Nichtleerheitsannahme (neu;
     `flat_infimum_lower` braucht Nonempty, dieser Satz nicht).
   * `t01_flat_infimum_positive : ∀ p Q e, 0 < Q → InfimumWitness … → 0 < e`
   * `t01_flat_infimum_le_of_profile : ∀ p Q e, InfimumWitness … → ∀ f : FlatDomain p,
     flatFunctional p Q f ≤ p.m * Q → e ≤ p.m * Q` — obere Schranke aus einem konkreten Profil
     (Analyseeite = L1 offen, Schaltseite bewiesen).
   * `t01_witness_implies_nonempty : ∀ p (e : ℝ → ℝ), (∀ Q > 0, InfimumWitness (flatFunctional p Q) (e Q)) → Nonempty (FlatDomain p)`
     — K1 des Ziels **erzwingt** eine nichtleere zulässige Klasse (Abschnitt 3, Punkt 4).
   Axiome je Satz: Standardbasis.
3. `QSkalierung.lean` (SHA-256 `1402e05836c71234eb1f5bf6728325e57c134cf5ac503e241456907df50f182d`,
   ENDE 0):
   * `t01_flat_energy_Q_difference : ∀ p Q1 Q2 (f : FlatDomain p), flatFunctional p Q2 f - flatFunctional p Q1 f = (Q2 ^ 2 - Q1 ^ 2) / (4 * normSq f.1)`
   * `t01_flat_energy_convex_in_Q : ∀ p (f : FlatDomain p) Q1 Q2 t, 0 ≤ t → t ≤ 1 → flatFunctional p (t * Q1 + (1 - t) * Q2) f ≤ t * flatFunctional p Q1 f + (1 - t) * flatFunctional p Q2 f`
   — exakte Differenz und Konvexitaet in der Ladung bei festem Profil (Profilseite der
   Stetigkeits- und Skalierungslogik; der Normschnitt zum Infimum bleibt offen).
   Axiome je Satz: Standardbasis.
4. `SchwellenStruktur.lean` (SHA-256 `63338f74543b01d777861979e3641aa21c4329d59a2a61463a594f79bbc7f79b`,
   ENDE 0):
   * `t01_flat_threshold_unique : ∀ p (e : ℝ → ℝ) Qc1 Qc2, 0 < Qc1 → 0 < Qc2 → (K2∧K3 bei Qc1) → (K2∧K3 bei Qc2) → Qc1 = Qc2`
     — Einzigartigkeit der Schwellenladung; die Zielkonjunktion ist scharf. Kategorie (a), neu.
   * `t01_flat_no_minimizer_with_dilation_hypothesis` — Kategorie (b): **Reproduktion als
     HILFSLEMMMA MIT ZUSATZVORAUSSETZUNG** (so benannt und im Kopf der Datei so
     gekennzeichnet): Spezialisierung von `SSZPaper.no_minimizer_below_threshold` auf
     `flatFunctional`; die Hypothese `hscale` (Dilatation auf der Profilebene, Sammeldossier
     §1 Identitaet (S)) ist hier **nicht** bewiesen — kein Beweisfortschritt Richtung Tor
     ohne diese Hypothese.
   Axiome je Satz: Standardbasis.

**(b) Reproduktionen** vorhandener Saetze an der konkreten Situation:

5. `MinimiererBruecke.lean` (SHA-256 `f5d02d48addef2cc98f530d8080ccbacbbc8b374c2d7b393856d25efa920401a`,
   ENDE 0; importiert `UntereSchranke` aus diesem Dossier):
   * `t01_flat_minimizer_attains_infimum : … → flatFunctional p Q f = e`
     (Anwendung von `SSZPaper.minimizer_attains_infimum`).
   * `t01_flat_minimizer_above_mstar : … → mstar p * Q ≤ flatFunctional p Q f`
     (Kombination mit `t01_flat_infimum_at_least_mstar`).
   Axiome je Satz: Standardbasis.

**(c) Gescheiterte Versuche:** Die Erstuebersetzung von `Vorzeichen.lean` (ENDE 1:
`integral_nonneg` ohne `open MeasureTheory`; linarith ohne sichtbare Profilpositivitaet)
und die Erstuebersetzungen von `UntereSchranke.lean` (Tippfehler `x.1` statt `x` sowie
linarith ohne das Produktlemma), `QSkalierung.lean` (`mul_ne_zero` fehlte) und
`MinimiererBruecke.lean` (fehlender Import des eigenen Moduls) wurden korrigiert und
kompilieren jetzt (ENDE 0); die Fehlbilder stehen nicht mehr in den aktuellen Protokollen,
weil das Bauskript ueberschreibt. Als endgueltig gescheitert im Sinne der Kategorie (c)
gilt keiner der Ansaetze: alle fuenf Module sind im Endstand uebersetzt.

**Nicht versucht (ehrlich benannt):** Ein Beweis irgendeiner der fuenf Zielklauseln am
konkreten Funktional — dafuer fehlen L0–L9 (Abschnitt 5). Keine abgeschwaechte
Ersatzaussage wurde als Fortschritt verbucht.

---

## 7. Mathematische Einschaetzung

Nach heutigem Stand der Analysis gilt das Ziel (CONDITIONAL auf die Uebertragung): Der
Beweisplan des Sammeldossiers benutzt nur Standardwerkzeuge der Variationsrechnung im
H¹(R³) fuer ein globales Minimierungsproblem mit Coulomb-artigem Ladungsterm
`Q²/(4I)` und einem Koerzivitaet/Saettigungspotential:

* Skalierungsschluss (Dilatation) fuer den Schwellencharakter — Lehrbuchstoff der
  nichtlinearen Feldtheorie/variationalen Methoden;
* Interpolationskoerzivitaet (Sobolev `L²→L^{10/3}`) fuer die Gleichheit unterhalb der
  Schwelle;
* konzentrierte Kompaktheit (Ueberdeckungs-/Ringargument) fuer Minimiererexistenz —
  Literaturklasse: Monographien und Übersichtsartikel zu konzentrierter Kompaktheit und
  zu Minimiererexistenz nichtlinearer Schrödinger-Energiefunktionale (keine Titelerfindung);
* ein Masseerhaltungsargument am kritischen Punkt (§7.2), das die Existenz auch ohne
  strikte Bindung sichert.

Kein Teil des Plans ist exotisch; die Schwelle `Qc` ist endlich und positiv, und die
Behauptungen K1–K5 sind die erwartete Phasenstruktur. **Realistisch fehlen** (Abschnitt 5):
acht bis zehn Lemmafamilien; die vier gewichtigen sind die affine
Profil-Dilatation mit schwacher Kettenregel (L2), die Interpolationskoerzivitaet
in der formalen Messstruktur (L4), die konzentrierte Kompaktheit/Minimiererexistenz
(L8) und der kritische Grenzuebergang (L9). Ein formaler Abschluss ist ohne eine
Sobolev/Transformations-Schicht fuer die `WeakGradient`-Struktur nicht moeglich;
das ist Mehrmonatsarbeit, kein Einzellemma.

---

## 8. Belege

**Befehle (alle am 10.12.2026, als `error`):**

* Hashes der Ziel-/Gate-/Brueckendateien: `sha256sum` ueber
  `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`,
  `SSZExactClosureGate.lean`, `SSZVariationalLogic.lean`, `SSZClosureLogic.lean`,
  `SSZEnergyBridges.lean`, `SSZPotential.lean`, `SSZRegularization.lean` (Werte in Abschnitt 0 und 2).
* Typenabgleich: `grep -in "Threshold\|Flat\|Infimum\|Minimum\|Admissib\|Dilat\|Test\|Binding\|Subadditiv\|Coerc"`
  ueber `SSZ-GM.txt`, `SSZ-Core.txt`, `SSZ-Uhr.txt`, `SSZ-Portal.txt` (Typenverzeichnis 2026-12-10).
* Build je Modul: `bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T01 <Modul>`
  (Optionen `-DwarningAsError=true`; LEAN_PATH gegen `replay-voll-8/bau`).

**SHA-256 der Beweisversuche:**

| Datei | SHA-256 | Endecode |
|---|---|---|
| `beweisversuche/T01/Vorzeichen.lean` | `2944403053b9847282dea2f6e8fddf73b5ade21a199337d6b3f786d1c179bfad` | ENDE 0 |
| `beweisversuche/T01/UntereSchranke.lean` | `1c187de62a7785d10f9695044b5f8ab3e148841153c278b955a8ca871bda907a` | ENDE 0 |
| `beweisversuche/T01/QSkalierung.lean` | `1402e05836c71234eb1f5bf6728325e57c134cf5ac503e241456907df50f182d` | ENDE 0 |
| `beweisversuche/T01/MinimiererBruecke.lean` | `f5d02d48addef2cc98f530d8080ccbacbbc8b374c2d7b393856d25efa920401a` | ENDE 0 |
| `beweisversuche/T01/SchwellenStruktur.lean` | `63338f74543b01d777861979e3641aa21c4329d59a2a61463a594f79bbc7f79b` | ENDE 0 |
| `beweisversuche/T01/Kontrolle.lean` (Vorhandene Kontrolle, kein Beweisversuch) | — | ENDE 1 (`unknown identifier flat_threshold_closed`) |

**Axiombasis je bewiesenem Satz** (aus den `#print axioms`-Zeilen der compile.log-Dateien,
wortgetreu): `[propext, Classical.choice, Quot.sound]` — keine eigenen Axiome, kein
`sorryAx`, fuer alle vierzehn Saetze der fuenf Module.

**Torprotokoll:** `forschung/belege/replay-20261211/logs/SSZ-GM__SSZExactClosureGate.compile.log`,
Zeile 1: `error(lean.unknownIdentifier): Unknown identifier 'flat_threshold_closed'` — das
Haupttor ist und bleibt offen. Keine Aussage dieses Dossiers widerspricht dem.

## 9. Berichtigung nach der unabhängigen Gegenprüfung (2026-12-10 19:41 UTC)

Die Gegenprüfung (`dossiers/gegenpruefung/T01.md`) bestätigte alle sechs Prüfpunkte und beanstandete eine falsche Zeilenangabe in Abschnitt 4: `charge_lower_bound` steht in SSZ-GM.txt bei Zeile 1254 (bei 1271 steht `matter_coercivity`). Die Angabe ist hier berichtigt; Satz und Typ waren richtig. Das Tor bleibt offen: 0 von 9 Zielen geschlossen.
