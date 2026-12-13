# Einzeldossier T06: QuarticPositiveInfimumTarget

Stand: 11. Dezember 2026. **Berichtigt nach der Gegenprüfung (11. Dezember 2026, 07:53 UTC): zwei Prosa-Stellen in
Abschnitt 3.3 und im Vorschlag (L2) in Abschnitt 5; Abschnitt „9. Nachtrag der Koordination nach der Gegenprüfung“ am
Ende; die Statusachsen und der Zähler sind unverändert.**
Bearbeiter: Arbeitskraft T06 (Benutzer `error`).
Bauausgaben: striktes Replay **Lauf 12** (`/home/error/.local/share/lean-pruefung/scratch/replay-voll-12/bau`).
Arbeitsbereich: `/home/error/.local/share/ssz-abdeckung/2026-12-10/t06-bau/`.

## 0. Kopf

| Feld | Wert |
|---|---|
| Ziel-ID | T06 |
| Vollständiger Lean-Name | `SSZPaper.Analytic.QuarticPositiveInfimumTarget` |
| Definition | `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`, Zeilen 163–165 |
| SHA-256 der Zieldatei | `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` |
| Torzeile | `SSZExactClosureGate.lean`, Zeile 18: `#check (quartic_positive_infimum_closed : ∀ p : Parameters, QuarticPositiveInfimumTarget p)`; SHA-256 der Gate-Datei `eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a` |
| Status mathematisch | **REFUTED** (für die formale Zielformulierung, kernel-verifiziert: das formale Infimum ist für jedes `Q` gleich 0, siehe § 3.2). Die *beabsichtigte* H¹-Lesart des Sammeldossiers bleibt nach dessen Beweisplan §§ 8.1–8.2 wahr (CONDITIONAL); sie wird von der formalen Zielformulierung nicht ausgedrückt (Vacuität der Testklasse, § 3.3) |
| Status formal | FULLY_FORMALIZED — die Zielaussage ist als Lean-Prop vollständig definiert, und die Widerlegung `¬ QuarticPositiveInfimumTarget p` ist für beliebiges `p` als kernel-geprüfter Satz übersetzt (`B02_widerlegung.lean`) |
| Verifikation | LEAN_OK für alle 66 Sätze der sechs zählenden Beweisversuchsmodule (Bau gegen Lauf 12, je Satz Axiomabfragezeile, Basen ausschließlich `[propext, Classical.choice, Quot.sound]`, kein `sorryAx`). Kein LEAN_OK/NANODA_OK für die Torzeile: das Tor bleibt zu — und kann für T06 auf diesem Zielformular *nie* schließen, weil die Negation des Ziels bewiesen ist |

Auswirkung auf die Zählung der Kurzanleitung („Stand: 0 von 9 Zielen geschlossen"): T06 ist
nicht geschlossen, sondern **negativ abgeschlossen**: `quartic_positive_infimum_closed` ist
formal unerweislich. Die Vorbehauptung des Sammeldossiers (§ 8.2: positiver Infimumswert bei
beliebiger Ladung) ist für die formale Zielformulierung falsch; die Diskrepanz ist in § 3.3
analysiert.

## 1. Zielaussage

Wörtlich (`SSZAnalyticTargets.lean:163–165`):

```lean
def QuarticPositiveInfimumTarget (p : Parameters) : Prop :=
  ∀ Q > 0, ∃ e > 0,
    SSZPaper.InfimumWitness (quarticFunctional p Q) e
```

mit (`SSZVariationalLogic.lean:15–16`)

```lean
def InfimumWitness {X : Type*} (E : X → ℝ) (e : ℝ) : Prop :=
  (∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e+eps)
```

In mathematischer Schreibweise, alle Quantoren in Reihenfolge:

Für alle `p : Parameters` (mit `0 < m`, `0 < lam`, `lam < m²`, `0 < b`, `0 < G`, `0 < ell`)
und alle reellen Ladungen `Q > 0` existiert ein **strikt positives** `e > 0` mit

1. `e ≤ quarticFunctional p Q u` für alle `u : QuarticDomain p` (untere Schranke), und
2. für alle `ε > 0` existiert `u` mit `quarticFunctional p Q u < e + ε`
   (Approximierbarkeit).

Da `SSZPaper.infimum_witness_unique` (`SSZVariationalLogic.lean:18–29`,
Typliste `SSZ-GM.txt:2661`) die Eindeutigkeit des Zeugen erzwingt, sagt das Ziel: das
Infimum des quartischen Funktionals bei Ladung `Q` ist strikt positiv. Genau das ist im
formalen Modell falsch: das Infimum ist 0 (§ 3.2).

## 2. Vollständige Entfaltung

Alle Zeilenangaben am Quelltext geprüft (11.12.2026).

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `Space` | `Fin 3 → ℝ` (euklidischer Koordinatenraum) | `SSZAnalyticTargets.lean:16` |
| `WeakGradient f g` | Test gegen `ContDiff ℝ ⊤`-Funktionen mit kompaktem Träger; im Modell zu `ContDiff ℝ ω` = reell-analytisch spezifiziert | `SSZAnalyticTargets.lean:20–24` |
| `RealProfile` | Struktur `(f, grad, fL2, gradL2, weak)`: `MemLp f 2`, `MemLp (grad i) 2`, schwache Ableitung | `SSZAnalyticTargets.lean:27–32` |
| `MatterProfile` | zwei reelle Komponenten `re`, `im` | `SSZAnalyticTargets.lean:35–37` |
| `SegmentProfile` | `(y, grad, yL6, gradL2, weak)`: `MemLp y 6`, `MemLp (grad i) 2`, schwache Ableitung | `SSZAnalyticTargets.lean:41–46` |
| `Parameters` | `m, lam, b, G, ell` mit `0 < m`, `0 < lam`, `lam < m²`, `0 < b`, `0 < G`, `0 < ell` | `SSZAnalyticTargets.lean:48–59` |
| `mstar p` | `√(m²−λ)` | `SSZAnalyticTargets.lean:61` |
| `SSZPaper.saturatingPotential m₂ lam b u` | `m₂·u + (lam/b)·log(1+b·u)` | `SSZPotential.lean:10–11` |
| `potential p u` | `saturatingPotential (m²−lam) lam b u` | `SSZAnalyticTargets.lean:63–64` |
| `density f x` | `re.f x² + im.f x²` | `SSZAnalyticTargets.lean:66–67` |
| `normSq f` | `∫ density f` | `SSZAnalyticTargets.lean:75` |
| `matterT f` | `∫ matterGradientSq f`, `matterGradientSq = Σᵢ (re.grad i)² + (im.grad i)²` | `SSZAnalyticTargets.lean:69–76` |
| `fieldGradientSq y x` | `Σᵢ (y.grad i x)²` | `SSZAnalyticTargets.lean:72–73` |
| `weightedNorm f y` | `∫ e^(−4·y.y x) · density f x` (im folgenden `J`) | `SSZAnalyticTargets.lean:80–81` |
| `weightedV p f y` | `∫ e^(−2·y.y x) · potential p (density f x)` (`V_y`) | `SSZAnalyticTargets.lean:82–84` |
| `W2 p y` | `(∫ fieldGradientSq y)/(8πG)` | `SSZAnalyticTargets.lean:85–86` |
| `W4 p y` | `ell²/(8πG) · ∫ e^(2·y.y x) · (fieldGradientSq y x)²` | `SSZAnalyticTargets.lean:87–89` |
| `FlatAdmissible` | `0 < normSq ∧ Integrable ρ ∧ Integrable T-Dichte ∧ Integrable P(ρ)` | `SSZAnalyticTargets.lean:92–95` |
| `GravityAdmissible` | `FlatAdmissible ∧ 0 < J ∧ Integrable e^(−4y)ρ ∧ Integrable e^(−2y)P(ρ) ∧ Integrable ‖∇y‖²` | `SSZAnalyticTargets.lean:97–101` |
| `QuarticAdmissible` | `GravityAdmissible ∧ Integrable e^(2y)·‖∇y‖⁴` | `SSZAnalyticTargets.lean:108–111` |
| `QuarticDomain p` | `{u : MatterProfile × SegmentProfile // QuarticAdmissible p u.1 u.2}` | `SSZAnalyticTargets.lean:129–130` |
| `gravityEnergy p Q f y` | `Q²/(4J) + matterT f + weightedV + W2` | `SSZAnalyticTargets.lean:116–118` |
| `quarticEnergy p Q f y` | `gravityEnergy p Q f y + W4 p y` | `SSZAnalyticTargets.lean:120–122` |
| `quarticFunctional p Q` | `fun u => quarticEnergy p Q u.1.1 u.1.2` | `SSZAnalyticTargets.lean:138–139` |
| `GlobalMinimum E x` | `∀ z, E x ≤ E z` | `SSZVariationalLogic.lean:12–13` |

Potential-Zerlegung (bis zu Mathlib-Objekten): `potential p u = (m²−λ)·u + (λ/b)·log(1+b·u)`
mit den, für das Ziel relevanten, bereits bewiesenen Abschätzungen
`potential_lower` (`SSZPotential.lean:16–23`: `(m²−λ)·u ≤ P(u)` für `u ≥ 0`) und
`potential_upper` (`SSZPotential.lean:25–37`: `P(u) ≤ m²·u`); daraus
`concrete_potential_upper` (`SSZEnergyBridges.lean:35–40`).

## 3. Trivialitäts- und Wahrheitsprüfung

### 3.1 Quantoren, Zeugen, Trivialitäten

- Der Zeuge `e` ist durch `SSZPaper.infimum_witness_unique` eindeutig; das Ziel ist eine
  Aussage über die kanonische Infimumsfunktion `Q ↦ e₄(Q)`. Keine Wahlfreiheit macht es
  trivial.
- `QuarticDomain p` ist **nichtleer** für jedes `p` — das ist jetzt nicht nur
  Konstruktionsbehauptung, sondern kernel-geprüft: `nonempty_quarticDomain`
  (`B01_profil_kollaps.lean`, Satz 51; Konstruktion `collapse p t` für `t = 0`). Das Ziel
  ist also nicht vakuum-falsch.
- Punktmäßig hat jede zulässige Konfiguration strikt positive Energie
  (`A02_strikte_positivitaet.lean`: `0 < quarticFunctional p Q u` für `Q > 0`, aus
  `gravity_energy_strict_positive` + `W4_nonnegative`). Der Fall `e = 0` scheitert also
  nicht an der unteren Schranke — die untere Schranke (1) von `InfimumWitness E 0` ist
  erfüllt.
- Randfälle: `Q ≤ 0` wird vom Ziel nicht gefordert (Quantor `∀ Q > 0`). Die Widerlegung
  gilt sogar stärker: `B01/B02` liefern `InfimumWitness (quarticFunctional p Q) 0` für
  **beliebiges** `Q : ℝ` (`quartic_infimum_zero` hat keine `Q > 0`-Voraussetzung), also
  erst recht für jedes `Q > 0`.

### 3.2 Befund: das formale Infimum ist 0 (kernel-verifiziert)

Kernbeobachtung (Wahrheitsprüfung): Im formalen Modell sind `y.y` und `y.grad`
**entkoppelt**. `WeakGradient` testet gegen reell-analytische Funktionen mit kompaktem
Träger; solche sind identisch 0 (Identitätssatz, `contDiff_omega_iff_analyticOnNhd`),
also gilt `WeakGradient f g` für jedes Paar `(f, g)` — der Befund der Vacuität der
Testklasse (T03-Dossier § 2.4, `T03AnalytischeTests.test_eq_zero`/`weak_zero`; im
T06-Ordner als `test_eq_zero`/`weak_zero_gen` in `B01_profil_kollaps.lean` übernommen
und nachgebaut). Konsequenz: `y.grad` ist ein freies L²-Feld; die Strafterme `W2` und
`W4` sehen nur `y.grad`, nicht aber die Feldtiefe `y.y`.

Damit existiert die folgende, formal konstruierte Kollapsfamilie
(`B01_profil_kollaps.lean`; Tiefe `t : ℝ`):

- Materie: amplitudenskaliertes Zeltprofil `scaledProf t` mit
  `density = amp(t)²·F²` (`F` = Zeltprodukt, stetig, kompakten Träger,
  `F(0) = 1`), `grad = 0`, also `matterT = 0`, und
  `normSq = amp(t)²·∫F² = e^(−3t)`;
- Feld: `well t` mit `y = −t·Θ` und `grad = 0`, wobei `Θ` ein Plateau-Zelt ist
  (`Θ = 1` auf `[-1,1]³ ⊇ supp F`, Träger in `[-2,2]³`). Es gilt
  `MemLp y 6` (`Continuous.memLp_of_hasCompactSupport`), `W2 = W4 = 0`,
  und wegen `supp F ⊆ {Θ = 1}` die punktweise Identität
  `e^(−4·y)·ρ = e^(4t)·ρ` — also
  `weightedNorm = e^(4t)·normSq = e^(4t)·e^(−3t) = e^(t)`,
  und entsprechend `weightedV = e^(2t)·∫P(ρ) ≤ e^(2t)·m²·e^(−3t) = m²·e^(−t)`.

Energiebilanz am Paar (`energy_collapse_le`):

    quarticFunctional p Q (collapse p t) = Q²/(4·e^t) + weightedV + 0 + 0 + 0
                                         = (Q²/4)·e^(−t) + weightedV
                                         ≤ (Q²/4 + m²)·e^(−t) → 0 (t → ∞).

Daraus (`B02_widerlegung.lean`):

- `quartic_functional_arbitrarily_small`: für jedes `ε > 0` gibt es `u` mit
  `quarticFunctional p Q u < ε` (Zeugenwahl `t = log((Q²/4+m²)/ε) + 1`),
- `quartic_functional_nonnegative`: `0 ≤ quarticFunctional p Q u` für alle `u`,
- `quartic_infimum_zero`: `SSZPaper.InfimumWitness (quarticFunctional p Q) 0` für
  jedes `Q : ℝ`,
- `quartic_positive_infimum_target_false`: `¬ QuarticPositiveInfimumTarget p` für
  jedes `p` (aus der Eindeutigkeit des Infimumszeugen),
- `low_energy_lapse_false`: `¬ LowEnergyLapse p Q E0` für jedes `E0 > 0` — das
  Kollapspaar genügt der Energiehypothese und verletzt `(1/4) ≤ e^y` auf der
  Einheitsbox positiven Maßes. Die Prämisse der Bestandsreduktion
  `quartic_positive_infimum_from_lapse` (`SSZEnergyBridges.lean:265–273`) ist also
  unerfüllbar; dasselbe gilt über `morrey_cube_yields_lapse` für
  `MorreyCubeBound p Q C` mit `C = 1/(8·E0)`.

Physikalisch gesprochen: das formale Modell erlaubt ein **kostenloses Tiefbrunnenfeld**
(`y` tief, `grad` null), das die Ladung `Q²/(4J)` über `J = e^(4t)·I` beliebig verdünnt,
während der Preis `V_y = e^(2t)·∫P(ρ)` durch gleichzeitig verdünnte Materie
(`I = e^(−3t)`) unter Kontrolle gehalten wird. Beide Terme fallen wie `e^(−t)`.

### 3.3 Die beabsichtigte Lesart und warum sie anders ausfällt

Das Sammeldossier (§ 8.1 `:529`, § 8.2 `:567`) beweist in der H¹-Lesart die
Morrey-Ungleichung `‖v‖∞³ ≤ (6√3/π)·‖∇v‖₂·‖∇v‖₄²` für `v = (1−e^(y/2))₊` mit
`‖∇v‖₂² ≤ W₂/(4a_G)` und `‖∇v‖₄⁴ ≤ W₄/(16a_Gℓ²)` (a_G = 1/(8πG)); mit
`2√(W₂W₄) ≤ W₂+W₄ ≤ E` folgt `‖v‖∞³ ≤ (3√3·G/ℓ)·E` und bei `E ≤ ℓ/(24√3 G)`
die untere Lapse-Schranke `e^y ≥ 1/4`, mithin per
`gravity_energy_lower_of_lapse` + AM-GM (`SSZPaper.charge_lower_bound`,
`SSZMatterEnergy.lean:14–22`) die Positivität des Infimums. Ich habe diese Kette
punktweise nachgerechnet und bestätigt: im **gekoppelten** Modell (`y.grad` ist tatsächlich
`∇y`) kostet eine Vertiefung der Tiefe `t` wegen des Zusammenwirkens von
`W₂ ≍ t²·(Breite)` und `W₄ ≍ t⁴/(Breite)` im grenzoptimalen Fall `≍ t³` (die Breite hebt sich
heraus) — tiefe Brunnen
sind teuer, der Kollapsweg ist versperrt. Die Vorbehauptung § 8.2 ist in der beabsichtigten
Lesart tragfähig (offene formale Reste: § 5).

Die formale Zielformulierung drückt diese Lesart aber **nicht** aus: wegen der Vacuität
ist `WeakGradient y grad` keine Kopplung. Das Ziel T06 ist damit als formale Aussage
falsch; das Tor kann für T06 auf diesem Zielformular nicht schließen.

### 3.4 Konsequenzen für die Schwesterziele (benannt, dort nicht übersetzt)

- **T07** (`QuarticSmallChargeTarget`): verlangt `∃ e, InfimumWitness ∧ 0 < e ∧ …` — mit
  `quartic_infimum_zero` + Eindeutigkeit ist jeder Zeuge 0, also `0 < e` unerreichbar.
  T07 ist damit formal ebenfalls falsch; bemerkenswert: die Ladungs-Bindungsprämisse der
  T07-Reduktion `quartic_existence_from_compactness`
  (`SSZClosureLogic.lean:203–218`) ist dagegen **wahr** —
  `quartic_binding_trivial` (`B02_widerlegung.lean`) liefert
  `∃ u, quarticFunctional p Q u < m·Q` unconditionally.
- **T08** (`QuarticCompactnessTarget`): über `SSZPaper.minimizing_sequence_from_witness`
  (`SSZClosureLogic.lean:14–39`) existiert zu `e = 0` eine minimierende Folge; die
  geforderte `GlobalMinimum`-Konklusion widerspricht der punktmäßigen strikten
  Positivität (`A02`) via `SSZPaper.minimizer_attains_infimum`
  (`SSZVariationalLogic.lean:31–39`).
- **T09** (`FinitePlateauTarget`): `EStar > 0` mit `InfimumWitness`-Zeugen für alle
  `Q > 0` kollidiert direkt mit der Eindeutigkeit (jeder Zeuge ist 0); die
  `GlobalMinimum`-Klauseln widersprechen `A02`.

### 3.5 Restunsicherheiten

Keine für den formalen Befund: die Widerlegung ist kernel-geprüft. Offen ist nur die
Frage, **welche Zielformulierung gewollt ist** (§ 5, Optionen M1–M3). Zu der
analytischen Nachrechnung in § 3.3 (beabsichtigte Lesart) wäre eine formale
Absicherung nur nach einer Modelländerung sinnvoll; die dort benutzten
Kettenregel- und Hölder-Schritte sind Standard, aber im Repo nicht formalisiert.

## 4. Was in Lean bereits bewiesen ist (Bestand, abgeschrieben aus `SSZ-GM.txt`)

| Satz (Typliste SSZ-GM.txt:Zeile) | Typ (verkürzt) | Beitrag zu T06 |
|---|---|---|
| `SSZPaper.infimum_witness_unique` (:2661) | `InfimumWitness E e → InfimumWitness E d → e = d` | Eindeutigkeit; Kern der Widerlegung |
| `SSZPaper.minimizing_sequence_from_witness` (:305) | `InfimumWitness E e → ∃ seq, MinimizingSequence E e seq` | Folgen-Zeuge aus dem Infimum (für T08-Relevanz) |
| `SSZPaper.charge_lower_bound` (:1254) | `0 < I → m·Q ≤ Q²/(4I) + m²·I` | AM-GM-Kern der koerziven Unterschranken |
| `SSZPaper.Analytic.infimum_witness_from_lower_bound` (:905) | `Nonempty X → (∀ x, a ≤ E x) → ∃ e ≥ a, InfimumWitness E e` | Real-Vollständigkeit: untere Schranke + Nichtleere ⇒ Zeuge; der intendierte Schließweg |
| `SSZPaper.Analytic.flatToQuartic_energy` (:853) | `quarticFunctional p Q (flatToQuartic p f) = flatFunctional p Q f` | Vakuum-Einbettung; `_le_flat`-Vergleiche |
| `SSZPaper.Analytic.flat_functional_coercive` (:858) | `mstar·Q + matterT ≤ flatFunctional p Q f` | Koerzivität auf der Vakuum-Schicht |
| `SSZPaper.Analytic.gravity_energy_strict_positive` (:898) | `0 < Q → GravityAdmissible → 0 < gravityEnergy p Q f y` | Punktpositivität (in `A02` zum quartischen Funktional verlängert) |
| `SSZPaper.Analytic.quartic_functional_gap` (:947) | `LowEnergyLapse p Q E0 → min E0 (mstar·Q/4) ≤ quarticFunctional p Q u` | Lapse-basierte Unterschranke |
| `SSZPaper.Analytic.quartic_functional_positive_bound` (:954) | `0 < Q → 0 < E0 → LowEnergyLapse → ∃ a > 0, a ≤ quarticFunctional p Q u` | gleichmäßige untere Schranke **unter** Lapse-Prämisse |
| `SSZPaper.Analytic.quartic_infimum_le_flat` (:962) | `InfimumWitness quartic e_R → InfimumWitness flat e_F → e_R ≤ e_F` | Vergleich mit dem flachen Infimum |
| `SSZPaper.Analytic.quartic_positive_infimum_from_lapse` (:968) | `Nonempty (QuarticDomain p) → (∀ Q > 0, ∃ E0 > 0, LowEnergyLapse p Q E0) → QuarticPositiveInfimumTarget p` | Bestandsreduktion — Prämisse jetzt formal **widerlegt** (`low_energy_lapse_false`) |
| `SSZPaper.Analytic.quartic_positive_infimum_from_morrey` (:974) | wie oben mit `MorreyCubeBound` | zweite Bestandsreduktion — gleiches Schicksal |
| `SSZPaper.Analytic.two_sided_lapse_from_morrey` (:288), `general_budget_lower_lapse` (:1749), `arbitrary_budget_upper_lapse` (:1739) | Lapse-Schlüsse aus Würfel-/Budgetschranken | bringen Morrey-Eingaben in Lapse-Form; die Würfel selbst sind unerwiesen — und für das formale Modell falsch |
| `SSZPaper.Plateau.plateau_excludes_attainment` (:1877), `concrete_plateau_no_minimum` (:1795) | Ausschluss von Minimierern aus Doppelzeugen | T09-Infrastruktur, hier nur zur Einordnung |

Abgedeckt vom Bestand: Ordnungstheorie der Zeugen, AM-GM, Vakuum-Vergleiche,
Punktpositivität, bedingte Unterschranken. **Nicht** abgedeckt und im formalen Modell
nicht abdeckbar: jede gleichmäßige positive untere Schranke — sie existiert nicht
(§ 3.2). Der intendierte Schließweg (`Nonempty` + Lapse) hat formal eine falsche Prämisse.

## 5. Die Lücke

Für **T06 selbst** gibt es keine offene Lücke mehr: das Ziel ist als formale Aussage
widerlegt (§ 3.2). Was offen bleibt, ist die Entscheidung über die Zielformulierung und —
in der beabsichtigten Lesart — der analytic Rest. Präzise, ausdrücklich **unbewiesene**
Vorschläge:

```lean
-- (L1) Morrey-Kern für glatte kompakte Felder (beabsichtigte Lesart; Sammeldossier § 8.1)
-- UNBEWIESEN — Vorschlag:
theorem morrey_sup_cubed (v : Space → ℝ)
    (hv : ContDiff ℝ ⊤ v) (hcs : HasCompactSupport v) :
    ‖fun x => v x‖_∞ ^ 3 ≤ (6 * Real.sqrt 3 / Real.pi) *
      (∫ x, ‖(fderiv ℝ v x).1‖ ^ 2) ^ (1/2) * ...  -- (M): ‖v‖∞³ ≤ (6√3/π)‖∇v‖₂‖∇v‖₄²
```

```lean
-- (L2) Sobolev-Kettenregel für die Lapse-Testfunktion (beabsichtigte Lesart)
-- UNBEWIESEN — Vorschlag:
theorem lapse_gradient_bound (y : SegmentProfile) (hy : ¬ WeakGradient-Vacuität —
  d. h. in einer gekoppelten Lesart y.grad = ∇y):
  ‖∇(1 - Real.exp (y/2))‖₂² ≤ (1/4)·W2-Anteil, ‖∇(1-e^{y/2})₊‖₄⁴ ≤ W4/(16·a_G·ℓ²)
```

```lean
-- (L3) Modellkorrektur-Optionen, falls T06 in der formalen Lesart wahr werden soll:
-- (M1) Kopplung: QuarticAdmissible um `y.grad = schwache Ableitung von y` erweitern
--      (im aktuellen Testklassen-Kalkül nicht ausdrückbar; erfordert Reparatur von
--      WeakGradient, z. B. Testklasse C_c^∞ statt analytisch);
-- (M2) Kappung: QuarticAdmissible um `−cap ≤ y.y ∧ y.y ≤ 0` erweitern (dann gilt die
--      Bestandsschranke `capped_functional_lower`, `SSZEnergyBridges.lean:162–171`);
-- (M3) Feldterm-Korrektur: W2/W4 mit `e^{−2y}`-Gewichten oder Zusatzterm `∫|∇(e^{y/2})|²`.
```

Schweregrad: (L1)/(L2) sind Standard-Instrumente (Hölder-Kernintegrale, Identität
`v(x) = −(4π)^{-1}∫∇v·(z−x)/|z−x|³`, Trunkierung+Mollifizierung für die Erweiterung,
Kettenregel für Lipschitz-Komposition mit Sobolev-Feldern) — sechs Lemma-Familien analog
zu den T04/T05-Dossiers, aber ohne Einfluss auf das formale Tor, solange die
Zielformulierung unverändert ist. Realistisch ist T06 damit **beendet**; der nächste
Arbeiter sollte T07/T08/T09 auf die formale Falschheit prüfen und die
Zielformulierungsfrage der Koordination vorlegen (§ 7).

## 6. Beweisversuche

Alle Dateien unter `forschung/abdeckung/dossiers/beweisversuche/T06/`; Bau gegen
Replay Lauf 12 (`dossier_bau.sh T06 <Modul>`); zwei Enddurchgänge in
Abhängigkeitsreihenfolge (Kontrolle → A01 → A02 → A03 → A04 → B01 → B02), jedes
Protokoll mit `QUELLE`, sechs `MITMODUL`-Zeilen (alle Geschwister mit aktuellem
SHA-256) und `ENDE 0`. Alle 68 Axiomabfragezeilen der Protokolle (66 eigene Sätze,
dazu in A01 zwei abgefragte Bestandssätze) zeigen
`[propext, Classical.choice, Quot.sound]`; kein `sorryAx`. Die
Register-Selbstprüfung (Auftrag Punkt 4) läuft ohne Befund.

**(a) Neue Teilbeweise:**

1. `B01_profil_kollaps.lean` (SHA-256
   `7fb6fc9bef987290da3fa4090ce121e7f3c3a62a4655b329c21e3c49e83c4c6d`, ENDE 0,
   **51 Sätze**): die Kollapskonstruktion § 3.2 — Vacuität (`test_eq_zero`,
   `weak_zero_gen`), Zelt- und Plateau-Profile, Skalierung mit
   `normSq = e^(−3t)`, Brunnenfeld `well t` mit `W2 = W4 = 0` und
   `weightedNorm = e^(t)`, Admissibilität, Energieabschätzung
   `energy_collapse_le`, `quartic_functional_nonnegative`,
   `quartic_functional_arbitrarily_small`, `nonempty_quarticDomain`.
   Profilinfrastruktur aus den T03-Beweisversuchen übernommen und auf die
   Tiefe `t` angepasst (im Dateikopf ausgewiesen). *(diese Arbeitskraft)*
2. `B02_widerlegung.lean` (SHA-256
   `29358d72bdc5403bc622ef21674cac5b9f88d3175ffc63836409988880b4cd7d`, ENDE 0,
   **4 Sätze**): `quartic_infimum_zero`, `quartic_positive_infimum_target_false`,
   `low_energy_lapse_false`, `quartic_binding_trivial` (§ 3.2, § 3.4).
   *(diese Arbeitskraft)*
3. `A02_strikte_positivitaet.lean` (SHA-256
   `0ab0714f06a111463018750ac3dc6bcaf261a2825c96eda43169d097414da3a0`, ENDE 0,
   **2 Sätze**): `0 < quarticFunctional p Q u` für `Q > 0` und
   `≠ 0` — Punktpositivität ohne gleichmäßige Schranke (die Grenze des Satzes
   ist im Dateikopf ehrlich benannt). *(früherer Arbeiter, von mir am Quelltext
   geprüft und mit Protokoll verifiziert)*
4. `A03_quartische_lapse_schranke.lean` (SHA-256
   `b185c21986c815e99a5361e9afd95677013b7a5dafba950484476d03c68df408`, ENDE 0,
   **2 Sätze**): Verlängerung der Lapse-Unterschranke auf das quartische
   Funktional inkl. `W4 ≥ 0`. *(früherer Arbeiter, verifiziert)*
5. `A04_morrey_balance.lean` (SHA-256
   `315763196f4b81a1ee262e3db2c62bf3b3a4a6421bc67e71093eebcc831d8613`, ENDE 0,
   **5 Sätze**): algebraischer Kern der Morrey-Interpolation
   (`morrey_balance_core`: Zweiskalenbeschränkung `v ≤ c·R^{1/4} + d·R^{−1/2}`
   für alle `R > 0` erzwingt `v³ ≤ (27/4)·c²·d` mit der optimalen Balance;
   Korrektur der Sammeldossier-Konstante 8 → 27/4). *(früherer Arbeiter,
   Endecode 1; drei gescheiterte Zwischenrechnungen von mir am 11.12.2026
   repariert — `eq_div_iff`, einfache `rw`, `field_simp`; Kopfnoten in der
   Datei)*

**(b) Reproduktionen:**

6. `A01_reproduktion_reduktion.lean` (SHA-256
   `e79223d4161aba8e86b1ecdbaf8cf332bf7d91f67aa86bcce73040e54c896ff6`, ENDE 0,
   **2 Sätze**): `reduktion_aus_lapse`, `reduktion_aus_morrey` — eigenständiger
   Nachbau der beiden Bestandsreduktionen
   `quartic_positive_infimum_from_lapse/_morrey`; der Dateikopf benennt
   ehrlich, dass beide an unproven Prämissen hängen, die nach § 3.2 formal
   falsch sind. *(früherer Arbeiter, verifiziert)*

**(c) Gescheitert:** keine Datei in diesem Zustand; der einzige gescheiterte
Versuch (A04, Endecode 1, vier Fehlerstellen: `unsolved goals` in `h1`, Typmismatch
`eq_div_of_mul_eq'`, doppelte `rw` in `hzz`, unvollständiges `field_simp` in `hfin`)
ist repariert und steht als (a)-Nr. 5.

**Nicht gezählt:** `Kontrolle.lean` (SHA-256
`408951fbbd47cb195d40b1836124cc587acc3f5648885ff89ba0fe3391746669`, ENDE 0,
keine Sätze) — Umgebungskontrolle mit `#check`-Katalog und wörtlicher
Ziel-Restatement.

**Nicht versucht (ehrlich):** die formale Übersetzung der beabsichtigten Lesart
(erfordert eine Modelländerung, verboten: nichts unter `forschung/ssz/` verändern);
formale Widerlegungen von T07/T08/T09 als eigene Dossiers (nur benannt, § 3.4).

## 7. Mathematische Einschätzung

**Für die formale Zielformulierung (die für das Tor zählt):** REFUTED, abschließend.
Das quartische Funktional, wie es in `SSZAnalyticTargets.lean` steht, hat für jedes
`Q` das Infimum 0; die Ursache ist die Entkopplung von Feld und Feldgradient
(die Vacuität der analytischen Testklasse). Dies ist kein Grenzfall und keine
Abschwächung: es gilt für alle `p : Parameters` und alle `Q > 0`.

**Für die beabsichtigte H¹-Lesart:** das Ziel ist nach Sammeldossier §§ 8.1–8.2 wahr
(CONDITIONAL auf die Standardsätze; meine Nachrechnung in § 3.3 bestätigt die
W₂/W₄-Balance als Tragfrequenz der Lapse-Schranke). Literaturklasse: die in den
T04/T05-Dossiers genannten Monographien und Artikelklassen zur direkten Methode der
Variationsrechnung und zu Morrey-Interpolationen — ohne Titelerfindung.

**Entscheidungsbedarf (nächste Schritte):** (i) Wenn die Koordination an der
formalen Zielformulierung festhält, ist T06 als REFUTED zu führen und die
Schwesterziele T07/T08/T09 entsprechend zu prüfen (§ 3.4 gibt die Argumente).
(ii) Wenn die beabsichtigte Physik gelten soll, braucht `QuarticAdmissible` eine
Kopplung oder Kappung (Optionen M1–M3 in § 5); danach wäre T06 über die
Bestandsreduktion `quartic_positive_infimum_from_lapse` mit nichtleerer Domäne
(`nonempty_quarticDomain` steht schon) und dem Lapse-Beweis (L1/L2) zu schließen.

## 8. Belege

Befehle (alle am 11.12.2026 als `error`):

```bash
sha256sum forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean \
          forschung/ssz/gesamtmanuskript/SSZExactClosureGate.lean
# be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5
# eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a
WERK=/home/error/.local/share/ssz-abdeckung/2026-12-10/t06-bau \
REPLAY=/home/error/.local/share/lean-pruefung/scratch/replay-voll-12/bau \
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T06 <Modul>
# fuer Modul in { Kontrolle, A01_reproduktion_reduktion, A02_strikte_positivitaet,
#                 A03_quartische_lapse_schranke, A04_morrey_balance,
#                 B01_profil_kollaps, B02_widerlegung }  — zwei Durchgaenge
sha256sum forschung/abdeckung/dossiers/beweisversuche/T06/*.lean
grep -n "quartic_positive_infimum_closed" \
  forschung/ssz/gesamtmanuskript/SSZExactClosureGate.lean   # Torzeile :18
# Torprobe (Arbeitsbereich, nur lesend):
#   LEAN_PATH=<lauf12-bau>:<mathlib-pakete> lean SSZExactClosureGate.lean
#   => error(lean.unknownIdentifier): Unknown identifier `quartic_positive_infimum_closed`
#      an SSZExactClosureGate.lean:18:8 (samt den sieben uebrigen Tor-Bezeichnern)
python3 -IB - <<EOF   # Registre-Selbstpruefung (Auftrag Punkt 4)
import runpy, shutil, tempfile
from pathlib import Path
r = runpy.run_path('tools/build_research_register.py')
tmp = Path(tempfile.mkdtemp(prefix='t06-regel-'))
shutil.copytree('forschung/abdeckung/dossiers/beweisversuche/T06', tmp / r['VERSUCHE'])
v = pruefen = r['beweisversuche']
v = pruefen(tmp)
axiomtest = r['versuchsaxiome']
liste = r['load_liste']
print(v)
print(axiomtest(v, set(liste()['axiome']), tmp))
EOF
# => Register-Selbstpruefung: alle 7 Dateien ENDE 0; Saetze: A01:2, A02:2, A03:2,
#    A04:5, B01:51, B02:4, Kontrolle:0
```

SHA-256 und Endecodes der Beweisversuche:

| Datei | SHA-256 | Endecode | Einstufung |
|---|---|---|---|
| `beweisversuche/T06/Kontrolle.lean` | `408951fbbd47cb195d40b1836124cc587acc3f5648885ff89ba0fe3391746669` | 0 | zählt nicht |
| `beweisversuche/T06/A01_reproduktion_reduktion.lean` | `e79223d4161aba8e86b1ecdbaf8cf332bf7d91f67aa86bcce73040e54c896ff6` | 0 | (b), früherer Arbeiter, verifiziert |
| `beweisversuche/T06/A02_strikte_positivitaet.lean` | `0ab0714f06a111463018750ac3dc6bcaf261a2825c96eda43169d097414da3a0` | 0 | (a), früherer Arbeiter, verifiziert |
| `beweisversuche/T06/A03_quartische_lapse_schranke.lean` | `b185c21986c815e99a5361e9afd95677013b7a5dafba950484476d03c68df408` | 0 | (a), früherer Arbeiter, verifiziert |
| `beweisversuche/T06/A04_morrey_balance.lean` | `315763196f4b81a1ee262e3db2c62bf3b3a4a6421bc67e71093eebcc831d8613` | 0 | (a), früherer Arbeiter (Endecode 1), von mir repariert |
| `beweisversuche/T06/B01_profil_kollaps.lean` | `7fb6fc9bef987290da3fa4090ce121e7f3c3a62a4655b329c21e3c49e83c4c6d` | 0 | (a), diese Arbeitskraft |
| `beweisversuche/T06/B02_widerlegung.lean` | `29358d72bdc5403bc622ef21674cac5b9f88d3175ffc63836409988880b4cd7d` | 0 | (a), diese Arbeitskraft |

Axiombasen: alle 68 in den Protokollen abgefragten Sätze (66 eigene, 2
Bestandssätze in A01) zeigen `[propext, Classical.choice, Quot.sound]`; die
Zählung `grep -c` ergab 68 Zeilen mit dieser Basis und 0 abweichende. Kein
`sorryAx`, kein `axiom`, kein `native_decide`, kein `set_option` über 2 000 000
Heartbeats hinaus.

## 9. Nachtrag der Koordination nach der Gegenprüfung

Stand: 11. Dezember 2026, 07:53 UTC (`date -u`). Anlass: die Gegenprüfung `gegenpruefung/T06.md` (Urteil
FEHLERHAFT, zwei kleine Beanstandungen; die Widerlegung selbst BESTÄTIGT). Beide Beanstandungen wurden vor der
Berichtigung selbst nachgeprüft — am Quelltext `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean:85–89`
(`W2 = (∫ fieldGradientSq)/(8πG)` ohne ℓ-Faktor; `W4 = ℓ²/(8πG)·∫ e^(2·y.y)·(fieldGradientSq)²`), am
Sammeldossier `hintergrund/ACHT_HAUPTVERPFLICHTUNGEN_BEWEISDOSSIER.md:575` (`‖∇u‖₄² ≤ ¼·√(W₄/(a_Gℓ²))`) und durch
Nachrechnung der Kette (Prosa, nicht formalisiert): `∇v = −½·e^{y/2}·∇y`, also
`‖∇v‖₄⁴ = (1/16)·∫ e^{2y}·|∇y|⁴ = W₄/(16·a_G·ℓ²)` und `‖∇v‖₂² ≤ (1/4)·∫|∇y|² = W₂/(4·a_G)`; damit
`‖v‖∞³ ≤ (6√3/π)·½√(W₂/a_G)·¼√(W₄/(a_Gℓ²)) = (6√3·G/ℓ)·√(W₂W₄) ≤ (3√3·G/ℓ)·E`, und `E ≤ ℓ/(24√3·G)` ergibt
`‖v‖∞³ ≤ 1/8`, `‖v‖∞ ≤ 1/2`, `e^y ≥ 1/4`. Beide Beanstandungen treffen zu; es gibt keinen Eintrag „STEHT
LASSEN“. Die Zahl „66 eigene Sätze“ und die Bewertung der Beweisversuche sind nicht betroffen.

**Unverändert bleiben** die Status auf den drei Achsen (mathematisch REFUTED für die formale Zielformulierung /
formal FULLY_FORMALIZED / LEAN_OK je Satz, kein LEAN_OK fürs Tor), der Zähler „0 von 9 Zielen geschlossen“ und
alle Beweisversuchsdateien samt Protokollen (keine `.lean`-Datei geändert, keine Nacharbeit vom Protokoll verlangt).

| Nr. | Was stand | Was steht jetzt | Beleg |
|---|---|---|---|
| 1 | Abschnitt 3.3: `‖∇v‖₄⁴ ≤ W₄/(16a_G)`; Abschnitt 5, Vorschlag (L2): `≤ W4/(16·a_G)` | `‖∇v‖₄⁴ ≤ W₄/(16a_Gℓ²)`; `≤ W4/(16·a_G·ℓ²)` | `SSZAnalyticTargets.lean:87–89`; Sammeldossier `:575`; Nachrechnung oben |
| 2 | Abschnitt 3.3: „im grenzoptimalen Fall `≍ t³·R`“ | „im grenzoptimalen Fall `≍ t³` (die Breite hebt sich heraus)“ | aus den im selben Satz angegebenen Skalierungen `W₂ ≍ t²·(Breite)`, `W₄ ≍ t⁴/(Breite)`: `2√(W₂W₄) ≍ t³` |

**Unabhängige Bestätigung der Widerlegung.** Die Gegenprüferin hat mit eigener Sonde (nur Import `SSZPaperAll`,
eigenes Konstrukt, eigene Beweistexte; Datei `sonde_widerlegung.lean` im Arbeitsbereich `gegenpruefung-t06/`,
SHA-256 `95d3e55246397e7d9031bd02b95d8bc7721ec0d116f2f3a13f724ae71d97b3e1`) den Satz `gp6_ziel_falsch :
¬ SSZPaper.Analytic.QuarticPositiveInfimumTarget p` bewiesen (ENDE 0 gegen Lauf 12). Die Koordination hat diese
Datei am 11. Dezember 2026 von 07:43:58 bis 07:44:02 UTC (`date -u`) unverändert (gleicher SHA-256) gegen die
Bauausgaben von Lauf 13 neu übersetzt (`-DwarningAsError=true`): ENDE 0; die sechs abgefragten Sätze
(`gp6_test_null`, `gp6_schwach_null`, `gp6_ziel_falsch`, `gp6_infimum_zeuge_null`, `gp6_nonempty`, `gp6_E_klein`)
mit Axiombasis `propext, Classical.choice, Quot.sound`, kein `sorryAx`. Die Sonde liegt außerhalb des Repos; der
in diesem Repo liegende, wiederverwendbare Beweis der Widerlegung ist `B02_widerlegung.lean` (Abschnitt 6).

**Stand der Schwesterziele (zu Abschnitt 3.4; 11. Dezember 2026, 07:56 UTC).** T07 ist ebenfalls formal
widerlegt: die Gegenprüfung von T07 (`gegenpruefung/T07.md`) beweist mit eigener Sonde `sonde_T07_falsch :
¬ QuarticSmallChargeTarget p` (ENDE 0, Standardaxiome). Die Koordination hat diese Sonden am 11. Dezember 2026
unverändert gegen die Bauausgaben von Lauf 13 neu übersetzt (`-DwarningAsError=true`; Arbeitsbereich
`koordination-t07-nachrechnung/`): `B01_profil_kollaps` (SHA-256 wie oben, ENDE 0, 51 Axiomzeilen, 07:54:50–
07:54:55 UTC), `sonde_a` (SHA-256 `d6d511511d8a1662d14c476552893603426d2a3d2895d530ff20e8e62bf8c16a`, ENDE 0,
2 Sätze), `sonde_c` (SHA-256 `ae61443f2b753d3f4b95e03e70cc89d563c198d33715240da8751baec79eaa2a`, ENDE 0, 3 Sätze,
07:54:59–07:55:02 UTC) und `sonde_l1` (SHA-256
`3067472facd1c7e99d9c345261b9674e81f128915c9988e6a21cfc75ef3327a3`; im ersten Versuch ENDE 1, weil die
Koordination seine zwei Voraussetzungen `T03AnalytischeTests` und `T03ProfilBasis` nicht gebaut hatte; nach ihrem
Bau ENDE 0, 07:55:30–07:55:41 UTC) — alle Axiomzeilen `propext, Classical.choice, Quot.sound`, kein `sorryAx`.
T08 und T09 sind weiterhin nur in Prosa argumentiert (Abschnitt 3.4); ihre formalen Widerlegungen stehen aus und
werden hier nicht behauptet.
