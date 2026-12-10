# Einzeldossier T04 — FlatCompactnessTarget

## 0. Kopf

| Feld | Wert |
|---|---|
| Ziel-ID | **T04** |
| Vollständiger Lean-Name | `SSZPaper.Analytic.FlatCompactnessTarget` |
| Definition | `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`, Zeile 197 |
| SHA-256 der Definitionsdatei | `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` |
| Torzeile im Gate | `SSZExactClosureGate.lean`, Zeile 14: `#check (flat_compactness_closed : ∀ p : Parameters, FlatCompactnessTarget p)`; SHA-256 der Gate-Datei `eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a` |
| Status mathematisch | **OPEN** (kein vollständiger Beweis; plausibel wahr im gebundenen Bereich nach dem Standardapparat der Konzentrations-Kompaktheit — siehe Abschnitt 7) |
| Status formal | **PARTIALLY_FORMALIZED** (Zielaussage und alle Hilfsdefinitionen sind exakt in Lean formuliert; die Brücke `flat_minimum_from_compactness` ist bewiesen; alle PDE-Kernlemmata fehlen) |
| Verifikation | **LEAN_OK** für die 11 in diesem Dossier neu übersetzten Teilsätze (Abschnitt 6) und für die bereits vorhandenen Brückensätze laut Typliste `SSZ-GM.txt`; das Tor selbst kompiliert **nicht** (Negativkontrolle in `Kontrolle.compile.log`: `unknownIdentifier`). NANODA-Basis wurde in diesem Dossier nicht geprüft. |
| Geschlossen? | **Nein.** Stand bleibt: 0 von 9 Zielen geschlossen. Das Dossier liefert 11 neue Teilbeweise, aber keinen Torbeweis. |

Hinweis zur Statuswahl „OPEN“ statt „CONDITIONAL“: Die Aussage enthält keine
postulierten Hypothesen; sie ist ein eigenständiges analytisches Theorem über das
flache Funktional. Es liegt kein abgeschlossener Beweis (auch nicht in
Vorbehauptungen außerhalb des Lean-Kernels) vor, deshalb nicht PROVEN_ANALYTIC
und nicht CONDITIONAL. REFUTED ist ausgeschlossen (Abschnitt 3: keine
gefundene Widerlegung; die bekannten Gegenbeispiel-Familien — Verdünnung,
Drift — sind durch die Prämissen `e < p.m*Q` bzw. die Verschiebung
`shift` abgedeckt).

## 1. Zielaussage

### Wörtlich in Lean (SSZAnalyticTargets.lean, Zeilen 193–204, 197)

```lean
def MinimizingSequence {X : Type*} (E : X → ℝ) (e : ℝ) (seq : ℕ → X) : Prop :=
  SSZPaper.InfimumWitness E e ∧
  Filter.Tendsto (fun n => E (seq n)) Filter.atTop (nhds e)

def FlatCompactnessTarget (p : Parameters) : Prop :=
  ∀ Q > 0, ∀ e < p.m*Q, ∀ seq : ℕ → FlatDomain p,
    MinimizingSequence (flatFunctional p Q) e seq →
    ∃ (f : FlatDomain p) (index : ℕ → ℕ) (shift : ℕ → Space),
      StrictMono index ∧ SSZPaper.GlobalMinimum (flatFunctional p Q) f ∧
      Filter.Tendsto
        (fun n => matterDistanceSq (seq (index n)).1 f.1 (shift n))
        Filter.atTop (nhds 0)
```

### Mathematische Schreibweise

Sei `p` fest (mit `0 < m`, `0 < lam`, `lam < m²`, `0 < b`, `0 < G`, `0 < ell`),
`m_* = √(m² − lam)`, `Space = Fin 3 → ℝ` (euklidischer Koordinatenraum),
`E_Q⁰(f) = Q²/(4‖f‖₂²) + ‖∇f‖₂² + ∫ P(|f|²)` das flache Funktional auf der
zulässigen Klasse

```
FlatDomain(p) = { f ∈ H¹(R³; C) \ {0} : ‖f‖₂² > 0, Integrierbarkeit von
                  |f|², |∇f|², P(|f|²) }.
```

Behauptet wird für **alle** `p : Parameters`:

```
∀ Q > 0, ∀ e < m·Q, ∀ (f_n)_n ⊆ FlatDomain(p)
  [ (e ≤ E_Q⁰(f) ∀ f) ∧ (∀ε>0 ∃f: E_Q⁰(f) < e+ε) ∧ E_Q⁰(f_n) → e ]  ⇒
∃ f ∈ FlatDomain(p), ∃ (k_n)_n streng monoton wachsend, ∃ (a_n)_n ⊆ ℝ³:
   (i)   f ist globaler Minimierer: E_Q⁰(f) ≤ E_Q⁰(z) für alle z,
   (ii)  ‖ τ_{a_n}(f_{k_n}) − f ‖²_{H¹} → 0,  n → ∞,
         ausgedrückt als matterDistanceSq(f_{k_n}, f, a_n) → 0.
```

Die Quantorenreihenfolge ist exakt: `∀ Q > 0`, dann `∀ e < m·Q`, dann
`∀ seq`, dann die Minimierungsprämisse, dann `∃ f`, `∃ index` (streng
monoton), `∃ shift` — Konjunktion aus `StrictMono index`,
`GlobalMinimum` und der `Tendsto … (nhds 0)`-Aussage.

## 2. Vollständige Entfaltung

Alle Pfadangaben relativ zu `forschung/ssz/gesamtmanuskript/`.

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `Space` | `abbrev Space := Fin 3 → ℝ` (Koordinaten-R³, Produkt-Lebesgue-Maß = `volume`) | SSZAnalyticTargets.lean:16 |
| `WeakGradient f g` | Schwache Ableitung getestet gegen kompakt getragene C^∞-Funktionen (`ContDiff ℝ ⊤`, `HasCompactSupport`), Integrale über `volume` | SSZAnalyticTargets.lean:20 |
| `RealProfile` | reelles H¹-Profil: `f : Space → ℝ` mit `MemLp f 2 volume`, drei Gradientenkomponenten in L², `WeakGradient` | SSZAnalyticTargets.lean:27 |
| `MatterProfile` | `re`, `im : RealProfile` (komplexes Feld als Paar) | SSZAnalyticTargets.lean:35 |
| `Parameters` | `m, lam, b, G, ell : ℝ` mit `0 < m`, `0 < lam`, `lam < m²`, `0 < b`, `0 < G`, `0 < ell` | SSZAnalyticTargets.lean:48 |
| `mstar p` | `√(m² − lam)` | SSZAnalyticTargets.lean:61 |
| `potential p u` | `SSZPaper.saturatingPotential (m²−lam) lam b u = m_*²·u + (lam/b)·log(1+b·u)` | SSZAnalyticTargets.lean:63; SSZPotential.lean:10 |
| `density f x` | `f.re.f x² + f.im.f x²` (= \|f(x)\|²) | SSZAnalyticTargets.lean:66 |
| `matterGradientSq f x` | `Σ i, ((f.re.grad i x)² + (f.im.grad i x)²)` (= \|∇f(x)\|²) | SSZAnalyticTargets.lean:69 |
| `normSq f` | `∫ x, density f x` (= ‖f‖₂²) | SSZAnalyticTargets.lean:75 |
| `matterT f` | `∫ x, matterGradientSq f x` (= ‖∇f‖₂²) | SSZAnalyticTargets.lean:76 |
| `matterV p f` | `∫ x, potential p (density f x)` | SSZAnalyticTargets.lean:77 |
| `FlatAdmissible p f` | `0 < normSq f ∧ Integrierbarkeit von density, matterGradientSq, potential ∘ density` | SSZAnalyticTargets.lean:92 |
| `flatEnergy p Q f` | `Q²/(4·normSq f) + matterT f + matterV p f` | SSZAnalyticTargets.lean:113 |
| `FlatDomain p` | `{ f : MatterProfile // FlatAdmissible p f }` (Subtyp) | SSZAnalyticTargets.lean:124 |
| `flatFunctional p Q` | `fun f => flatEnergy p Q f.1` auf `FlatDomain p` | SSZAnalyticTargets.lean:132 |
| `matterDistanceSq f g a` | `∫ x, ((f.re.f (x+a) − g.re.f x)² + (f.im.f (x+a) − g.im.f x)²) + ∫ x, Σ i, ((f.re.grad i (x+a) − g.re.grad i x)² + (f.im.grad i (x+a) − g.im.grad i x)²)` — Quadrat des H¹-Abstands von `τ_a f` zu `g` | SSZAnalyticTargets.lean:175 |
| `MinimizingSequence E e seq` | `InfimumWitness E e ∧ Tendsto (fun n => E (seq n)) atTop (nhds e)` | SSZAnalyticTargets.lean:193 |
| `FlatCompactnessTarget p` | siehe Abschnitt 1 | SSZAnalyticTargets.lean:197 |
| `GlobalMinimum E x` | `∀ z, E x ≤ E z` | SSZVariationalLogic.lean:12 |
| `InfimumWitness E e` | `(∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e + eps)` | SSZVariationalLogic.lean:15 |
| `saturatingPotential m2 lam b u` | `m2·u + lam/b·log(1+b·u)` (das „sättigende“ Potential; hier mit `m2 = m² − lam = m_*²`) | SSZPotential.lean:10 |

Mathlib-Objekte, auf denen die Entfaltung endet: `MemLp`, `AEStronglyMeasurable`,
`MeasureTheory.integral` (Lebesgue-Integral über `MeasureTheory.volume` auf
`Fin 3 → ℝ`), `Filter.Tendsto`, `Filter.atTop`, `nhds`, `StrictMono`,
`Integrable`, `ContDiff`, `HasCompactSupport`, `Real.log`.

## 3. Trivialitäts- und Wahrheitsprüfung

**(3.1) Für welche `Q` ist die Aussage vakuum-wahr?** Der Infimumswert eines
Funktionals ist eindeutig (`SSZPaper.infimum_witness_unique`,
SSZVariationalLogic.lean:18). Nach dem Beweisprogramm des Sammeldossiers
(§2.1, §7.1) ist `e₀(Q) = m·Q` für `Q ≤ Q_c` (keine Bindung) und `e₀(Q) < m·Q`
für `Q > Q_c`. Damit gilt:

- Für `Q` mit `e₀(Q) = m·Q` (unterkritische Phase): es gibt **kein**
  `e < m·Q` mit `InfimumWitness (flatFunctional p Q) e` (Eindeutigkeit), also
  keine minimierende Folge zu einem solchen `e`. Die Prämisse ist für jedes
  `e < m·Q` unerfüllbar; die Quantifikation ist **vakuum-wahr**.
- Für `Q` mit `e₀(Q) < m·Q` (gebundene Phase): für `e = e₀(Q)` ist die Prämisse
  nichtleer und echt; für jedes andere `e < m·Q` ist sie leer.

Das Ziel ist also **genau in der gebundenen Phase echt** und sonst vakuum.
Das ist keine Schwäche, sondern die intendierte Formulierung: Das
Sammeldossier (§7.2) erklärt ausdrücklich, dass Kompaktheit am kritischen
Punkt `e = m·Q` **falsch** ist (die Verdünnungsfamilie ist dort minimierend
ohne stark konvergenten verschobenen Grenzwert). Die Prämisse `e < p.m*Q`
schließt genau diesen Fall aus — die Formulierung ist korrekt geschnitten.

**(3.2) Leerheit durch keine minimierende Folge?** Für festes gebundenes `Q`
existieren minimierende Folgen zum Infimumswert, sobald
`InfimumWitness (flatFunctional p Q) e₀` gilt: das beweist
`SSZPaper.minimizing_sequence_from_witness` (SSZClosureLogic.lean:14). Umgekehrt
existiert für jedes gebundene `Q` ein Infimumswert `e ≥ m_*·Q`, sofern
`FlatDomain p` nichtleer ist (`SSZPaper.Analytic.flat_infimum_lower`,
Typliste SSZ-GM.txt:863). **Achtung:** Kein Satz in den Typlisten beweist
`Nonempty (FlatDomain p)` (es gibt nur `vacuum_gravity_admissible`, das ein
`f : FlatDomain p` als *Eingabe* braucht). Die Nichtleerheit der zulässigen
Klasse ist formal offen; wäre sie verletzt, würde `∀ seq : ℕ → FlatDomain p`
vakuum (es gibt keine Funktion aus ℕ in einen leeren Typ). Das Ziel braucht die
Nichtleerheit nicht als Hypothese — die Formulierung ist davon unabhängig.

**(3.3) Ist `matterDistanceSq` ein Abstandsmaß?** **Nein**, und das ist im
Ziel auch nicht behauptet. Es ist die Quadratsumme aus L²-Wertdifferenz und
L²-Gradientdifferenz, also `‖τ_a f − g‖²_{H¹}`:

- **Keine Dreiecksungleichung** ohne Wurzel; es ist kein Metrik-Abstand,
  sondern ein Quadratabstand. Konvergenz gegen 0 ist genau starke H¹-Konvergenz
  nach Verschiebung.
- **Positivität** (`0 ≤ matterDistanceSq f g a`): bewiesen in diesem Dossier
  (`T04Distance.lean`).
- **Symmetrie**: bei `a = 0` symmetrisch (`matterDistanceSq f g 0 =
  matterDistanceSq g f 0`, bewiesen); allgemeiner gilt nach Variablenwechsel
  `‖τ_{−a} g − f‖² = ‖τ_a f − g‖²`, d.h. „Symmetrie“ nur mit gekipptem
  Vorzeichen von `a` — dieses Lemma wurde hier **nicht** formalisiert.
- **Verschiebungsinvarianz**: `matterDistanceSq (τ_a f, τ_a g, 0) =
  matterDistanceSq (f, g, a)` ist die richtige Formel; sie erfordert die
  Konstruktion verschobener Profile (Strukturebene) und wurde hier nur auf
  Integrandenebene behandelt (`T04Invariance.lean`: alle drei Integrale, aus
  denen die Energie besteht, sind verschiebungsinvariant).
- **Wohldefiniertheit**: Für Profile aus `FlatDomain` sind alle Integranden
  wirklich integrabel (Differenz zweier L²-Funktionen ist L²; Translation erhält
  L²), also entsteht die Mathlib-Konvention „Integral = `.toReal` von ∫⁻, also
  0 bei Nichtintegrierbarkeit“ hier nicht als Fehlquelle. Auf Nullmengen sind
  die Integrale unempfindlich: a.e. gleiche Repräsentanten geben denselben
  Wert von `matterDistanceSq`.

**(3.4) Ist die H¹-Konvergenzaussage nach Verschiebung realistisch?**
Für den abgedeckten Bereich (`e < m·Q`, d.h. gebundene Phase) ja: das ist der
Standard-Kompaktheitssatz der Konzentrations-Kompaktheit — Vanishing aus
Energiegründen ausgeschlossen, Dichotomy durch strikte Subadditivität
ausgeschlossen, Tightness erzwingt nach Verschiebung schwache H¹-Teilfolgen mit
starkem L²- und (wegen schwacher Unterhalbstetigkeit plus Energiekonvergenz)
starkem Gradientenabschluss. Die Stärke „auch die Gradienten“ ist im
Sammeldossier §6 Teil des Programms (uniforme Konvexität der L²-Räume). Am
kritischen Wert `e = m·Q` ist die Aussage **bewusst nicht** enthalten und wäre
auch falsch (Verdünnungsfamilie, Sammeldossier §7.2).

**(3.5) Weitere geprüfte Stellen**

- **ℚ versus ℝ:** alle Ladungs- und Energiegrößen sind `ℝ`; die Quantifikation
  `∀ Q > 0` läuft über ℝ. Kein Abzählbarkeitsproblem.
- **Randfall `Q → 0`:** `flat_functional_coercive` liefert
  `E ≥ m_*·Q + matterT`; für kleine Q ist die Bindungsmenge nach Sammeldossier
  §7.1 leer, Aussage vakuum (siehe 3.1).
- **`e` könnte negativ sein?** Nein: jeder Infimumswert ist ≥ `m_*·Q > 0`
  (beweisbar aus `flat_functional_coercive`; hier als Teilbeweis in
  `T04Boundedness.lean` formalisiert: `minimizing_infimum_ge_mstarQ`).
- **Zusatzstärke des Schlussteils:** Das Ziel verlangt `GlobalMinimum` — es ist
  also mindestens so stark wie Minimiererexistenz in der gebundenen Phase. Das
  ist beabsichtigt: `SSZPaper.Analytic.flat_minimum_from_compactness`
  (SSZClosureLogic.lean:175) benutzt genau diese Schlussklausel.
- **Möglicherweise zu schwach/stark?** Eher zu stark als zu schwach: die
  Aussage über *jede* minimierende Folge (nicht nur radial ausgewählte) ist der
  harte Teil; das Sammeldossier (§5) trägt dem Rechnung. Eine echte Schwäche
  wurde nicht gefunden: die doppelte Quantifikation über `e` ist durch die
  Infimumswert-Eindeutigkeit harmlos, und `StrictMono index` ist durch
  Umindizierung aus jeder unendlichen Teilfolge gewinnbar.

**Zusammenfassung:** Keine Widerlegung gefunden. Die Formulierung ist im
gebundenen Bereich der richtige Standardkompaktheitssatz, sonst vakuum; der
kritische Punkt ist korrekt ausgeschlossen; `matterDistanceSq` ist kein
Metrik-Abstand, sondern ein Quadrat-H¹-Abstand, was die Aussage
„Tendsto … (nhds 0)“ mathematisch korrekt macht.

## 4. Was in Lean bereits bewiesen ist

Alle Namen sind aus der Typliste `SSZ-GM.txt` abgeschrieben (Pfad
`/home/error/.local/share/ssz-abdeckung/2026-12-10/lean/typen/SSZ-GM.txt`);
Zeilenangaben dort. Axiombasis aller gelisteten Sätze:
`[propext, Classical.choice, Quot.sound]`.

| Satz (vollständiger Name) | Typ (Kurzform) | Beitrag zu T04 |
|---|---|---|
| `SSZPaper.minimizing_sequence_from_witness` (Zeile 305) | `InfimumWitness E e → ∃ seq, MinimizingSequence E e seq` | Existenzschicht der Sequenz-Prämisse |
| `SSZPaper.infimum_witness_unique` (2661) | zwei Infimumswerte sind gleich | Eindeutigkeit; Vakuum-Argument in 3.1 |
| `SSZPaper.minimizer_attains_infimum` (2669) | `InfimumWitness E e → GlobalMinimum E x → E x = e` | Endschicht: Minimierer erreicht den Infimumswert |
| `SSZPaper.collapse_no_global_minimum` (2643) | positives Funktional mit Folgen gegen 0 hat kein Minimum | negativer Baustein (unterkritische Phase), hier nicht direkt benutzt |
| `SSZPaper.matter_coercivity` (1271) | `m·Q ≤ energyParts Q I T V` bei `V ≥ m²·I` | skalares Koerzivitätsmuster |
| `SSZPaper.Analytic.flat_functional_coercive` (858) | `mstar p * Q + matterT ↑f ≤ flatFunctional p Q f` | untere Energieschranke; Kern der Beschränktheitsrechnung (von T04Boundedness benutzt) |
| `SSZPaper.Analytic.flat_infimum_lower` (863) | `Nonempty (FlatDomain p) → ∃ e ≥ mstar p * Q, InfimumWitness (flatFunctional p Q) e` | Nichtleerheit des zulässigen e-Intervalls `[m_*Q, mQ)` |
| `SSZPaper.Analytic.infimum_witness_from_lower_bound` (905) | `Nonempty X → (∀ x, a ≤ E x) → ∃ e ≥ a, InfimumWitness E e` | generische Infimumkonstruktion |
| `SSZPaper.Analytic.flat_integrated_lower` (869) | `FlatAdmissible p f → mstar p ^ 2 * normSq f ≤ matterV p f` | Potential-untere-Schranke; Kern der Normschicht (benutzt) |
| `SSZPaper.Analytic.flat_integrated_upper` (875) | `FlatAdmissible p f → matterV p f ≤ p.m ^ 2 * normSq f` | Potential-obere-Schranke |
| `SSZPaper.Analytic.matterT_nonnegative` (913) | `0 ≤ matterT f` | benutzt |
| `SSZPaper.Analytic.density_nonnegative` (809) | `0 ≤ density f x` | Punktpositivität der Dichte |
| `SSZPaper.Analytic.concrete_potential_lower / _nonnegative / _upper` (796/801/805) | punktweise `m_*²u ≤ potential p u ≤ m²u` für `u ≥ 0` | Potentialgrenzen |
| `SSZPaper.Analytic.mstar_positive` (928), `SSZPaper.Analytic.mstar_square` (932) | `0 < mstar p`, `mstar p ^ 2 = p.m ^ 2 - p.lam` | benutzt |
| `SSZPaper.Analytic.flat_minimum_from_compactness` (273; bewiesen in SSZClosureLogic.lean:175) | `0 < Q → e < p.m*Q → InfimumWitness … e → FlatCompactnessTarget p → ∃ f, GlobalMinimum (flatFunctional p Q) f` | belegte Zielbenutzung: die Schlussklausel des T04 liefert Minimiererexistenz in der gebundenen Phase |

**Abdeckungsbild.** Formalisiert und bewiesen: Ordnungslogik der Infima
(Witness-Eindeutigkeit, Folgenkonstruktion, Minimiererattainment), die
Koerzivitäts-/Schrankenkette `m_*Q ≤ e(Q) ≤ …` auf skalarem Niveau, und die
Brücke Kompaktheitsziel → Minimiererexistenz. **Nicht abgedeckt:** alles, was
die eigentliche Kompaktheit ausmacht — `matterDistanceSq` (vor diesem Dossier
gar nicht in den Typlisten), Verschiebungsinvarianz der Energie, schwache
Teilfolgenkompaktheit, Vanishing-Ausschluss, Dichotomy-Ausschluss, starke
Gradientenkonvergenz, sowie die Identifikation der relationalen
`WeakGradient`-Definition mit dem echten Sobolev-Gradienten.

## 5. Die Lücke

Die fehlenden Aussagen, geordnet nach Abhängigkeit, als **unbewiesene
Lean-Vorschläge** (nicht kompiliert, kein Teil eines Beweisversuchs; alle
Namen aus dem vorliegenden Kontext):

```lean
-- ─── L1: Sobolev-Interpolation auf dem Koordinatenraum (UNBEWIESEN) ───
-- Gagliardo–Nirenberg-Form: ∫ |f|^(10/3) ≤ C_S · ‖f‖₂^(4/3)·‖∇f‖₂^(2/3);
-- benötigt die Identifikation von WeakGradient mit dem echten
-- Sobolev-Gradienten und die Sobolev-Einbettung H¹ ↪ L⁶ auf R³.
-- Schwer, weil Mathlib (nach gegenwärtigem Bestand, siehe Unsicherheit
-- in Abschnitt 7) keine fertige Gagliardo–Nirenberg-Ungleichung in
-- dieser Formulierung mitführt.
theorem flat_gagliardo_nirenberg (p : SSZPaper.Analytic.Parameters)
    (f : SSZPaper.Analytic.MatterProfile) :
    ∃ C > 0, ∫ x, SSZPaper.Analytic.density f x ^ ((5:ℝ)/3)
      ≤ C * (SSZPaper.Analytic.normSq f)^((2:ℝ)/3) * SSZPaper.Analytic.matterT f

-- ─── L2: Vanishing-Ausschluss (UNBEWIESEN) ───
-- Würfelargument: wäre die lokale Masse auf Einheitsbällen gegen 0,
-- so wäre die Energie ≥ m·Q (Koerzivität + Interpolation), Widerspruch
-- zu e < m·Q. Benötigt L1 und die Auswertung der Untergrenze.
theorem flat_nonvanishing (p : SSZPaper.Analytic.Parameters) (Q e : ℝ)
    (hQ : 0 < Q) (hb : e < p.m*Q) (seq : ℕ → SSZPaper.Analytic.FlatDomain p)
    (hm : SSZPaper.Analytic.MinimizingSequence
      (SSZPaper.Analytic.flatFunctional p Q) e seq) :
    ∃ δ > 0, ∃ N, ∀ n ≥ N, ∃ a : SSZPaper.Analytic.Space,
      δ ≤ ∫ x in Metric.ball a (1:ℝ),
        SSZPaper.Analytic.density (seq n).1 x

-- ─── L3: Verschiebtes Grenzprofil aus Tightness (UNBEWIESEN) ───
-- Schwache Teilfolgenkompaktheit in H¹ nach Verschiebung + lokale
-- Rellich-Kompaktheit ⇒ starke lokale L²-Konvergenz; a.e.-Grenzwert.
theorem flat_concentration_subsequence (p : SSZPaper.Analytic.Parameters)
    (Q e : ℝ) (hQ : 0 < Q) (hb : e < p.m*Q)
    (seq : ℕ → SSZPaper.Analytic.FlatDomain p)
    (hm : SSZPaper.Analytic.MinimizingSequence
      (SSZPaper.Analytic.flatFunctional p Q) e seq) :
    ∃ (index : ℕ → ℕ) (shift : ℕ → Space) (f : SSZPaper.Analytic.MatterProfile),
      StrictMono index ∧ SSZPaper.Analytic.FlatAdmissible p f ∧
      0 < SSZPaper.Analytic.normSq f
      -- + lokale starke L²-Konvergenz der verschobenen Folge gegen f
      -- (in der Zielsprache: die L²-Komponente von matterDistanceSq → 0)

-- ─── L4: Strenge Subadditivität des gebundenen Infimums (UNBEWIESEN) ───
-- Skalierungsargument: e₀(αQ) < α·e₀(Q) für α > 1 bei gebundenem Q
-- (Verdopplungsstrategie aus Abschnitt (N)/(S) des Sammeldossiers §4);
-- daraus e₀(Q) < e₀(q) + e₀(Q−q) für gebundene Teilladungen.
-- Schließt Dichotomy aus; benötigt L2 (kein Vanishing der Teilstücke).
theorem flat_strict_subadditivity_bound (p : SSZPaper.Analytic.Parameters)
    (Q q : ℝ) (hQ : 0 < Q) (hq : 0 < q) (hqQ : q < Q)
    (hbind : ∃ e, SSZPaper.InfimumWitness (SSZPaper.Analytic.flatFunctional p Q) e
      ∧ e < p.m*Q)
    (hqbind : ∃ eq, SSZPaper.InfimumWitness (SSZPaper.Analytic.flatFunctional p q) eq
      ∧ eq < p.m*q) :
    ∃ esum, SSZPaper.InfimumWitness
      (SSZPaper.Analytic.flatFunctional p Q) esum
      ∧ esum < p.m*q
      -- + Vergleich mit den Infima der Teilladungen (Aufspaltungsprüfung)

-- ─── L5: Gradientenabschluss = matterDistanceSq → 0 (UNBEWIESEN,
--         HILFSLEMMA mit zwei Zusatzprämissen) ───
-- Schwache Unterhalbstetigkeit der quadratischen Gradientenenergie
-- plus Energiekonvergenz ⇒ die Gradientenkomponenten konvergieren
-- stark; uniforme Konvexität von L² (Hilbert-Projektion) für den
-- Normschluss. Die zwei Zusatzprämissen sind genau die L3-Ausbeute
-- (starker L²-Abschluss der Werte, schwache Gradientenkonvergenz
-- gegen die Tests) und sind deshalb als Hilfslemma gekennzeichnet.
theorem flat_strong_h1_closure (p : SSZPaper.Analytic.Parameters) (Q e : ℝ)
    (hQ : 0 < Q) (hb : e < p.m*Q)
    (seq : ℕ → SSZPaper.Analytic.FlatDomain p)
    (hm : SSZPaper.Analytic.MinimizingSequence
      (SSZPaper.Analytic.flatFunctional p Q) e seq)
    (shift : ℕ → Space)
    (f : SSZPaper.Analytic.FlatDomain p)
    (hgm : SSZPaper.GlobalMinimum (SSZPaper.Analytic.flatFunctional p Q) f)
    (hl2 : Filter.Tendsto
      (fun n => ∫ x, (SSZPaper.Analytic.density (seq n).1 (x + shift n)
        - SSZPaper.Analytic.density f.1 x))
      Filter.atTop (nhds 0))
    (hweak : ∀ (i : Fin 3) (test : Space → ℝ), ContDiff ℝ ⊤ test →
      HasCompactSupport test →
      Filter.Tendsto (fun n => (∫ x, (seq n).1.re.grad i (x + shift n) * test x)
        - (∫ x, f.1.re.grad i x * test x)) Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun n => SSZPaper.Analytic.matterDistanceSq (seq n).1 f.1 (shift n))
      Filter.atTop (nhds 0)

-- ─── L6: Verschiebungsinvarianz des Funktionals auf Profilebene (UNBEWIESEN) ───
-- Konstruktion von τ_a f als Element von FlatDomain p (benötigt den
-- Substitutionssatz für WeakGradient) und flatEnergy p Q (τ_a f) =
-- flatEnergy p Q f. Die Integrandenebene ist in T04Invariance.lean bewiesen.
theorem flatEnergy_shift_invariant (p : SSZPaper.Analytic.Parameters) (Q : ℝ)
    (f : SSZPaper.Analytic.MatterProfile) (a : Space)
    (h : SSZPaper.Analytic.FlatAdmissible p f) :
    SSZPaper.Analytic.flatEnergy p Q (shiftedProfile f a)
      = SSZPaper.Analytic.flatEnergy p Q f
```

**Warum diese Lemmata schwer sind.**

- L1–L2 verlangen die **Sobolev-Apparatur auf R³** in der Koordinatenformulierung
  (Produkt-Lebesgue-Maß auf `Fin 3 → ℝ`, schwache Ableitung als Relation gegen
  Testfunktionen): Sobolev-Einbettung H¹ ↪ L⁶, Gagliardo–Nirenberg-Interpolation,
  Würfel-Überdeckungsargument mit beschränkter Überlappung, und die Verknüpfung
  „Vanishing ⇒ Energie ≥ m·Q“ mit der eindeutigen Infimumswert-Schranke.
- L3 verlangt **schwache Teilfolgenkompaktheit** beschränkter Folgen in H¹ und
  lokale Rellich-Kompaktheit — beides ist im vorliegenden relationalen
  Gradientenbegriff zuerst zu formalisieren (Mathlib arbeitet mit echten
  Sobolev-Räumen, nicht mit der `WeakGradient`-Relation).
- L4 verlangt das **Skalierungs-/Subadditivitätsargument** (Verdopplung mit
  Dilatationen; strikte Skalierungsgewinne aus `Q²/(4I)` und `P`), das über die
  bereits bewiesenen skalaren Muster (`matter_coercivity`,
  `strict_subadditivity_of_ratio`) hinausgeht, weil die Dilatation die
  Potential- und Gradiententerme über drei unterschiedliche Skalen verteilt.
- L5 verlangt **schwache Unterhalbstetigkeit + uniforme Konvexität** in der
  relationalen Formulierung — der Schritt „Energiekonvergenz + Schwäche ⇒
  Stärke“ ist der analytisch empfindlichste Teil.
- L6 ist technisch (Substitutionssatz für die schwache Ableitung), aber der
  kürzeste der sechs Wege; die Integrandenebene ist bereits geschlossen.

Realistische Größenordnung: **sechs Lemma-Familien** (Sobolev-Interpolation,
Vanishing, konzentrierte Kompaktheit, Subadditivität/Skalierung,
Unterhalbstetigkeit/Konvexität, Verschiebungsstruktur), von denen jede selbst
mehrere Übersetzungslemmata (Messbarkeit, Substitution, a.e.-Konvergenz,
Würfelzählung) trägt.

## 6. Beweisversuche

Alle übersetzt mit `bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T04 <Modul>`;
Protokolle unter `forschung/abdeckung/dossiers/beweisversuche/T04/<Modul>.compile.log`.
Kein `axiom`, kein `sorry`, kein `native_decide`, keine Zusatzvoraussetzung in
einer Zielaussage; alle Axiombasen sind `[propext, Classical.choice, Quot.sound]`.

| Datei | Aussage(n) | Ergebnis | Einstufung |
|---|---|---|---|
| `beweisversuche/T04/T04Distance.lean` (SHA-256 `9bc994876d7b3f76e219b61b955799bb208741f947e38d249e4057ff6ff31475`) | `matterDistanceSq_nonneg`: `0 ≤ matterDistanceSq f g a`; `matterDistanceSq_self_zero`: `matterDistanceSq f f 0 = 0`; `matterDistanceSq_symm_zero`: `matterDistanceSq f g 0 = matterDistanceSq g f 0` | **ENDE 0**; Axiome: `[propext, Classical.choice, Quot.sound]` für alle drei | **(a) neuer Teilbeweis** — Eigenschaften von `matterDistanceSq` stehen in keiner Typliste |
| `beweisversuche/T04/T04Invariance.lean` (SHA-256 `2a7e2e97d73939af911aa8f9639eedea15c82dc50c50edfbf7e640254b718af3`) | `normSq_shift`: `∫ x, density f (x+a) = normSq f`; `matterT_shift`: `∫ x, matterGradientSq f (x+a) = matterT f`; `matterV_shift`: `∫ x, potential p (density f (x+a)) = matterV p f`; `flat_components_shift_invariant`: Konjunktion der drei | **ENDE 0**; Axiome: `[propext, Classical.choice, Quot.sound]` für alle vier | **(a) neuer Teilbeweis** — Verschiebungsinvarianz der Energie auf Integrandenebene (Kern von L6; Strukturebene offen) |
| `beweisversuche/T04/T04Boundedness.lean` (SHA-256 `39ca77533f59e62e3097160221aa749478dfba2a9b05bf04eedee55702f7d3f4`) | `mstar_kleiner_m`: `mstar p < p.m`; `minimizing_infimum_ge_mstarQ`: jeder Infimumswert ≥ `mstar p * Q`; `minimizing_infimum_positive`: `0 < e`; `minimizing_seq_bounded`: ∃ `C > 0`, `N`, sodass für `n ≥ N`: `normSq (seq n).1 ≤ C` ∧ `matterT (seq n).1 ≤ C` ∧ `Q²/(4·C) ≤ normSq (seq n).1` | **ENDE 0**; Axiome: `[propext, Classical.choice, Quot.sound]` für alle vier | **(a) neuer Teilbeweis** — Beschränktheitsschicht (Sammeldossier §4, Schranke (K) im flachen Fall); benutzt die bewiesenen Sätze `flat_functional_coercive`, `flat_integrated_lower`, `matterT_nonnegative`, `mstar_positive` |
| `beweisversuche/T04/Kontrolle.lean` (SHA-256 `25b8139146d3f71f26ab2b70ce7ca7336c7779410af00f711b637a6e4a285e2a`) | Positivkontrolle `parameter_felder`; Negativkontrolle: `#check` der Torzeile `flat_compactness_closed` | **ENDE 1** — erwarteter Fehler `unknownIdentifier SSZPaper.Analytic.flat_compactness_closed` (das Tor ist unbewiesen); Positivkontrolle sauber | **nicht zählend** (Kontrolle laut Kurzanleitung) |
| `beweisversuche/T04/Sonde.lean` (SHA-256 `b0ab4e114a7a2e2ea4a2700f72cbde877d30136719b6cf48b3ca1dac610c1577`) | nur `#check`/`inferInstance` von Mathlib-Namen (`integral_add_right_eq_self`, `integral_congr_ae`, `integral_nonneg`, `MemLp.aestronglyMeasurable`, `Real.sqrt_lt`, `sub_lt_self_iff`, `div_le_iff₀`, `lt_div_iff₀`, `Metric.tendsto_atTop`, `abs_lt`, Invarianzinstanzen für `volume` auf ℝ und `Fin 3 → ℝ`) | **ENDE 0** | **nicht zählend** (kein Beweisfortschritt; Namenssondierung) |

Kompilierende Zwischenstände mit `sorryAx` gab es während der Entwicklung
(fehlerhafte Zwischenversionen von `T04Distance` und `T04Boundedness`); die
endgültigen Dateien haben **keine** `sorryAx`-Vorkommen — das schlägt in der
Bauumgebung (`-DwarningAsError=true`) ohnehin auf ENDE 1 durch. Die
Störausgaben „Try this: ring_nf“ im Protokoll von `T04Distance` sind
Suggest-Meldungen von `ring`/`simp` bei erfüllten Zielen, keine Fehler
(ENDE 0, saubere Axiombasen).

**Reproduktionen (Einstufung (b)) waren nicht nötig**: die bereits vorhandenen
Sätze (`flat_functional_coercive`, `flat_integrated_lower`, `matterT_nonnegative`,
`mstar_positive`, `infimum_witness_unique`, `minimizing_sequence_from_witness`,
`minimizer_attains_infimum`, `flat_minimum_from_compactness`) wurden direkt als
Bibliothek benutzt, nicht neu bewiesen.

## 7. Mathematische Einschätzung

**Gilt das Ziel nach heutigem Stand der Analysis?** Für die gebundene Phase
(`e(Q) < m·Q`) ja — nach Kenntnisstand ist es der Standard-Kompaktheitssatz
der **Konzentrations-Kompaktheit** für Minimierer mit Ladungsbeschränkung: das
Funktional `E_Q⁰` ist unter Dilatation strikt bindend (der Term `Q²/(4I)`
fixiert die Skala), Vanishing widerspricht der Energieuntergrenze `m·Q`,
Dichotomy widerspricht der strikten Subadditivität, und Tightness erzwingt
nach Verschiebung einen starken H¹-Grenzwert, der Minimierer ist. Für
`Q ≤ Q_c` (nicht gebunden) ist das Ziel vakuum-wahr (Abschnitt 3.1); am
kritischen Wert `e = m·Q` ist es bewusst ausgeschlossen und wäre dort auch
falsch (Verdünnungsfamilie). Eine Widerlegung des Ziels wurde nicht gefunden.

**Welcher Standardweg führt hin.** Der klassische Weg ist das
**Lions-Kompaktheitsprinzip** in der lokal-kompakten Variante: (i)
Energie-Koerzivität und Beschränktheit (hier teilweise geschlossen:
`T04Boundedness.lean`), (ii) Vanishing-Ausschluss über Sobolev-Interpolation
auf Würfelüberdeckungen, (iii) Dichotomy-Ausschluss über strikte
Subadditivität/Skalierung, (iv) schwache Teilfolgenkompaktheit nach
Verschiebung mit lokaler Rellich-Kompaktheit, (v) schwache
Unterhalbstetigkeit plus Energiekonvergenz für den Gradientenabschluss,
(vi) Aufspaltung der Potentialenergie mit `|P(|a|²) − P(|b|²)| ≤ m²(|a|+|b|)|a−b|`.

**Literaturklasse** (Titel aus dem Gedächtnis, ohne Netzprüfung — als
Klasse gemeint, nicht als Seitenzitat): P.-L. Lions, „The
concentration-compactness principle in the calculus of variations. The
locally compact case“ (Annales de l'Institut Henri Poincaré, Analyse non
linéaire, 1984); Berestycki–Lions, „Nonlinear scalar field equations“
(Archive for Rational Mechanics and Analysis, 1983); Skalierungsargumente
nach Art von Coleman–Glaser–Martin (Communications in Mathematical Physics,
1978); Standarddarstellungen der Minimierertheorie nichtlinearer
Schrödinger/Klein-Gordon-Funktionale, z.B. im Lehrbuch von Cazenave. Diese
Klasse behandelt genau die hier nötige Schichtung; die SSZ-Fassung
(`saturatingPotential`, `Q²/(4I)`-Term) liegt strukturell in diesem Rahmen.

**Wie viele Lemma-Familien fehlen realistisch?** Sechs (Abschnitt 5,
L1–L6). Davon sind zwei (Beschränktheit, Integranden-Verschiebungsinvarianz)
in diesem Dossier in Kernform geschlossen; vier Familien (Sobolev-Interpolation
mit Würfelargument, konzentrierte Kompaktheit inkl. schwacher Kompaktheit und
Rellich, Subadditivität/Skalierung auf Funktionsebene, Unterhalbstetigkeit/
Konvexität für den Gradientenabschluss) sind die eigentliche offene Masse. Die
größte Einzelhürde ist die **Sobolev-Apparatur auf dem Koordinatenraum in der
relationalen `WeakGradient`-Formulierung**: Mathlib stellt — nach gegenwärtigem
Bestand der Typlisten und des hier sichtbaren Mathlib-Zweigs — keine fertige
Gagliardo–Nirenberg-Ungleichung in dieser Form bereit (Unsicherheit: der
Mathlib-Bestand an Sobolev-Ungleichungen wurde in diesem Dossier nur über
Namenssondierung geprüft, nicht vollständig inventarisiert).

## 8. Belege

**Befehle** (Arbeitsverzeichnis `forschung/abdeckung/dossiers/beweisversuche/T04`):

```
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T04 Kontrolle      # ENDE 1 (erwartet: unknownIdentifier flat_compactness_closed)
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T04 Sonde          # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T04 T04Distance    # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T04 T04Invariance  # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T04 T04Boundedness # ENDE 0
sha256sum Kontrolle.lean Sonde.lean T04Distance.lean T04Invariance.lean T04Boundedness.lean
sha256sum /home/error/Dokumente/beweise/forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean
sha256sum /home/error/Dokumente/beweise/forschung/ssz/gesamtmanuskript/SSZExactClosureGate.lean
```

**SHA-256 der Beweisversuche**

| Datei | SHA-256 |
|---|---|
| `Kontrolle.lean` | `25b8139146d3f71f26ab2b70ce7ca7336c7779410af00f711b637a6e4a285e2a` |
| `Sonde.lean` | `b0ab4e114a7a2e2ea4a2700f72cbde877d30136719b6cf48b3ca1dac610c1577` |
| `T04Distance.lean` | `9bc994876d7b3f76e219b61b955799bb208741f947e38d249e4057ff6ff31475` |
| `T04Invariance.lean` | `2a7e2e97d73939af911aa8f9639eedea15c82dc50c50edfbf7e640254b718af3` |
| `T04Boundedness.lean` | `39ca77533f59e62e3097160221aa749478dfba2a9b05bf04eedee55702f7d3f4` |

**Protokoll-Endecodes** (`<Modul>.compile.log`, letzte Zeile)

| Modul | Ende |
|---|---|
| `Kontrolle` | 1 (erwartete Negativkontrolle: `unknownIdentifier SSZPaper.Analytic.flat_compactness_closed`; Positivkontrolle `parameter_felder` LEAN_OK mit Axiomen `[propext, Classical.choice, Quot.sound]`) |
| `Sonde` | 0 |
| `T04Distance` | 0 (3 Sätze LEAN_OK) |
| `T04Invariance` | 0 (4 Sätze LEAN_OK) |
| `T04Boundedness` | 0 (4 Sätze LEAN_OK) |

**Axiombasen** (aus `#print axioms`, abgeschrieben aus den Protokollen):
alle 11 zählenden Sätze: `[propext, Classical.choice, Quot.sound]`. Kein
`sorryAx`, kein `native_decide`, keine zusätzlichen Axiome.

**Torstatus:** `SSZExactClosureGate.lean` Zeile 14 verlangt
`flat_compactness_closed : ∀ p : Parameters, FlatCompactnessTarget p`. Dieser
Name existiert im Bau nicht (Negativkontrolle). T04 bleibt offen; die 11
Teilbeweise dieses Dossiers schließen Teilformeln
(`matterDistanceSq`-Eigenschaften, Integranden-Verschiebungsinvarianz,
Beschränktheit/Koerzivität der minimierenden Folgen), aber nicht das Ziel.
