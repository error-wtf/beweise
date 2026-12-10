# Einzeldossier T02: UnboundedGravityCollapseTarget

Stand: 10. Dezember 2026. Bearbeiter: `error`. Grundlage: Kurzanleitung
`/home/error/.local/share/ssz-abdeckung/2026-12-10/dossier-kurzanleitung.md`.

---

## 0. Kopf

| Feld | Wert |
|---|---|
| Ziel-ID | **T02** |
| Vollständiger Lean-Name | `SSZPaper.Analytic.UnboundedGravityCollapseTarget` |
| Definition | `/home/error/Dokumente/beweise/forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`, Zeilen 152–155 |
| SHA-256 der Zieldatei | `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` |
| Torzeile | `/home/error/Dokumente/beweise/forschung/ssz/gesamtmanuskript/SSZExactClosureGate.lean`, Zeile 15: `#check (unbounded_gravity_collapse_closed : ∀ p : Parameters, UnboundedGravityCollapseTarget p)` |
| Status mathematisch | **OPEN** (vollständiger Entwurfsbeweis im Sammeldossier §3 vorhanden; dessen Skalierungsstruktur habe ich Term für Term nachgerechnet, die konkreten Radialintegrale I₀, T₀, Z₂, Z₄ sind aber nicht unabhängig verifiziert) |
| Status formal | **PARTIALLY_FORMALIZED** (Zielaussage, gesamte Reduktionslogik und alle Hilfsungleichungen bis auf die Profilfamilie sind kernel-verifiziert; die konstruktive analytische Kernfrage – zulässige Profile mit Energie gegen 0 – fehlt) |
| Status Verifikation | **LEAN_OK** für die hier übersetzten Teilbeweise (T02A–T02D, `#print axioms` je sauber) und für die unten in §4 aufgeführten Bestandssätze (striktes Replay, Lauf 8); **kein** LEAN_OK für das Ziel selbst – die Torzeile 15 hat in keiner Typliste ein Gegenstück und übersetzt nicht |

Stand der Gesamtaufgabe: 0 von 9 Zielen geschlossen. Dieses Dossier ändert daran nichts, denn kein Beweisversuch beweist die Torzeile.

---

## 1. Zielaussage

### 1.1 Wortlaut in Lean (SSZAnalyticTargets.lean, Zeilen 152–155)

```lean
def UnboundedGravityCollapseTarget (p : Parameters) : Prop :=
  ∀ Q > 0,
    SSZPaper.InfimumWitness (gravityFunctional p Q) 0 ∧
      ¬ ∃ u, SSZPaper.GlobalMinimum (gravityFunctional p Q) u
```

Das Tor verlangt (`SSZExactClosureGate.lean`, Zeile 15):

```lean
#check (unbounded_gravity_collapse_closed : ∀ p : Parameters, UnboundedGravityCollapseTarget p)
```

### 1.2 Mathematische Schreibweise

Sei `p : Parameters` fest (m > 0, λ > 0, λ < m², b > 0, G > 0, ℓ > 0) und

E_Q^g(f, y) = Q²/(4·J) + T + V_y + W₂,
  J = ∫ e^(−4y)·ρ dx (gewichtete Norm), ρ = f_re² + f_im²,
  T = ∫ ∑ᵢ (∂ᵢf_re)² + (∂ᵢf_im)² dx,
  V_y = ∫ e^(−2y)·P(ρ) dx, P(u) = (m²−λ)·u + (λ/b)·log(1+b·u),
  W₂ = (1/(8πG))·∫ |∇y|² dx,

über allen zulässigen Paaren (f, y) ∈ H¹(ℝ³;ℂ) × Ḣ¹(ℝ³) (Vakuumrandwert im L⁶-Sinn), für die 0 < J < ∞ und die unten in §2.3 gelisteten Integrabilitätsbedingungen gelten. Die Behauptung lautet, **mit allen Quantoren in der richtigen Reihenfolge**:

Für **jedes** p : Parameters und **jedes** Q > 0 gilt:

1. `SSZPaper.InfimumWitness (gravityFunctional p Q) 0`, d. h. explizit
   `∀ u, 0 ≤ E_Q^g(u)` und `∀ ε > 0, ∃ u zulässig, E_Q^g(u) < ε`;
   das Infimum des unbeschränkten Gravitationsfunktionals ist 0;
2. `¬ ∃ u, ∀ z, E_Q^g(u) ≤ E_Q^g(z)`: es gibt **keinen** globalen Minimierer.

In Kurzform: das Infimum ist 0 und wird nicht angenommen („unbeschränkter Gravitationskollaps“). Beachte die Quantorreihenfolge: `∀ p` (im Tor), dann `∀ Q > 0`, dann die Konjunktion; in Konjunkt 1 die Reihenfolge „untere Schranke für alle u, dann Approximation für jedes ε durch Existenz eines u“.

---

## 2. Vollständige Entfaltung

### 2.1 Definitionsstammbaum (Tabelle; alle Pfade relativ zu `/home/error/Dokumente/beweise/forschung/ssz/gesamtmanuskript/`)

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `SSZPaper.Analytic.Space` | ℝ³ als `Fin 3 → ℝ`, mit Produkt-Lebesgue-Maß `volume` | SSZAnalyticTargets.lean:16 |
| `SSZPaper.Analytic.WeakGradient` | schwache Ableitung: ∀i, ∀glatten Testfunktionen mit kompaktem Träger gilt ∫f·∂ᵢφ = −∫gᵢ·φ | SSZAnalyticTargets.lean:20–24 |
| `SSZPaper.Analytic.RealProfile` | reelles H¹-Profil: f, grad, MemLp f 2 volume, MemLp (grad i) 2, `weak` | SSZAnalyticTargets.lean:27–32 |
| `SSZPaper.Analytic.MatterProfile` | zwei reelle Komponenten (re, im) eines komplexen H¹-Feldes | SSZAnalyticTargets.lean:35–37 |
| `SSZPaper.Analytic.SegmentProfile` | homogenes Gravitationsfeld y ∈ L⁶ mit ∇y ∈ L² und schwacher Ableitung | SSZAnalyticTargets.lean:41–46 |
| `SSZPaper.Analytic.Parameters` | m, λ, b, G, ℓ mit 0 < m, 0 < λ, λ < m², 0 < b, 0 < G, 0 < ℓ | SSZAnalyticTargets.lean:48–59 |
| `SSZPaper.Analytic.mstar` | m⋆ = √(m²−λ) > 0 | SSZAnalyticTargets.lean:61 |
| `SSZPaper.saturatingPotential` | P(u) = m₂·u + (λ/b)·log(1+b·u) (Logarithmus-Sättigungspotential) | SSZPotential.lean:10–11 |
| `SSZPaper.Analytic.potential` | P mit m₂ = m²−λ: `saturatingPotential (p.m^2-p.lam) p.lam p.b u` | SSZAnalyticTargets.lean:63–64 |
| `SSZPaper.Analytic.density` | ρ(x) = f_re(x)² + f_im(x)² | SSZAnalyticTargets.lean:66–67 |
| `SSZPaper.Analytic.matterGradientSq` | ∑ᵢ (∂ᵢf_re)² + (∂ᵢf_im)² punktweise | SSZAnalyticTargets.lean:69–70 |
| `SSZPaper.Analytic.fieldGradientSq` | ∑ᵢ (∂ᵢy)² punktweise | SSZAnalyticTargets.lean:72–73 |
| `SSZPaper.Analytic.normSq` | I = ∫ρ | SSZAnalyticTargets.lean:75 |
| `SSZPaper.Analytic.matterT` | T = ∫ matterGradientSq | SSZAnalyticTargets.lean:76 |
| `SSZPaper.Analytic.matterV` | ∫ P(ρ) (ungewichtetes Potential) | SSZAnalyticTargets.lean:77–78 |
| `SSZPaper.Analytic.weightedNorm` | J = ∫ e^(−4y)·ρ | SSZAnalyticTargets.lean:80–81 |
| `SSZPaper.Analytic.weightedV` | V_y = ∫ e^(−2y)·P(ρ) | SSZAnalyticTargets.lean:82–84 |
| `SSZPaper.Analytic.W2` | W₂ = (∫|∇y|²)/(8πG) | SSZAnalyticTargets.lean:85–86 |
| `SSZPaper.Analytic.FlatAdmissible` | 0 < I ∧ Integrable ρ ∧ Integrable matterGradientSq ∧ Integrable P(ρ) | SSZAnalyticTargets.lean:92–95 |
| `SSZPaper.Analytic.GravityAdmissible` | FlatAdmissible ∧ 0 < J ∧ Integrable (e^(−4y)ρ) ∧ Integrable (e^(−2y)P(ρ)) ∧ Integrable |∇y|² | SSZAnalyticTargets.lean:97–101 |
| `SSZPaper.Analytic.gravityEnergy` | E_Q^g = Q²/(4·J) + T + V_y + W₂ | SSZAnalyticTargets.lean:116–118 |
| `SSZPaper.Analytic.GravityDomain` | Subtyp `{u : MatterProfile × SegmentProfile // GravityAdmissible p u.1 u.2}` | SSZAnalyticTargets.lean:125–126 |
| `SSZPaper.Analytic.gravityFunctional` | u ↦ gravityEnergy p Q u.1.1 u.1.2 auf dem Subtyp | SSZAnalyticTargets.lean:134–135 |
| `SSZPaper.Analytic.UnboundedGravityCollapseTarget` | das Ziel | SSZAnalyticTargets.lean:152–155 |

### 2.2 Die beiden Ordnungsbegriffe (SSZVariationalLogic.lean)

| Name | Definition | Datei:Zeile |
|---|---|---|
| `SSZPaper.GlobalMinimum E x` | `∀ z, E x ≤ E z` | SSZVariationalLogic.lean:12–13 |
| `SSZPaper.InfimumWitness E e` | `(∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e+eps)` | SSZVariationalLogic.lean:15–16 |

Beides sind Aussagen über eine **beliebige** Funktion `E : X → ℝ`; bei T02 ist `X = GravityDomain p` ein Subtyp. `∀ x` in Konjunkt 1 läuft also über alle Paare mit Zulässigkeitszeugnis, und das `∃ x` in Konjunkt 2 verlangt die Existenz **zulässiger** Paare – siehe §3.1 (Nichtleerheitspflicht).

### 2.3 Energieterme bis auf Mathlib-Objekte

Volle Expansion von `gravityEnergy p Q f y`:

E_Q^g(f, y) = Q²/(4·∫ x, e^(−4·y(x))·ρ(x) dx)
 + ∫ x, ∑ᵢ ((∂ᵢf_re)(x))² + ((∂ᵢf_im)(x))² dx
 + ∫ x, e^(−2·y(x))·[(m²−λ)·ρ(x) + (λ/b)·log(1+b·ρ(x))] dx
 + (∫ x, ∑ᵢ (∂ᵢy)ᵢ(x)² dx)/(8πG).

Mathlib-Grundbausteine: `MeasureTheory.volume` (Produkt-Lebesgue-Maß auf `Fin 3 → ℝ`), `MeasureTheory.MemLp`, `MeasureTheory.Integrable`, `MeasureTheory.integral`, `Real.exp`, `Real.log`, `Real.sqrt`, `Real.pi`, `ContDiff ℝ ⊤`, `HasCompactSupport`, `fderiv ℝ` (in `WeakGradient`). Das Ziel hängt **nicht** von `W4`/`ℓ` ab (quartischer Term nur für T05–T08 relevant).

### 2.4 Zulässigkeiten und verwandte Objekte

- `FlatAdmissible p f`: positivity von I plus vier Integrabilitäten (SSZAnalyticTargets.lean:92–95).
- `GravityAdmissible p f y`: FlatAdmissible plus 0 < J plus drei weitere Integrabilitäten (SSZAnalyticTargets.lean:97–101). Die Bedingung 0 < J schließt Division durch null im Ladungsterm aus; sie ist für jede Konfiguration mit ρ ≠ 0 und beliebigem y erfüllbar.
- `CapAdmissible` (nur für T03/T04), `QuarticAdmissible` (T05–T08): hier irrelevant (SSZAnalyticTargets.lean:103–111).
- `SSZPaper.Analytic.MinimizingSequence` (SSZAnalyticTargets.lean:193–195): InfimumWitness + Tendenz der Energiefolge; über `SSZPaper.minimizing_sequence_from_witness` folgt aus jedem InfimumWitness die Existenz einer minimierenden Folge (SSZ-GM.txt:305–307) – für T02 nicht direkt benötigt, aber hilfreich zur Einordnung.
- `SSZPaper.Analytic.vacuum`: das Nullfeld als konkretes `SegmentProfile` (SSZEnergyBridges.lean:276–281) – **das einzige** im gesamten Bestand konkret konstruierte Profil.

---

## 3. Trivialitäts- und Wahrheitsprüfung

**Ist das Ziel für alle p wahr?** Ja, nach heutiger Kenntnis, und zwar für **jede** zulässige Parameterkombination. Der Grund: die im Sammeldossier §3 skizzierte und von mir nachgerechnete Familienkonstruktion nutzt p nur über die positiven Konstanten m, G; ℓ kommt in T02 gar nicht vor, und λ < m² sichert m⋆ > 0 (LEAN-geprüft: `mstar_positive`, SSZEnergyBridges.lean:17–19). Extremwerte (G sehr klein, λ nahe m², b sehr groß) verlangsamen das Abklingen der Schranke `(m·Q + 11·Q/(2m) + (Z₂/(8πG))·A²)·e^(−A)` höchstens konstant; der Exponentialterm dominiert das quadratische A-Wachstum für jedes feste p und Q.

**Nichtleerheitsfalle (wichtig).** `InfimumWitness E 0` enthält die zweite Komponente `∀ ε > 0, ∃ x, E x < ε` (mit ε = 1): das Ziel **impliziert** `Nonempty (GravityDomain p)`. Es ist also nicht vakuum-wahr; im Gegenteil: im gesamten Bestand existiert **kein** konkretes zulässiges `MatterProfile` (Suche nach `MatterProfile where`/`RealProfile where`/`SegmentProfile where` liefert nur `vacuum` in SSZEnergyBridges.lean:276). Selbst die Nichtleerheit der Domäne ist derzeit unformalisierte Arbeit; sie erfordert ein konkretes C¹-Profil mit verifizierter schwacher Ableitung, MemLp und FlatAdmissible (vgl. §5, L1). Das Sammeldossier §1 behauptet, h mit y = 0 sei in allen Domänen zulässig – das ist bislang **nicht** im Kernel.

**e = 0 / Schwellenwert.** Das Ziel hat keine freie Schwellenvariable (anders als T01); der Witnesswert ist fest 0 und nach `SSZPaper.infimum_witness_unique` (SSZ-Variational-Logik; SSZ-GM.txt:2661) eindeutig. Die Ladung Q läuft über (0, ∞) ohne Schwellwert; für Q → ∞ gilt dieselbe Konstruktion, weil die Schranke linear in Q mit e^(−A) abklingt. Für Q = 0 würde dieselbe Familie das Infimum 0 ebenfalls liefern (Ladungsterm verschwindet), für Q < 0 analog über Q²; die Beschränkung auf Q > 0 ist physikalische Konvention und keine formale Schwäche.

**ℚ versus ℝ.** Alle Quantoren laufen über ℝ (Q, ε, Energiewerte) bzw. über den Subtyp `GravityDomain p`; der Raum ist `Fin 3 → ℝ` über ℝ. Keine versteckten ℚ-Quantoren. Bedingungsquantoren `∀ᵐ` (fast überall) treten in `GravityAdmissible` **nicht** auf (nur in `CapAdmissible`), d. h. die Zulässigkeit des Ziels ist rein integral statt a.e.-formuliert; die a.e.-Quantoren stecken erst in den Beweisen der Ungleichungen.

**Ist eine Konjunktion leer/schief?**
- Konjunkt 2 („kein Minimierer“) ist **kein** selbstständiges Risiko: aus Konjunkt 1 und der strikten Positivität folgt er – das habe ich als T02B kernel-verifiziert (§6, Versuch 2) und die Bestandsschablone `SSZPaper.collapse_no_global_minimum` deckt denselben Schluss aus Positivität + Approximation ab. Umgekehrt folgt Konjunkt 1 nicht aus Positivität: `SSZPaper.lower_bound_excludes_zero_infimum` zeigt, dass eine uniform positive untere Schranke das Infimum 0 ausschließt. Beides zusammen sagt: das Ziel ist **genau** die Aussage „Infimum = 0, nicht angenommen“, und die zweite Konjunktion ist bei gegebener erster redundant.
- Eine minimierende Folge existiert automatisch zum Infimumswitness (`minimizing_sequence_from_witness`); die Formulierung über `InfimumWitness` ist daher der exakte ε-Infimumsbegriff, nicht schwächer.
- Beschaffenheit des Subtyps: `GravityAdmissible` verlangt 0 < J, sodass `gravityFunctional` überall wohldefiniert ist; Paare mit J = 0 sind ausgeschlossen, aber das ist harmlos, weil J ≥ ∫_{\{y ≤ 0\}} ρ ≥ 0 und für Kandidaten mit ρ ≠ 0 beliebig große J konstruierbar sind.
- **Mögliche Schiefe:** keine gefunden. Die Formulierung „Infimum = 0 und kein Minimierer“ ist die kanonische Kollapsaussage; sie ist weder zu stark (sie behauptet nichts über Endlichkeitsstellen) noch zu schwach (die zweite Konjunktion ist eigentlich redundant, macht das Ziel aber nicht falsch).

**Kann das Ziel falsch sein?** Der einzige formale Ausweg wäre eine leere zulässige Klasse für ein p. Dem steht die explizite Familie (Sammeldossier §3) entgegen, deren Skalierungen ich einzeln nachgerechnet habe: mit R = e^(−A), f_A(x) = √(Q/(2m))·h(x/R), y_A(x) = −A·ζ(x/R), supp h ⊂ {ζ = 1}:

- J_A = e^(4A)·I_A = (Q/(2m))·e^(A) (genau, weil e^(−4y_A) = e^(4A) auf supp f_A),
- Ladungsterm = Q²/(4·J_A) = (m·Q/2)·e^(−A) (entspricht dem bestehenden Satz `collapse_charge_scaling` mit a = e^A),
- T_A = 11·(Q/(2m))·e^(−A) (Verhältnis 11 = (512π/315)/(512π/3465) = 3465/315 ✓ nachgerechnet),
- V_A ≤ m²·e^(2A)·I_A = (m·Q/2)·e^(−A) (entspricht `collapse_potential_scaling`),
- W_{2,A} = (Z₂/(8πG))·A²·e^(−A).

Summe ≤ (m·Q + 11·Q/(2m) + (Z₂/(8πG))·A²)·e^(−A) → 0, bei strenger Positivität jeder einzelnen Energie (LEAN-geprüft). Damit ist das Ziel wahr, **sofern** die drei konkreten Größen I₀ = 512π/3465, T₀ = 512π/315, Z₂ = 384π/35 stimmen; diese habe ich nicht unabhängig verifiziert (offen benannt).

---

## 4. Was in Lean bereits bewiesen ist

Alle unten stehenden Typen sind wörtlich aus `/home/error/.local/share/ssz-abdeckung/2026-12-10/lean/typen/SSZ-GM.txt` (bzw. für Bestandssätze mit Zeilenangabe aus dem Quelltext) abgeschrieben; Axiombasis durchweg `[propext, Classical.choice, Quot.sound]` (striktes Replay, Lauf 8).

**Directly on T02 (Reduktionskette vollständig kernel-verifiziert):**

1. `SSZPaper.collapse_no_global_minimum` (SSZVariationalLogic.lean:41–53; SSZ-GM.txt:2643):
   `∀ {X} (E : X → ℝ), (∀ x, 0 < E x) → (∀ eps > 0, ∃ x, E x < eps) → InfimumWitness E 0 ∧ ¬ ∃ x, GlobalMinimum E x`.
   Beitrag: die **gesamte logische Struktur** von T02 als abstrakte Schablone; fehlt nur die Instantiierung der zweiten Hypothese durch die Profilfamilie.
2. `SSZPaper.Analytic.gravity_energy_strict_positive` (SSZEnergyBridges.lean:180–186; SSZ-GM.txt:898):
   `∀ (p) (Q), 0 < Q → ∀ f y, GravityAdmissible p f y → 0 < gravityEnergy p Q f y`.
   Beitrag: die untere Schranke von Konjunkt 1 (streng positiv, also insbesondere ≥ 0) **für jedes zulässige Paar** – das ist Kandidat (i) der Kurz-Anleitung und er ist schon vorhanden. Er deckt zugleich die „kein Minimierer“-Logik vor: ein Minimierer müsste die Energie 0 haben (`SSZPaper.minimizer_attains_infimum`, SSZVariationalLogic.lean:31–39; SSZ-GM.txt:2669), was der strikten Positivität widerspricht.
3. `SSZPaper.Analytic.collapse_target_from_profiles` (SSZEnergyBridges.lean:190–197; SSZ-GM.txt:784):
   `∀ (p), (∀ Q > 0, ∀ eps > 0, ∃ u, gravityFunctional p Q u < eps) → UnboundedGravityCollapseTarget p`.
   Beitrag: **der** Brückensatz. T02 ist äquivalent-durch-reduziert auf die Existenz zulässiger Profile mit beliebig kleiner Energie (Kandidat (iii)). Das ist der einzige noch fehlende Bestandteil.
4. `SSZPaper.Analytic.collapse_target_from_sequence` (SSZEnergyBridges.lean:404–414; SSZ-GM.txt:790): Variantenform mit expliziter Folge `seq : ℝ → ℕ → GravityDomain p` und Tendenz gegen 0.
5. `SSZPaper.minimizer_attains_infimum` (SSZ-VariationalLogic; SSZ-GM.txt:2669): `InfimumWitness E e → GlobalMinimum E x → E x = e` – Kern des Widerspruchs in 2.
6. `SSZPaper.infimum_witness_unique` (SSZ-GM.txt:2661) und `SSZPaper.lower_bound_excludes_zero_infimum` (SSZ-GM.txt:2665): Eindeutigkeit des Infimumswitness; positive untere Schranke schließt Infimum 0 aus (zeigt, warum Positivität allein nicht genügt).
7. `SSZPaper.Analytic.gravity_energy_lower_of_lapse` (SSZEnergyBridges.lean:150–160; SSZ-GM.txt:888):
   `GravityAdmissible p f y → 0 < d → (∀ᵐ x, d ≤ exp(y.y x)) → mstar p*d*Q + matterT f + W2 p y ≤ gravityEnergy p Q f y`.
   Beitrag: **Hindernis-Lemma** – bei nach unten beschränktem Lapse kann die Energie nicht gegen 0 fallen ( kombiniert mit 6: eine Nullenergiefolge muss exp(y) → 0 auf großen Mengen erreichen, der Lapse muss unten unbeschränkt werden). Das erzwingt die Tiefe der Konstruktion und schließt alle „flachen“ Approximationsversuche aus.
8. `SSZPaper.minimizing_sequence_from_witness` (SSZ-GM.txt:305): InfimumWitness ⇒ minimierende Folge existiert.

**Quantitative Bausteine für die Familienrechnung:**

9. `SSZPaper.collapse_charge_scaling` (SSZRegularization.lean:47–51): `0 < Q → 0 < m → 0 < a → Q^2/(4*(a^4*(Q/(2*m)/a^3))) = m*Q/(2*a)` – exakt die Ladungsterm-Skalierung J_A = (Q/2m)·a, Ladungsterm = (mQ/2)/a für a = e^A.
10. `SSZPaper.collapse_potential_scaling` (SSZRegularization.lean:53–56): `a^2*m^2*(Q/(2*m)/a^3) = m*Q/(2*a)` – die V_A-Schranke.
11. `SSZPaper.weighted_potential_pointwise` (SSZRegularization.lean:30–45) und `SSZPaper.cap_energy_lower`/`cap_energy_positive` (11–28): punktweise und integrierte untere Schranken des gewichteten Modells.
12. Term-Negativitäten und Potentialabschätzungen: `SSZPaper.Analytic.matterT_nonnegative`, `weightedV_nonnegative`, `W2_nonnegative`, `W4_nonnegative`, `density_nonnegative`, `concrete_potential_lower/upper/nonnegative` (SSZEnergyBridges.lean:25–104) – die Positivitätszerlegung, auf der 2 beruht.
13. `SSZPaper.Analytic.infimum_witness_from_lower_bound` (SSZEnergyBridges.lean:227–247): reelle Vollständigkeit liefert Infimumswitness zu jeder unteren Schranke bei nichtleerer Domäne (für T03/T04; zeigt zusätzlich, dass die Nichtleerheit die einzige weitere Größenordnung in T02 ist).
14. `SSZPaper.Analytic.vacuum*` und `flatToCap_energy`/`flatToQuartic_energy` (SSZEnergyBridges.lean:276–330): das Nullfeld, seine Zulässigkeit und die Identifikation der Energie mit dem flachen Funktional – Bausteine für die Nichtleerheit, sobald ein konkretes Materieprofil existiert.

**Abdeckungsbilanz.** Konjunkt-1-Unterschranke (0 ≤ E überall): abgedeckt (2). Konjunkt 2 (kein Minimierer): abgedeckt aus Konjunkt 1 + Positivität (1, 2, 5; hier zusätzlich T02B). Approximationskomponente (∀ε ∃u, E < ε): **nicht abgedeckt** – das ist genau die Hypothese von 3. Nichtleerheit als Nebeneffekt: nicht abgedeckt. Die Torzeile: nicht abgedeckt.

---

## 5. Die Lücke

Die Lücke ist **eine** Aussage plus ihre Konstruktionsvoraussetzungen. In Abhängigkeitsordnung als *Vorschläge* (ausdrücklich **unbewiesen**, keiner davon übersetzt):

**L1 – Konkrete C¹-Testprofile mit schwachen Ableitungen und Integralwerten.**

```lean
-- VORSCHLAG, UNBEWIESEN
namespace SSZPaper.Analytic

def h0 (x : Space) : ℝ := (max 0 (1 - ‖x‖^2))^2          -- C¹, Träger ⊂ Ball B_1
def zeta (x : Space) : ℝ := ...                            -- C¹-Abschneidung: =1 auf B_1, =0 außerhalb B_2

theorem h0_weak_gradient :
    WeakGradient h0 (fun i x => -4*(max 0 (1 - ‖x‖^2))*(x i)) := ...

theorem zeta_weak_gradient : WeakGradient zeta (fun i x => ...) := ...

theorem h0_integrals :
    ∫ x, (h0 x)^2 = 512*Real.pi/3465 ∧
    ∫ x, (∑ i, (gradH0 i x)^2) = 512*Real.pi/315 := ...

theorem zeta_integrals :
    ∫ x, (∑ i, (gradZeta i x)^2) = 384*Real.pi/35 ∧
    ∫ x, (∑ i, (gradZeta i x)^2)^2 = 1440*Real.pi/77 := ...

theorem h0_admissible (p : Parameters) :
    FlatAdmissible p (matterFromH0 p) := ...   -- konkretes MatterProfile mit MemLp/Integrable
```

Warum schwer: (a) Radiale Integration über `Fin 3 → ℝ` mit Produkt-Lebesgue-Maß – die Werte I₀, T₀, Z₂, Z₄ erfordern entweder Polarkoordinaten-/Schichtformel oder dreifache Fubini-Auswertung von (1−|x|²)⁴-Term-Polynomen; beides ist in Mathlib für diesen Koordinatenraum handarbeitlich. (b) Die Identität „klassische C¹-Ableitung = schwache Ableitung“ via Fubini und eindimensionaler partieller Integration für jede Koordinate gegen alle Testfunktionen. (c) MemLp/Integrable für kompakt getragene stetige Funktionen samt Trägervolumenabschätzung. **Keine** Sobolev-Ungleichung und **keine** Kompaktheit wird gebraucht – die Schwierigkeit ist durchweg konstruktive Integrationstechik.

**L2 – Dilatationskalkül für Profile.**

```lean
-- VORSCHLAG, UNBEWIESEN
def dilateMatter (f : MatterProfile) (L : ℝ) (hL : 0 < L) : MatterProfile   -- x ↦ f(x/L)
def dilateSegment (y : SegmentProfile) (L : ℝ) (hL : 0 < L) : SegmentProfile

theorem dilate_strong (f : MatterProfile) (y : SegmentProfile) (L : ℝ) (hL : 0 < L) :
    GravityAdmissible p f y → GravityAdmissible p (dilateMatter f L hL) (dilateSegment y L hL)

theorem dilate_scalings (f : MatterProfile) (y : SegmentProfile) (L : ℝ) (hL : 0 < L)
    (h : GravityAdmissible p f y) :
    normSq (dilateMatter f L hL) = L^3 * normSq f ∧
    matterT (dilateMatter f L hL) = L * matterT f ∧
    weightedNorm (dilateMatter f L hL) (dilateSegment y L hL) = L^3 * weightedNorm f y ∧
    weightedV p (dilateMatter f L hL) (dilateSegment y L hL) = L^3 * weightedV p f y ∧
    W2 p (dilateSegment y L hL) = L * W2 p y
```

Warum schwer: Substitution x ↦ x/L (Jacobi L³) im Produkt-Lebesgue-Maß und die Kettenregel **im Testintegral** der schwachen Ableitung (Testfunktion z ↦ φ(L·z)). Mathlib hat Bausteine für lineare Maßtransformationen, aber die Zusammenführung mit der `WeakGradient`-Definition dieses Repos ist Handarbeit.

**L3 – Kollapsfamilie mit Energiegrenze (Kandidat (iii), der harte Kern).**

```lean
-- VORSCHLAG, UNBEWIESEN
def collapseFamily (p : Parameters) (Q A : ℝ) (hQ : 0 < Q) (hA : 0 < A) : GravityDomain p
-- f_A = sqrt(Q/(2*m)) * (dilateMatter h R), y_A = -A * (dilateSegment ζ R), R = exp(-A)   -- (Berichtigung: R, nicht 1/R; siehe Abschnitt 9)

theorem collapseFamily_small_energy (p : Parameters) (Q A : ℝ) (hQ : 0 < Q) (hA : 0 < A) :
    gravityFunctional p Q (collapseFamily p Q A hQ hA)
      ≤ (p.m*Q + 11*Q/(2*p.m) + (384*Real.pi/35)*(A^2/(8*Real.pi*p.G))) * Real.exp (-A)
```

Warum schwer: Zusammensetzung aus L1, L2 und den Bestandssätzen 9/10; zusätzlich die gewichtete-Norm-Abschätzung J_A ≥ e^(4A)·∫_{supp f}ρ. Dazu ist eine **mengenrestringierte Variante** meines Versuchs T02C nötig (s. u.), weil `weightedNorm_lower_of_lapse` die a.e.-Bedingung `D ≤ exp(−y)` auf dem **ganzen** Raum stellt, während bei y_A = −A·ζ(x/R) die Tiefe e^A nur auf supp f_A gilt (dort ζ = 1). Die Variante ist eine mechanische Modifikation desselben Beweises (Indikator der tiefen Menge), ist aber **hier nicht kompiliert**:

```lean
-- VORSCHLAG, UNBEWIESEN (Restriktion auf die tiefe Menge E)
theorem weightedNorm_lower_on_deep_set (p : Parameters) (f : MatterProfile)
    (y : SegmentProfile) (D : ℝ) (hD : 0 < D) (h : GravityAdmissible p f y)
    (E : Set Space) (hE : ∀ᵐ x ∂volume, x ∈ E → D ≤ Real.exp (-y.y x)) :
    D^4 * ∫ x in E, density f x ≤ weightedNorm f y
```

**L4 – Schlussschritt (trivial, sobald L3 existiert).**

```lean
-- VORSCHLAG, UNBEWIESEN (eine Zeile über Bestandssatz 3)
theorem unbounded_gravity_collapse_closed (p : Parameters) :
    UnboundedGravityCollapseTarget p :=
  SSZPaper.Analytic.collapse_target_from_profiles p
    (fun Q hQ eps heps =>
      ⟨collapseFamily p Q (max 1 (Real.log (1/eps))) (by linarith) (by linarith),
       by
         have := collapseFamily_small_energy p Q (max 1 (Real.log (1/eps))) hQ (by linarith)
         linarith⟩)
```

Ebenfalls unformalisiert und Vorstufe zu L3: die **Nichtleerheit** selbst (`Nonempty (GravityDomain p)` aus L1 + `vacuum_gravity_admissible`), die das Ziel implizit mitträgt (§3.1).

Zusammengefasst: fehlen realistisch **vier Lemma-Familien** (L1 Profile/Integrale, L2 Dilatation, L3 Familie samt mengenrestringierter Normabschätzung, L4 Schluss/Nichtleerheits-Buchhaltung). Die im Sammeldossier §10 genannten schweren Analyseinstrumente (Sobolev, Rellich, Morrey, Kompaktheit) werden für T02 **nicht** benötigt – T02 ist unter den acht Zielen das analytisch leichteste, aber formal das am stärksten „integrationslastige“.

---

## 6. Beweisversuche

Alle Versuche liegen unter `/home/error/Dokumente/beweise/forschung/abdeckung/dossiers/beweisversuche/T02/` und wurden mit `bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T02 <Modul>` gegen das strikte Replay (Lauf 8) übersetzt (Lean v4.35.0-rc4, `-DwarningAsError=true`). Kein Versuch enthält `axiom`, `sorry`, `native_decide` oder Zusatzvoraussetzungen in der behaupteten Aussage. `Kontrolle.lean` (Typtest der Namen und algebraischen Kerne) zählt gemäß Kurzanleitung nicht.

**Versuch 1 – `T02A_Positivity.lean` — Typ: (b) Reproduktion.**
- `T02A.gravity_functional_strict_positive : ∀ (p : Parameters) (Q : ℝ), 0 < Q → ∀ (u : GravityDomain p), 0 < gravityFunctional p Q u` – Subtyp-Niveau der Bestandsaussage `gravity_energy_strict_positive` (die dortige Aussage über `gravityEnergy p Q f y` ist definitionsgleich; inhaltlich kein neuer Beweis, daher ehrlich als Reproduktion eingestuft).
- `T02A.gravity_functional_nonnegative : ∀ (p : Parameters) (Q : ℝ), ∀ (u : GravityDomain p), 0 ≤ gravityFunctional p Q u` – Termzerlegung (Ladungsterm ≥ 0 wegen 0 < weightedNorm; drei nichtnegative Terme); geringfügig allgemeiner als der Bestand (kein Q > 0 nötig).
- Ergebnis: **Ende 0**. `#print axioms`: beide Sätze `[propext, Classical.choice, Quot.sound]`.

**Versuch 2 – `T02B_KeinMinimierer.lean` — Typ: (a) neuer Teilbeweis.**
- `T02B.no_minimizer_of_infimum_witness : ∀ (p : Parameters) (Q : ℝ), 0 < Q → SSZPaper.InfimumWitness (gravityFunctional p Q) 0 → ¬ ∃ u, SSZPaper.GlobalMinimum (gravityFunctional p Q) u`.
- Beweisidee: Minimierer hätte Energie 0 (`minimizer_attains_infimum`), strikte Positivität widerspricht. Das deckt **Konjunkt 2 von T02 als eigenständige Aussage** ab – mit genau diesem Typ in keiner Typliste (die Bestandsschablone `collapse_no_global_minimum` braucht statt des Witness die Approximation als Hypothese).
- Ergebnis: **Ende 0**. `#print axioms`: `[propext, Classical.choice, Quot.sound]`.

**Versuch 3 – `T02C_GewichtetesV.lean` — Typ: (a) neuer Teilbeweis.**
- `T02C.amgm_pointwise : ∀ (t w : ℝ), 0 < t → 0 < w → w ≤ t*w^2 + 1/t` (Kern: (w·t−1)² ≥ 0).
- `T02C.weightedV_upper_amgm : ∀ (p) (f) (y) (t : ℝ), 0 < t → GravityAdmissible p f y → weightedV p f y ≤ p.m^2*(t*weightedNorm f y + normSq f/t)`.
  Inhalt: der gewichtete Potentialterm wird durch die AM-GM-Ungleichung e^(−2y) ≤ t·e^(−4y) + 1/t punktweise beherrscht; er geht gegen 0, sobald `normSq f * weightedNorm f y → 0` bei `weightedNorm → ∞` (Wahl t = √(normSq/weightedNorm)). Das ist das zur Sammeldossier-Rechnung komplementäre Mechanismusstück, vollständig integral statt nur skalar.
- `T02C.weightedNorm_lower_of_lapse : ∀ (p) (f) (y) (D : ℝ), 0 < D → GravityAdmissible p f y → (∀ᵐ x ∂volume, D ≤ Real.exp (-y.y x)) → D^4 * normSq f ≤ weightedNorm f y`.
  Inhalt: Mechanismus für das Wachstum der gewichteten Norm (Doppelquadrierung des Lapse; Muster wie in `weighted_integrand_lower`). Für die konkrete Familie ist die mengenrestringierte Variante nötig (§5, L3) – offen benannt, hier nicht kompiliert.
- Ergebnis: **Ende 0**. `#print axioms`: alle drei Sätze `[propext, Classical.choice, Quot.sound]`.

**Versuch 4 – `T02D_Schalensaetze.lean` — Typ: (a) neuer Teilbeweis.**
- `T02D.charge_term_le_of_norm_ge : ∀ (Q N eps : ℝ), 0 < N → 0 < eps → Q^2/(4*eps) ≤ N → Q^2/(4*N) ≤ eps` – das erforderliche Wachstumsziel für weightedNorm (reine Algebra).
- `T02D.gravity_functional_lower_of_lapse : ∀ (p) (d Q : ℝ), 0 < d → (u : GravityDomain p) → (∀ᵐ x ∂volume, d ≤ Real.exp ((u.1.2).y x)) → mstar p*d*Q ≤ gravityFunctional p Q u` – Subtyp-Variante des Hindernisses (Versuch 7 aus §4): **keine** Nullenergiefolge mit uniform nach unten beschränktem Lapse.
- `T02D.gravity_energy_le_amgm : ∀ (p) (Q : ℝ) (f : MatterProfile) (y : SegmentProfile) (t : ℝ), 0 < t → GravityAdmissible p f y → gravityEnergy p Q f y ≤ Q^2/(4*weightedNorm f y) + matterT f + p.m^2*(t*weightedNorm f y + normSq f/t) + W2 p y` – Montage: reduziert die noch fehlende Nullenergiefolge auf vier skalare Grenzwertaussagen (weightedNorm → ∞ mit t·weightedNorm → 0; normSq/t → 0; matterT → 0; W2 → 0).
- Ergebnis: **Ende 0**. `#print axioms`: alle drei Sätze `[propext, Classical.choice, Quot.sound]`.

**Nicht versucht (ehrlich):** die Profile h₀/ζ mit ihren Integralen, der Dilatationskalkül und die Familie selbst (L1–L3). Einschätzung vorab in kleinen `#check`-Schritten (Kontrolle.lean): die benötigten Mathlib-Bausteine (`integral_mono_ae`, `Integrable.const_mul/div_const/add`, `le_div_iff₀`, `pow_two`/`exp_add`-Kern) sind vorhanden; die L1/L2-Arbeit ist kein Namens-, sondern ein echtes Formalisierungsproblem.

---

## 7. Mathematische Einschätzung

Das Ziel ist nach heutigem Stand der Analysis **wahr**; die Beweislast ist elementar. Der Standardweg:

1. Konstruiere explizite C¹-Profile h₀ („(1−r²)₊²“) und ζ (kubische Abschneidung auf B₂) mit nachrechenbaren Integralen (Sammeldossier §1; Literaturklasse: Standardlehrbücher der Variationsrechnung/Sobolev-Räume – die Profile und Rechnungen sind Übungsniveau, keine neuen Instrumente).
2. Dilationskalkül x ↦ x/L: schwache Ableitung skaliert mit L⁻¹, Integrale mit L³ bzw. L (Fubini + Substitution) – Standardfakt aus der Maßintegralrechnung; auch hier kein Sobolev, keine Kompaktheit.
3. Familie f_A = √(Q/(2m))·h(x/R), y_A = −A·ζ(x/R), R = e^(−A): alle vier Energieanteile sind O(e^(−A)) bzw. O(A²e^(−A)); die strikte Positivität ist kernel-geprüft. Damit folgt T02 mit dem bereits kernel-verifizierten Brückensatz `collapse_target_from_profiles` in einer Zeile.

Anders als T03–T08 braucht T02 **weder** Sobolev-Einbettungen, **noch** konzentrierte Kompaktheit, **noch** Trägheitsargumente: die Familie löst das Variationsproblem nicht, sie kollabiert nur. Die fehlenden Lemma-Familien (realistisch **vier**, s. §5) sind: konkrete Profile samt Integralwerten (der bei weitem größte Posten – Polarkoordinaten/Schichtformel bzw. dreifache Fubini-Auswertung in Lean über `Fin 3 → ℝ`), schwache-Gradienten-Identität für C¹, Dilatationskalkül, Familienmontage samt mengenrestringierter Normabschätzung und Nichtleerheitsbuchhaltung. Schätzung: mehrere hundert bis über tausend Zeilen Lean, dominante Unsicherheit die radialen Integralwerte (I₀, T₀, Z₂, Z₄ – im Sammeldossier behauptet mit „beigefügter Kontrollrechnung“, die ich nicht geprüft habe).

Offene Unsicherheiten (nichts geraten): (a) die vier Integralwerte, (b) ob Mathlib für die Schichtformel über `MeasureTheory.volume` auf `Fin 3 → ℝ` einen direkten Satz bereitstellt (sonst Fubini-Auswertung), (c) Aufwand der Kettenregel im Testintegral.

---

## 8. Belege

**Kommandos (alle in dieser Sitzung ausgeführt):**

```bash
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T02 Kontrolle           # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T02 T02A_Positivity     # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T02 T02B_KeinMinimierer # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T02 T02C_GewichtetesV   # ENDE 0
bash /home/error/.local/share/ssz-abdeckung/2026-12-10/dossier_bau.sh T02 T02D_Schalensaetze  # ENDE 0
```

Jedes Protokoll endet mit `ENDE 0` (geprüft mit `tail -n 1 <Modul>.compile.log`). `#print axioms`-Ausgaben (wörtlich):

```
'T02A.gravity_functional_strict_positive' depends on axioms: [propext, Classical.choice, Quot.sound]
'T02A.gravity_functional_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound]
'T02B.no_minimizer_of_infimum_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'T02C.amgm_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'T02C.weightedV_upper_amgm' depends on axioms: [propext, Classical.choice, Quot.sound]
'T02C.weightedNorm_lower_of_lapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'T02D.charge_term_le_of_norm_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
'T02D.gravity_functional_lower_of_lapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'T02D.gravity_energy_le_amgm' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**SHA-256 der Beweisversuch-Quellen** (Verzeichnis `…/dossiers/beweisversuche/T02/`):

| Datei | SHA-256 |
|---|---|
| `Kontrolle.lean` (zählt nicht) | `4df435a87671cd9e17338b0272316c57673884ff0495720ef9530c1614813788` |
| `T02A_Positivity.lean` | `6f5d5c5b17bbaa6513b57d8916c65f31acf153ad7560838d651a9beac84abb98` |
| `T02B_KeinMinimierer.lean` | `108dd5166f0f4f113262643d5cedcdfc2c74f8f65f0c7b3c592df72bb1c20c71` |
| `T02C_GewichtetesV.lean` | `6b144ee54df7bedac6f9736e1d626cf75dab046445a61de0a235b8fa38cdb0fc` |
| `T02D_Schalensaetze.lean` | `8707b57dcc5ba203725ee71ee523e0c6bd23fc077a22849e7644ad5c22024236` |

**Weitere Belegkommandos:**

```bash
sha256sum /home/error/Dokumente/beweise/forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean
# be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5
grep -rn "MatterProfile where\|RealProfile where\|SegmentProfile where" \
  /home/error/Dokumente/beweise/forschung/ssz/gesamtmanuskript/*.lean
# nur SSZEnergyBridges.lean:276 (vacuum : SegmentProfile) – kein konkretes Materieprofil im Bestand
grep -n "UnboundedGravityCollapseTarget" /home/error/.local/share/ssz-abdeckung/2026-12-10/lean/typen/*.txt
# nur als Konklusion der konditionalen Saetze collapse_target_from_profiles / _from_sequence (SSZ-GM.txt:787,793)
# d. h. die Torzeile unbounded_gravity_collapse_closed existiert kernel-seitig nicht.
```

**Gate-Status:** `SSZExactClosureGate.lean` Zeile 15 übersetzt nicht; kein Satz des Typs `∀ p, UnboundedGravityCollapseTarget p` ist in einer Typliste verzeichnet. T02 bleibt offen; die in §6 gelisteten neun Sätze sind die vollständig kernel-verifizierten Bausteine, die ein künftiger Arbeiter direkt verwenden kann.

## 9. Berichtigungen nach der unabhängigen Gegenprüfung (2026-12-10 19:41 UTC)

Die Gegenprüfung (`dossiers/gegenpruefung/T02.md`) bestätigte die Beweisversuche, die Zeilenangaben des Bestands, die Zielaussage und die Definitionen, beanstandete aber drei Stellen des Dossiertexts; sie sind hier berichtigt:

1. **Abschnitt 5, Vorschlag L3 (nicht kompiliert):** Der Kommentar nannte `dilateMatter h 1/R` und `dilateSegment ζ 1/R`. Das widerspricht    der in L2 festgelegten Konvention (`dilateMatter f L` ist x ↦ f(x/L); `normSq` skaliert mit L³, `matterT` mit L). Für die Familie    f_A(x) = h(x/R) mit R = e^(−A) ist das Argument R. Wörtlich mit 1/R würde `matterT` wie e^(A) wachsen und die Schranke wäre unerweisbar.
2. **Abschnitt 2.1:** Der Subtyp von `GravityDomain` gibt der Quelltext als `{u : MatterProfile × SegmentProfile // GravityAdmissible p u.1 u.2}`    wieder (Zeile 126), nicht mit `u.1.1 u.1.2`. In der Zeile zu `gravityFunctional` ist `u.1.1 u.1.2` richtig, weil `u` dort Element des Subtyps ist.
3. **Abschnitt 2.4:** `infimum_witness_unique` steht in SSZ-GM.txt bei Zeile 2661 (nicht 2649ff).

**Neues Prüfergebnis (nicht in Lean):** Die Gegenprüfung hat die vier Radialintegrale selbst nachgerechnet (symbolische Bruchrechnung mit Simpson-Kontrolle; h₀ = (1−r²)₊², ζ = 1−3(r−1)²+2(r−1)³) und bestätigt: I₀ = 512π/3465, T₀ = 512π/315, Z₂ = 384π/35, Z₄ = 1440π/77, alle exakt. Der in Abschnitt 0 und Abschnitt 3 offengelegte Vorbehalt „nicht unabhängig verifiziert“ gilt damit als durch die Gegenprüfung ausgeräumt; ein kernelgeprüfter Beweis dieser Integrale steht weiter aus (Kandidat L1). Das Ziel bleibt OPEN, formal PARTIALLY_FORMALIZED; 0 von 9 Zielen geschlossen.
