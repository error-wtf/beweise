# Einzeldossier T07: `QuarticSmallChargeTarget`

**Stand:** 11. Dezember 2026 (Europe/Berlin). Verfasser: Arbeitskraft `error` (kein root), Auftrag
`/home/error/.local/share/ssz-abdeckung/2026-12-10/auftraege/dossier-T07.md`.
**Arbeitszweig:** `research/prime-inversion-traversal` im Repo `/home/error/Dokumente/beweise`.
Replay-Basis (Bauausgaben): Lauf 12, `/home/error/.local/share/lean-pruefung/scratch/replay-voll-12/bau`.

## 0. Kopf

| Feld | Wert |
|---|---|
| Ziel-ID | T07 |
| Vollständiger Lean-Name | `SSZPaper.Analytic.QuarticSmallChargeTarget` |
| Definition | `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean`, Zeilen 167–171 |
| SHA-256 der Zieldatei | `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` |
| Torzeile | `SSZExactClosureGate.lean`, Zeile 19: `#check (quartic_small_charge_closed : ∀ p : Parameters, QuarticSmallChargeTarget p)` |
| Torstatus | **ROT** (erwartet): Log `/home/error/.local/share/lean-pruefung/scratch/replay-voll-12/logs/SSZ-GM__SSZExactClosureGate.compile.log` meldet an 19:8 `error(lean.unknownIdentifier): Unknown identifier 'quartic_small_charge_closed'` und an 30:14 denselben Fehler für die `#print axioms`-Zeile. Es gibt kein Zertifikat `quartic_small_charge_closed`. |
| Status mathematisch — formale Zielformulierung (so wie sie in den Lean-Dateien steht) | **REFUTED** (kernel-verifiziert): `¬ SSZPaper.Analytic.QuarticSmallChargeTarget p`, Axiombasis `[propext, Classical.choice, Quot.sound]`. Mechanismus: die Testklasse von `WeakGradient` (`SSZAnalyticTargets.lean:20–24`, `ContDiff ℝ ⊤` mit kompaktem Träger) ist trivial — `⊤ : WithTop ℕ∞` ist in der gepinnten Mathlib `ω`, also analytisch (Mathlib `FTaylorSeries.lean:118` und `ContDiff/Defs.lean:1195`, `contDiff_omega_iff_analyticOnNhd`), jede Testfunktion ist nach dem Identitätssatz identisch 0, und `y.grad` ist von `y.y` entkoppelt. Die Kollapsfamilie der T06-Beweisversuche (B01/B02, kompiliert 11.12.2026 01:18, ENDE 0) liefert `quartic_functional_arbitrarily_small` und `quartic_infimum_zero` (= `InfimumWitness E_Q 0` für jedes `Q`); mit der Eindeutigkeit des Zeugen (`infimum_witness_unique`) widerruft das jeden positiven Zeugen. Eigene Sonden des Korrekturlaufs gegen Lauf 13 (ENDE 0, nur Standardaxiome) bestätigen `sonde_T07_falsch : ¬ QuarticSmallChargeTarget p` und `sonde_weak_zero : ∀ F, WeakGradient F (fun _ _ => 0)`; dieselbe Widerlegung trägt für `QuarticPositiveInfimumTarget` die abgeschlossene T06-Gegenprüfung (`gegenpruefung/T06.md`, Urteil BESTÄTIGT). |
| Status mathematisch — beabsichtigte H¹-Lesart des Manuskripts | **OPEN** – nicht widerlegt, nicht bewiesen. Die Widerlegung trifft nur die defekte Testklasse der formalen Formulierung, nicht die gemeinte Mathematik (Carmens analytische Konstruktion bleibt unberührt). Der Bindungsanteil ist im Sammeldossier §2.2 analytisch vollständig ausgeführt (explizite Profile, Konstanten, Zertifikat, ausdrücklich „auch im quartischen Modell“, Zeilen 191–195); der Positivitäts- und der Minimiereranteil hängen am nicht formalisierten Morrey-Interpolationssatz (§8.1–8.2) bzw. an Kompaktheitsargumenten (§5–6, §8.3), die im Manuskript nur im Aufriss vorliegen und deren Anwendung auf die formal definierten Funktionenklassen §0 (Zeilen 68–71) ausdrücklich als offene Lean-Aufgabe benennt. Kein Kernelbeweis. |
| Status formal | **PARTIALLY_FORMALIZED** – Zielaussage als `Prop` definiert und im Replay kerngeprüft (`SSZAnalyticTargets`, REGISTER: Forschung, STRENG_NANODA); die vollständige Reduktion von T07 auf drei Eingaben (positiver Infimum, Bindungsprofil, Minimiererexistenz/Kompaktheit) ist als Replay-Satz und in den Versuchen a/b/e/i/l formalisiert. Zur formalen Lage der Eingaben (Berichtigung nach der Gegenprüfung): die Nichtleere von `QuarticDomain p` ist **bewiesen** — `T03ProfilBasis.nonempty_flat` (Protokoll 11.12.2026 00:21:17, ENDE 0, vor dem Dossier-Stand 01:07:23) plus Korpus-Satz `flatToQuartic` (`SSZEnergyBridges.lean:314–316`); seit 11.12.2026 01:18 zusätzlich als eigener Satz `nonempty_quarticDomain` in B01 (Beweisversuche T06, ENDE 0); im Korrekturlauf als `sonde_nonempty_quartic` gegen Lauf 13 nachgebaut (ENDE 0, Standardaxiome). Kein Satz der Typlisten liefert die übrigen Eingaben mit konkreten Instanzen; die kompilierten Profile der formalen Klasse sind bislang Vacuitätsprofile (Feldgradient identisch 0). |
| Verifikation | **LEAN_OK** für alle 14 Sätze der 11 übersetzten Beweisversuche (je `#print axioms` = `[propext, Classical.choice, Quot.sound]`, Bau gegen Lauf-12-Bauausgaben mit `-DwarningAsError=true`; kein Nanoda-Lauf für Versuche). **NANODA_OK** (Replay, Lauf Stand 2026-12-10T22:44:48Z, REGISTER.md) für die zitierten Quellensätze. Das **Ziel selbst** ist durch keinen Versuch verifiziert; das Tor bleibt rot. |
| Zählstand | Es bleiben **0 von 9 Zielen geschlossen**; dieses Dossier ändert das nicht (kein übersetzter Zielbeweis vorhanden). |

## 1. Zielaussage

Wörtlich aus `SSZAnalyticTargets.lean` (Zeilen 167–171):

```lean
def QuarticSmallChargeTarget (p : Parameters) : Prop :=
  ∃ Q0 > 0, ∀ Q, 0 < Q → Q < Q0 →
    ∃ e, SSZPaper.InfimumWitness (quarticFunctional p Q) e ∧
    0 < e ∧ e < p.m*Q ∧
    ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u
```

Elaborierter Typ (Sonde im Arbeitsbereich): `QuarticSmallChargeTarget : Parameters → Prop`.
Torform (Gate Zeile 19): `∀ p : Parameters, QuarticSmallChargeTarget p` **ohne zusätzliche
Voraussetzungen**; `Parameters` trägt bereits `0 < m`, `0 < lam`, `lam < m^2`, `0 < b`, `0 < G`,
`0 < ell` (`SSZAnalyticTargets.lean:48–59`).

In mathematischer Schreibweise (Quantorreihenfolge exakt wie im Lean-Text; `E_Q := quarticFunctional p Q`
auf `X := QuarticDomain p`, `InfimumWitness E e` ⟺ [`∀ x, e ≤ E x` und `∀ eps > 0, ∃ x, E x < e + eps`,
`SSZVariationalLogic.lean:15–16`], `GlobalMinimum E u` ⟺ `∀ z, E u ≤ E z`, [`SSZVariationalLogic.lean:12–13`]):

> Es gibt eine Ladungsschwelle `Q0 > 0`, sodass für jede Ladung `Q` mit `0 < Q < Q0` gilt:
> Es gibt ein reelles `e` mit
> 1. `e` ist Infimumswert von `E_Q` (untere Schranke plus Approximation),
> 2. `0 < e`,
> 3. `e < m·Q` (strikte Bindung des Infimums unter die freie Schwelle),
> 4. es gibt `u ∈ X` mit `E_Q(u) ≤ E_Q(z)` für alle `z ∈ X` – das Infimum wird angenommen.
>
> Da `InfimumWitness` eindeutig ist (`SSZPaper.infimum_witness_unique`, Typliste SSZ-GM.txt:2661) und ein
> Minimierer den Zeugenwert annimmt (`SSZPaper.minimizer_attains_infimum`, SSZ-GM.txt:2669), besagt T07:
> für alle hinreichend kleinen positiven Ladungen ist der quartische Energieinfimum positiv, strikt
> kleiner als `m·Q` und wird von einer zulässigen Konfiguration angenommen.

## 2. Vollständige Entfaltung

Alle Pfadangaben relativ zu `forschung/ssz/gesamtmanuskript/`; Zeilen geprüft am Quelltext
(SHA-256 von `SSZAnalyticTargets.lean` siehe Kopf; `SSZPotential.lean`,
`SSZVariationalLogic.lean`, `SSZEnergyBridges.lean`, `SSZClosureLogic.lean`, `SSZQuarticPlateau.lean`
im Replay-Zustand des Laufs 2026-12-10T22:44:48Z).

### 2.1 Grundobjekte

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `Space` | `Fin 3 → ℝ` (Koordinatenraum) | `SSZAnalyticTargets.lean:16` |
| `WeakGradient f g` | schwache Ableitung getestet gegen glatte kompakt getragene Testfunktionen (Produkt-Lebesgue-Maß) | `SSZAnalyticTargets.lean:20–24` |
| `RealProfile` | reelles H¹-Profil: `f`, `grad`, `MemLp f 2 volume`, `MemLp (grad i) 2 volume`, `weak` | `SSZAnalyticTargets.lean:27–32` |
| `MatterProfile` | zwei reelle Komponenten (`re`, `im`) | `SSZAnalyticTargets.lean:35–37` |
| `SegmentProfile` | homogenes H¹-Feld mit L⁶-Funktion und L²-Gradient, Vakuumrandwert im L⁶-Sinn | `SSZAnalyticTargets.lean:41–46` |
| `Parameters` | `m, lam, b, G, ell` mit sechs Positivitäts-/Schrankenfeldern | `SSZAnalyticTargets.lean:48–59` |
| `mstar p` | `√(m² − λ)` | `SSZAnalyticTargets.lean:61` |
| `potential p u` | `SSZPaper.saturatingPotential (m²−λ) λ b u` | `SSZAnalyticTargets.lean:63–64` |
| `saturatingPotential m2 lam b u` | `m2*u + lam/b*log(1+b*u)` | `SSZPotential.lean:10–11` |
| `density f x` | `(re.f x)² + (im.f x)²` | `SSZAnalyticTargets.lean:66–67` |
| `matterGradientSq f x` / `fieldGradientSq y x` | Gradientenquadratsummen | `SSZAnalyticTargets.lean:69–70` bzw. `72–73` |
| `normSq f` | `∫ density f` | `SSZAnalyticTargets.lean:75` |
| `matterT f` | `∫ matterGradientSq f` | `SSZAnalyticTargets.lean:76` |
| `matterV p f` | `∫ potential p (density f)` | `SSZAnalyticTargets.lean:77–78` |
| `weightedNorm f y` | `∫ exp(−4·y y)·density f` | `SSZAnalyticTargets.lean:80–81` |
| `weightedV p f y` | `∫ exp(−2·y y)·potential p (density f)` | `SSZAnalyticTargets.lean:82–84` |
| `W2 p y` | `(∫ fieldGradientSq y)/(8π·G)` | `SSZAnalyticTargets.lean:85–86` |
| `W4 p y` | `ell²/(8π·G)·∫ exp(2·y y)·(fieldGradientSq y)²` | `SSZAnalyticTargets.lean:87–89` |

### 2.2 Admissibilität, Funktional, Ziel

| Name | Bedeutung | Datei:Zeile |
|---|---|---|
| `FlatAdmissible p f` | `0 < normSq f` + drei Integrabilitäten | `SSZAnalyticTargets.lean:92–95` |
| `GravityAdmissible p f y` | `FlatAdmissible` + `0 < weightedNorm f y` + drei gewichtete Integrabilitäten | `SSZAnalyticTargets.lean:97–101` |
| `QuarticAdmissible p f y` | `GravityAdmissible` + `Integrable (fun x => exp(2·y y)·(fieldGradientSq y)²)` | `SSZAnalyticTargets.lean:108–111` |
| `QuarticDomain p` | `{u : MatterProfile × SegmentProfile // QuarticAdmissible p u.1 u.2}` | `SSZAnalyticTargets.lean:129–130` |
| `flatEnergy`/`gravityEnergy`/`quarticEnergy` | `Q²/(4·normSq)+matterT+matterV`; `Q²/(4·weightedNorm)+matterT+weightedV+W2`; letzteres `+W4` | `SSZAnalyticTargets.lean:113–114`, `116–118`, `120–122` |
| `quarticFunctional p Q` | `fun u => quarticEnergy p Q u.1.1 u.1.2` auf `QuarticDomain p` | `SSZAnalyticTargets.lean:138–139` |
| `SSZPaper.GlobalMinimum` | `∀ z, E x ≤ E z` | `SSZVariationalLogic.lean:12–13` |
| `SSZPaper.InfimumWitness` | `(∀ x, e ≤ E x) ∧ (∀ eps > 0, ∃ x, E x < e + eps)` | `SSZVariationalLogic.lean:15–16` |
| `QuarticSmallChargeTarget` | Zielaussage (Abschnitt 1) | `SSZAnalyticTargets.lean:167–171` |
| `MinimizingSequence` | `InfimumWitness E e ∧ Tendsto (E ∘ seq) atTop (nhds e)` (nur für T08-Kontext relevant) | `SSZAnalyticTargets.lean:193–195` |
| `SSZPaper.Plateau.J4/H4` | `weightedNorm u.1.1 u.1.2` bzw. `matterT + weightedV + W2 + W4` (Skalenstruktur) | `SSZQuarticPlateau.lean:169–170`, `172–173` |
| `SSZPaper.Analytic.vacuum` | explizites Nullfeld als `SegmentProfile` | `SSZEnergyBridges.lean:276–281` |
| `SSZPaper.Analytic.flatToQuartic` | Einbettung `(f, vacuum)` in `QuarticDomain p` | `SSZEnergyBridges.lean:314–316` |

### 2.3 Der Potentialterm

`saturatingPotential` ist genau das gesättigte Potential des Sammeldossiers §0 (Zeilen 29–32):
`P(u) = m_*²·u + (λ/b)·log(1+b·u)` mit `m_*² = m² − λ` (`mstar_square`,
`SSZEnergyBridges.lean:21–23`). Kerngeprüfte Schranken: `potential_lower`/`potential_upper`
(`SSZPotential.lean:16–23` bzw. `25–37`): für `u ≥ 0` gilt `m2·u ≤ P(u) ≤ (m2+λ)·u`, daraus
`m_*²·u ≤ potential p u ≤ m²·u` (`concrete_potential_lower/upper`, `SSZEnergyBridges.lean:30–40`)
und `0 ≤ potential p u` (`concrete_potential_nonnegative`, `SSZEnergyBridges.lean:42–44`). Der
attraktive Anteil `H(u) = m²u − P(u)` ist nichtnegativ und `≤ λ·u` (`attraction_nonnegative`,
`attraction_linear_bound`, `SSZPotential.lean:44–55`).

## 3. Trivialitäts- und Wahrheitsprüfung

**3.1 Ist das Ziel für alle `p` wahr?** Für die *formale* Zielformulierung: **nein — sie ist widerlegt** (kernel-verifiziert;
vom Korrekturlauf bestätigt). Mechanismus: die Testklasse von `WeakGradient` (`SSZAnalyticTargets.lean:20–24`,
`ContDiff ℝ ⊤` mit kompaktem Träger) ist trivial — `⊤ : WithTop ℕ∞` ist in der gepinnten Mathlib `ω`, also analytisch
(Mathlib `FTaylorSeries.lean:118`, `ContDiff/Defs.lean:1195`), jede Testfunktion ist nach dem Identitätssatz identisch 0,
und `y.grad` ist von `y.y` entkoppelt. Die Kollapsfamilie der T06-Beweisversuche (B01/B02) liefert für jedes `Q`
`InfimumWitness E_Q 0`; die Eindeutigkeit des Zeugen widerruft `0 < e`. Eigene Sonden des Korrekturlaufs gegen
Lauf 13: ENDE 0, nur Standardaxiome. Für die *beabsichtigte* H¹-Lesart des Manuskripts ändert das nichts: dort sind
die drei Klauseln analytisch jeweils mit einem konkreten Programm versehen (Details §5/§7):

- *Positive Infimumswerte* (`0 < e`-Anteil ohne Minimierer): Sammeldossier §8.2 (Zeilen 567–600) leitet
  aus der Interpolationsungleichung §8.1 für `u = (1−e^{y/2})₊` (Zeile 569, nur die negative Feldseite)
  die Morrey-Würfelschranke `‖u‖_∞³ ≤ C_-·E` mit `C_- = 3√3·G/ℓ` (Zeile 582) her und folgert
  `e_4(Q) ≥ min(ℓ/(24√3·G), m_*·Q/4) > 0` (Zeile 591). Die beidseitige Variante (`v = min(1, e^{y/2}−1)`)
  gehört zu §8.3 mit `C_+ = 6√3·G/ℓ` (Zeile 611).
- *Strikte Bindung `e < m·Q`*: Sammeldossier §2.2 (Zeilen 162–195): verdünntes Profil
  `f_R = √(Q/(2m))·R^{-3/2}·h(x/R)` (`I = Q/(2m)`, `T = 11Q/(2mR²)`) plus flaches weites Feld
  `y_R = −(δ/R)·ζ(x/R)` mit `δ = mQ/(2a_G·Z₂) = 35GmQ/96` (Zeile 174); Taylor (Zeilen 181–188) gibt
  `E^4_Q ≤ mQ − mQδ/(2R) + B/R²` mit `B = mQ(4+e²)δ² + 11Q/(2m) + a_G·ℓ²·Z₄·δ⁴`; jedes
  `R > max(1, δ, 2B/(mQδ))` (Zeile 190) ist ein striktes Zertifikat – **für jedes `Q > 0`**, und
  ausdrücklich „auch im quartischen Modell“ (Zeilen 191–195). Der entscheidende Punkt: die Feldtiefe
  `t = δ/R` geht mit `R → ∞` gegen 0, der quartische Term bleibt `≤ a_G·ℓ²·Z₄·δ⁴/R⁵` und stört nicht
  (eigene Nachrechnung, bestätigt die Manuskriptrechnung; eine Fixierung der Tiefe statt von δ wäre
  am W⁴-Term gescheitert).
- *Minimiererexistenz*: Sammeldossier §5–6 und §8.3 (Zeilen 602–632): für `Q < Q0 := E_*/m =
  ℓ/(48√3·G·m)` (Zeile 622) mit `E_* = 1/(8C_+)`, `C_+ = 6√3·G/ℓ` (Zeilen 611, 614) liegen alle
  hinreichend guten minimierenden Folgen im beidseitig lapse-beschränkten Bereich `1/4 ≤ e^y ≤ 9/4`;
  dann liefern schwache Kompaktheit, untere Halbstetigkeit (inkl. W⁴ über `v = e^{y/2}−1`) und
  uniforme Konvexität von L²/L⁴ den Minimierer (§6, Zeilen 414–454).

**3.2 Leere zulässige Klasse.** Wäre `QuarticDomain p` leer, so wäre die zweite Klausel von
`InfimumWitness` (`∀ eps > 0, ∃ x, …`) unerfüllbar und T07 **falsch**, nicht trivial erfüllt. Versuch c
(`T07c_nichtleere.lean`) formalisiert genau das: T07 impliziert `Nonempty (QuarticDomain p)`.
Die umgekehrte Richtung ist ebenfalls erledigt, und zwar *formal*: `Nonempty (QuarticDomain p)` folgt in
zwei Zeilen aus `T03ProfilBasis.nonempty_flat` (kompiliert 11.12.2026 00:21:17, ENDE 0 — vor dem
Dossier-Stand 01:07:23) und dem Korpus-Satz `flatToQuartic` (`SSZEnergyBridges.lean:314–316`); seit
11.12.2026 01:18 steht sie zusätzlich als eigener Satz `nonempty_quarticDomain` in B01 (Beweisversuche
T06, ENDE 0). Die Gegenprüfung beanstandete die vorher hier behauptete Abhängigkeit von der schwachen
Gradientenidentität (Versuch g) zutreffend: für die Nichtleere der *formalen* Klasse genügt der
Vacuitätsweg (`grad = 0`, `WeakGradient` mit Nullfeld), der Divergenzsatz ist dafür nicht nötig.
In `SSZ-GM.txt` kommt `Nonempty (…QuarticDomain…)` weiterhin nur als *Hypothese* vor (Zeilen 970, 976;
ebenso `FlatDomain`/`CapDomain` in 865, 268, 779) — die Typlisten des Replays sind von dieser Korrektur
nicht berührt. Für die *beabsichtigte* H¹-Lesart (ein Profil mit gekoppeltem, nicht-vacuem Gradienten)
bleibt der Divergenzsatz-Weg offen und gehört zur gemeinsamen Reparatur der Testklasse (§5).

**3.3 Redundanz der Konjunkte.** Die Konjunktion ist *nicht minimal*: die Klausel `0 < e` folgt aus
den übrigen. Versuch k (`T07k_minimierer_positivitaet.lean`) beweist kerngeprüft: mit
`InfimumWitness`, `GlobalMinimum u` und `0 < Q` gilt `quarticFunctional p Q u = e` und `0 < e`
(`minimizer_attains_infimum` + `gravity_energy_strict_positive` + `W4 ≥ 0`). Die Schranke
`e < p·m·Q` ist dagegen **nicht** redundant: ohne Bindungsprofil ist sie unerreichbar (Versuch a zeigt,
dass sie genau aus `QuarticPositiveInfimumTarget` + Bindungsprofil folgt; für das flache Modell ist
bekannt, dass kleine Ladungen ungebunden sind — im quartischen Modell trägt die Bindung §2.2).

**3.4 Randfälle und Schieflagen.**
- `Q = Q0` selbst: T07 behauptet nichts (striktes `Q < Q0`). Verträglich mit T09
  (`FinitePlateauTarget`, `SSZQuarticPlateau.lean:210–217`), wo an `Q = QStar` kein Minimierer
  behauptet wird. Verträglichkeit T07/T09 überhaupt: beide sind ∃-Aussagen über Schwellen;
  Widerspruch entstünde nur, wenn der T07-Zeuge `Q0` über dem T09-Zeugen `QStar` läge und im
  Überlappungsintervall beide Minimierer behaupteten und verneinten — T09 verneint Minimierer nur für
  `Q > QStar`, T07 behauptet sie nur für `Q < Q0`; beide Aussagen können koexistieren, sobald
  `Q0 ≤ QStar` gewählt wird. Im Sammeldossier ist `Q0 = ℓ/(48√3·G·m)` (§8.3, Zeile 622) und
  ausdrücklich „hinreichend, nicht die optimale kritische Ladung“ (Zeile 630).
- `e = 0` als Zeuge: durch den positiven Infimumswert ausgeschlossen (§8.2); kernelseitig würde
  `lower_bound_excludes_zero_infimum` (Typliste SSZ-GM.txt:2665) mit einer uniformen unteren Schranke
  `∃ a > 0, ∀ u, a ≤ E u` (aus `quartic_functional_positive_bound` + `LowEnergyLapse`) dasselbe liefern.
- ℚ versus ℝ: alle Quantoren laufen über ℝ; `InfimumWitness` quantifiziert über `eps : ℝ`; keine
  Abzählbarkeitsfalle.
- Quantorreihenfolge: `Q0` hängt nur von `p` ab (nicht von `Q`); `e` und `u` dürfen von `Q` abhängen —
  das ist die gemeinte Aussage; eine schiefere Lesart gibt es nicht, da `Q0` der äußere Zeuge ist.
- Die Aussage ist für große `Q` bewusst **leer** (nur `Q < Q0`); sie ersetzt nicht T06/T08.

**3.5 Fazit der Wahrheitsprüfung.** Für die *beabsichtigte* H¹-Lesart: keine Stelle, an der das Ziel leer,
trivial oder schief wäre; eine nachweislich überflüssige Konjunkt (`0 < e`, Versuch k) und die vormals
vermutete Nichtleere-Abhängigkeit (Versuch c; heute erledigt, §3.2) sind dokumentiert. Für die *formale*
Zielformulierung gilt dagegen §3.1: sie ist widerlegt — die Vacuität der Testklasse erzwingt den
Zeugenwert 0 und widerruft `0 < e`. Die Behauptung des Sammeldossiers, die Bindung §2.2 reiche auch im
quartischen Modell, habe ich am Termverhalten (W⁴ = `a_G ℓ² Z₄ δ⁴/R⁵` vs. linearer Gewinn `mQδ/R`)
nachgerechnet und bestätigt gefunden.

## 4. Was in Lean bereits bewiesen ist

Alle folgenden Namen und Typen sind wörtlich aus `SSZ-GM.txt` (Typen des Replays, Lauf
2026-12-10T22:44:48Z, STRENG_NANODA) abgeschrieben; Zeilenangaben der Typliste in Klammern.

**Reduktionskette zum Ziel selbst:**
- `SSZPaper.Analytic.quartic_existence_from_compactness` (SSZ-GM.txt:281), Typ:
  `∀ (p : Parameters), QuarticPositiveInfimumTarget p → (∀ Q > 0, ∃ u, quarticFunctional p Q u < p.m * Q) → QuarticCompactnessTarget p → QuarticSmallChargeTarget p` — **der zentrale Brückensatz**: T07 = T06 ∧ Bindung ∧ T08 (bewiesen in `SSZClosureLogic.lean:203–218`; Quelle `SSZPaperAll`-Import).
- `SSZPaper.minimizing_sequence_from_witness` (SSZ-GM.txt:305): `∀ {X} (E : X → ℝ) (e : ℝ), InfimumWitness E e → ∃ seq, MinimizingSequence E e seq` —_approximierende Folgen ohne Kompaktheitsannahme.
- `SSZPaper.infimum_witness_unique` (2661), `SSZPaper.minimizer_attains_infimum` (2669), `SSZPaper.lower_bound_excludes_zero_infimum` (2665).

**Positiver Infimum (T06-Programm):**
- `SSZPaper.Analytic.quartic_positive_infimum_from_morrey` (974): `Nonempty (QuarticDomain p) → (∀ Q > 0, ∃ C > 0, MorreyCubeBound p Q C) → QuarticPositiveInfimumTarget p`.
- `SSZPaper.Analytic.quartic_positive_infimum_from_lapse` (968): `Nonempty (QuarticDomain p) → (∀ Q > 0, ∃ E0 > 0, LowEnergyLapse p Q E0) → QuarticPositiveInfimumTarget p`.
- `SSZPaper.Analytic.morrey_cube_yields_lapse` (923) und `lapse_from_cube_bound` (909): `MorreyCubeBound p Q C` mit `0 < C` liefert `LowEnergyLapse p Q (1/(8*C))`.
- `SSZPaper.Analytic.quartic_functional_positive_bound` (954): `0 < Q → 0 < E0 → LowEnergyLapse p Q E0 → ∃ a > 0, ∀ u, a ≤ quarticFunctional p Q u`.
- `SSZPaper.Analytic.quartic_functional_gap` (947): `LowEnergyLapse p Q E0 → ∀ u, min E0 (mstar p * Q / 4) ≤ quarticFunctional p Q u`.
- `SSZPaper.Analytic.two_sided_lapse_from_morrey` (288) und `general_budget_lower_lapse` (1749), `arbitrary_budget_upper_lapse` (1739): beidseitige Lapse-Schranken aus den beiden Würfelschranken-Varianten (`TwoSidedMorreyCubeBound`, `UpperTruncatedMorreyCubeBound` — beides *Propositionen*, keine Axiome: `SSZClosureLogic.lean:157–159`, `SSZQuarticGlobal.lean:95–98`).

**Energie-Grundschranken:**
- `SSZPaper.Analytic.gravity_energy_strict_positive` (898): `0 < Q → GravityAdmissible p f y → 0 < gravityEnergy p Q f y`.
- `SSZPaper.Analytic.W4_nonnegative` (755), `gravity_energy_lower_of_lapse` (888).
- `SSZPaper.Analytic.flat_functional_coercive` (858): `mstar p * Q + matterT f ≤ flatFunctional p Q f`; `flat_infimum_lower` (863) mit `Nonempty (FlatDomain p)`.

**Vakuum-Einbettung (flach → quartisch):**
- `SSZPaper.Analytic.flatToQuartic_energy` (853): `quarticFunctional p Q (flatToQuartic p f) = flatFunctional p Q f`.
- `SSZPaper.Analytic.quartic_infimum_le_flat` (962): `InfimumWitness (quarticFunctional p Q) eR → InfimumWitness (flatFunctional p Q) eF → eR ≤ eF` (das quartische Infimum ist höchstens das flache).
- `SSZPaper.Analytic.vacuum_gravity_admissible` (1015), `flatToQuartic._proof_1` (843).

**Plateau-Struktur (Skalenstruktur in `s = Q²`):**
- `SSZPaper.Plateau.concrete_energy_identity` (1789): `quarticFunctional p Q u = energy (J4 p) (H4 p) (Q^2) u`.
- `SSZPaper.Plateau.concrete_J_positive` (1785): `0 < J4 p u`.
- `SSZPaper.Plateau.infimum_monotone` (1837), `infimum_concave` (1827): `e(s)` ist monoton und konkav in `s = Q²`.
- `SSZPaper.Plateau.plateau_excludes_attainment` (1877) und `concrete_plateau_no_minimum` (1795): gleiche Infimumswerte bei `q < Q` schließen den Minimierer bei `Q` aus.
- `SSZPaper.Plateau.plateau_from_upper_and_lower` (1886).
- `SSZPaper.binding_below_energy_threshold` (1760): `0 < m → 0 < C → Q ≤ 1/(m*C) → e < m*Q → e < 1/C`.

**Abgedeckt/nicht abgedeckt:** Formalisiert sind damit sämtliche *Ordnungs- und Schrankenlogik* um T07
(Reduktion auf drei Eingaben, Positivität aus Minimierer, Approximationsfolgen, Monotonie/Konkavität,
Ausschluss bei Plateau). **Nicht abgedeckt** sind die drei analytischen Eingaben selbst: (i)
`Nonempty (QuarticDomain p)`, (ii) `MorreyCubeBound`/`LowEnergyLapse` für konkrete `C, E0` (der
Sobolev–Morrey-Kern), (iii) das Bindungsprofil `∃ u, quarticFunctional p Q u < p.m * Q` und (iv) die
Minimiererexistenz (T08-Kern). Kein Satz der Typlisten berührt (ii)–(iv) mit konkreten Instanzen, und
(i) kommt nur als Hypothese vor (durch grep über `SSZ-GM.txt` verifiziert).

## 5. Die Lücke

Die fehlenden Aussagen, als präzise Lean-Formulierungen im Namespace `SSZPaper.Analytic` — nach der
Gegenprüfung mit Korrekturlauf: **L2–L4 sind unbewiesen** und bewusst als Vorschläge (nicht als Sätze)
notiert; **L1 ist als formale Aussage erledigt** (Vacuitätsweg statt Divergenzsatz), ihr inhaltlicher
Kern (ein nicht-vacues H¹-Profil) geht in die Reparatur der Testklasse ein:

```
-- L1 (ERLEDIGT als formale Aussage; ursprünglicher Vorschlag, nun nicht mehr offen):
--   theorem quartic_domain_nonempty_PROPOSAL : Nonempty (QuarticDomain p)
-- Beweis ohne Divergenzsatz: T03ProfilBasis.nonempty_flat (ENDE 0, 11.12.2026 00:21:17)
-- + Korpus-flatToQuartic (SSZEnergyBridges.lean:314–316); seit 11.12.2026 01:18 als
-- eigener Satz nonempty_quarticDomain in B01 (Beweisversuche T06, ENDE 0). Die so
-- entstehenden Profile der formalen Klasse sind Vacuitätsprofile (Feldgradient
-- identisch 0). Ein konkretes, nicht-vacues H¹-Profil (Mathlib-`ContDiffBump`,
-- grad = fderiv, weak via Divergenzsatz) bleibt offen und gehört zur Reparatur
-- der formalen Testklasse; Versuch g dokumentiert dessen Bruchstelle, Versuch h
-- die kompilierten Profil-Hilfsresultate.

-- L2 (Morrey-Kern, Sammeldossier §8.1–8.2, Konstante C_- = 3·√3·G/ℓ):
theorem morrey_cube_bound_quartic_PROPOSAL (Q : ℝ) : ∃ C > 0, MorreyCubeBound p Q C
-- (aus ihr folgt T06 kernelseitig bereits: quartic_positive_infimum_from_morrey)

-- L3 (Bindungsprofil, Sammeldossier §2.2, Zertifikat δ = 35·G·m·Q/96):
theorem quartic_binding_profile_PROPOSAL : ∀ Q > 0, ∃ u : QuarticDomain p,
  quarticFunctional p Q u < p.m * Q
-- Analytisch vollständig ausgeführt (§2.2, Zeilen 162–195, „auch im quartischen Modell“);
-- formal fehlen: konkrete Profile h, ζ, Admissibilität von (f_R, y_R), die Integralwerte
-- I = Q/(2m), T = 11Q/(2mR²), W₂ = a_G·Z₂·δ²/R, W₄ ≤ a_G·ℓ²·Z₄·δ⁴/R⁵, Exp-Taylorschranken.

-- L4 (Kompaktheits-/Minimiererkern, T08; dringt direkt in T07 ein):
-- Siehe Einzeldossier T08; im Rahmen von Versuch l genügt die Minimiererexistenz
-- für minimierende Folgen auf (0, Q0).
```

**Warum diese schwer sind.**
- L1 (formal erledigt, siehe Block oben): die Nichtleere braucht keinen Divergenzsatz. Der Aufwand
  betrifft nur den *inhaltlichen* Kern (nicht-vacues H¹-Profil für die beabsichtigte Lesart): die
  `weak`-Komponente von `RealProfile` verlangt für *alle* glatten kompakt getragenen Tests
  `∫ f·∂ᵢtest = −∫ gᵢ·test` — den mehrdimensionalen Integrationssatz (Mathlib:
  `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`, boxbasiert) übertragen auf
  beliebige Träger. Versuch g dokumentiert genau diese Bruchstelle.
- L2: Die Würfelschranke ist der nicht-standardmäßige Analysekern (Interpolation von L²-, H¹- und
  L⁴-Anteilen mit ausgerechneter Konstante, §8.1); sie bindet die ∞-Norm von `e^{y/2}−1` an das
  Energiebudget `W₂ + W₄`.
- L3: Analytisch fertig, formal treppenreich: explizite skalierte Profile, vier konkrete
  Integralauswertungen, Taylor mit Lagrange-Rest, Zertifikatswahl `R`.
- L4: Konzentrierte Kompaktheit (Vanishing/Dichotomy-Ausschluss §5), schwache Unterhalbstetigkeit
  des quartischen Gradiententerms über die Lipschitz-Transformation `v = e^{y/2}−1` (§6), uniforme
  Konvexität von L²/L⁴, essentielle uniforme Feldkonvergenz. Der schwierigste Block; er ist als
  eigenes Ziel T08 geführt.

**Abhängigkeitsordnung:** L1 → (L2) → T06-Anteil von T07; L1 ∧ L3 → Bindungsklausel; L4 →
Minimiererklausel. Versuch l zeigt, dass T07 genau die drei lokalen Eingaben auf (0, Q0) braucht und
keine darüber hinaus.

## 6. Beweisversuche

Ordner `forschung/abdeckung/dossiers/beweisversuche/T07/` (Bau gegen Lauf-12-Bauausgaben,
`-DwarningAsError=true`; Axiombasen je Satz aus `#print axioms` im Protokoll). Ursprünglich 11 von 12 Dateien
übersetzt (14 axiomgeprüfte Sätze), 1 dokumentierter MISSErfolg; seit dem Nachtrag 2 der Koordination (am Ende)
14 Dateien: 13 übersetzt (68 axiomgeprüfte Sätze), 1 dokumentierter MISSErfolg. Kein `axiom`, kein `sorry`, kein
`native_decide`; keine Zusatzvoraussetzungen in als Ziel ausgegebenen Aussagen.

| Datei | Art | Inhalt / Ergebnis | Ende | Axiombasis |
|---|---|---|---|---|
| `T07a_erste_konjunkte.lean` | (a) neu | `quartic_small_charge_bound_from_binding`: aus T06 + Bindungsprofil folgt für jede feste Ladung die Dreierkonjunkt `∃ e, InfimumWitness ∧ 0 < e ∧ e < m·Q` **ohne Kompaktheit**; das Minimiererkonjunkt bleibt offen. | 0 | `propext, Classical.choice, Quot.sound` |
| `T07b_schwaechere_premisse.lean` | (a) neu | `quartic_existence_from_compactness_small`: Variante der Brücke mit Bindung nur auf (0, Qc), T06/T08 voll; `Q0 = min Q0(T08) Qc`. | 0 | dito |
| `T07c_nichtleere.lean` | (a) neu | `infimum_witness_nonempty` + `quartic_small_charge_forces_nonempty`: T07 erzwingt `Nonempty (QuarticDomain p)` (Wahrheitsprüfung 3.2; leere Klasse würde T07 falsch, nicht trivial machen). | 0 | dito (2 Sätze) |
| `T07d_strikte_trennung.lean` | (a) neu | `quartic_minimizer_separates_infima`: Minimierer bei `Q` erzwingt strikte Monotonie `e(q) < e(Q)` für `0 < q < Q` (Monotonie + Plateau-Ausschluss). | 0 | dito |
| `T07e_kette_morrey.lean` | (a) neu | `quartic_small_charge_from_morrey`: Gesamtkette T07 aus Nichtleere + `MorreyCubeBound` je Ladung + Bindungsprofil + T08 (Komposition der beiden `from_morrey`/`from_compactness`-Sätze, als solche nicht in den Typlisten). | 0 | dito |
| `T07f_konkavitaet.lean` | (a) neu | `quartic_infimum_concave`: das quartische Infimum ist als Funktion von `s = Q²` konkav (über `concrete_energy_identity` + `infimum_concave`). | 0 | dito |
| `T07g_profilversuch.lean` | **(c) gescheitert** | Versuch, `Nonempty`-Vorarbeiten zu einem vollen `RealProfile` auszubauen. Im protokollierten Lauf kompilierbar blieb nur `bumpF_memLp`; gescheitert am Feld `weak` (schwache Gradientenidentität für beliebige Tests, Divergenzsatz) — und, infolge des Fehler-Recovery nach dem `𝓝`-Schreibfehler, auch an `bumpGrad_hasCompactSupport`. Fehlerbild im Protokoll (**vier** Stellen, Berichtigung nach der Gegenprüfung): `Unknown identifier 𝓝` an 56:23 und Typfehler `continuous_norm'` an 58:33 (beide in Versuch h behoben); daraus folgend unerledigtes Restziel `⊢ bumpGrad i x = 0` in `bumpGrad_hasCompactSupport` an 47:38 — in der Kontextanzeige `∀ᶠ y in sorry, …` als Recovery-Platzhalter, kein `sorry` im Quelltext; der Satz wurde erst in der reparierten Versuch-h-Fassung übersetzt (ENDE 0); unerledigtes Ziel `⊢ ∫ x, bumpF x * (fderiv ℝ test x) (Pi.single i 1) = -∫ x, bumpGrad i x * test x` in `bumpProfil_versuch` an 78:43. Der Kopf-Kommentar der g-Datei („kompilierbar … bumpGrad_hasCompactSupport") trifft den protokollierten Stand nicht; die Datei bleibt unverändert als (c) dokumentiert. | **1** | – (nicht übersetzt) |
| `T07h_bump_hilfsresultate.lean` | (a) neu | `bumpF_memLp`, `bumpGrad_hasCompactSupport`, `bumpGrad_memLp`: für einen glatten `ContDiffBump` auf `Space` sind Funktion und wahrer schwacher Gradient (fderiv) in L² mit kompaktem Träger. Kerngeprüfte Vorarbeiten zu L1; die frühere Fassung scheiterte an `𝓝`/`continuous_norm'`/unannotiertem Nullderivat (mit `sorryAx`-Kontamination durch Fehlerrecovery im Protokoll) und wurde repariert — kein Satz geschwächt. | 0 | dito (3 Sätze) |
| `T07i_reproduktion_reduktion.lean` | **(b) Reproduktion** | `quartic_existence_from_compactness_repro`: wörtliche Nachführung des Brückensatzes aus den Typlisten (SSZ-GM.txt:281 / `SSZClosureLogic.lean:203–218`) mit neu geschriebener Taktikstruktur; bestätigt die dreiteilige Zerlegung von T07. | 0 | dito |
| `T07j_bindungsprofile_notwendig.lean` | (a) neu | `quartic_small_charge_binding_profiles`: aus T07 selbst folgen die strikten Bindungsprofile auf (0, Q0) (Approximationsklausel des Zeugen). Die `hbind`-Hypothese der Brücke ist damit auf dem kleinen-Ladungsbereich nicht nur hinreichend, sondern notwendig: T07 zerfällt ohne Voraussetzungsüberschuss. | 0 | dito |
| `T07k_minimierer_positivitaet.lean` | (a) neu | `quartic_minimum_energy_positive`: Minimierer + Zeuge erzwingen `E u = e` und `0 < e` — die `0 < e`-Konjunkt des Ziels ist redundant (Wahrheitsprüfung 3.3). | 0 | dito |
| `T07l_lokale_reduktion.lean` | (a) neu | `quartic_small_charge_from_local_pieces`: schärfste Reduktion — alle drei Eingaben nur auf (0, Q0), statt T08 genügt der Minimiererexistenzteil für minimierende Folgen. Echte Verschärfung gegenüber der Typlisten-Brücke (alle Ladungen, volles T08) und gegenüber Versuch b. | 0 | dito |

Kontrolle: eine `Kontrolle.lean` hat der Ordner nicht; Umgebungskontrollen laufen über die
Negativkontrollen des Replays (axiom_sichtbar, sorry_rot, nanoda_lehnt_ab: alle bestanden) und die
dokumentierten Fehlerbilder von Versuch g.

## 7. Mathematische Einschätzung

Die *beabsichtigte* H¹-Lesart von T07 ist nach heutigem Stand der Analysis **plausibel wahr**; die
*formale* Zielformulierung ist dagegen **widerlegt** (§0, §3.1) und kann nicht mehr als „plausibel
wahr" geführt werden: der Vacuitäts-Kollaps liefert für jedes `Q` beliebig kleine zulässige Energien
und damit den Zeugenwert 0, im Widerspruch zu `0 < e`. Für die beabsichtigte Lesart gibt es einen
vollständigen Beweisaufriss im Sammeldossier, dessen Bindungsteil (§2.2) bereits mit expliziten Konstanten und
einem Zertifikat ausgeführt ist und den ich am Termverhalten nachgerechnet habe (die Feldtiefe
`t = δ/R → 0` hält `W₄ ≤ a_G·ℓ²·Z₄·δ⁴/R⁵` harmlos; eine naive Deep-Well-Bindung würde dagegen an
`W₂ + W₄ ≳ c·ℓ·δ³` scheitern — die Manuskriptkonstruktion umgeht genau das). Jede Schließung von T07
setzt daher zunächst die Reparatur der formalen Formulierung voraus (starke Kopplung von `y.y`/`y.grad`,
z. B. Testklasse `C_c^∞` statt `ContDiff ℝ ⊤`), die gemeinsam für T06, T07, T08 und T09 anzugehen ist.

Realistisch fehlen für die beabsichtigte Lesart **vier Lemmafamilien** (als Vorstufe kommt die Reparatur
der formalen Formulierung hinzu):
1. **Profilbasis** (Admissibilität konkreter, nicht-vacuer Paare; die Nichtleere der *formalen* Klasse
   ist erledigt — §5-L1): schwacher Gradient eines konkreten
   Bumps via Divergenzsatz; Integrationssatz-Übertragung; Skalierungsintegrale. Aufwand:
   mehrere hundert Zeilen Lean, mittel.
2. **Morrey-Interpolation** (§8.1–8.2): Strahlintegration über Kugelmittel, Würfelüberdeckung,
   Interpolation L²/H¹/L⁴ mit ausgerechneter Konstante `C_- = 3√3·G/ℓ`. Aufwand: groß; mathematisch
   Standardanalytik, formal anspruchsvoll ( Integralumformungen auf dem Koordinatenraum).
3. **Bindungsarithmetik** (§2.2): gegeben Profilbasis im Wesentlichen Exp-Taylor und
   Zertifikatswahl. Aufwand: klein–mittel, sobald 1 steht.
4. **Kompaktheit/Minimierer** (§5–6, T08): konzentrierte Kompaktheit, W⁴-Halbstetigkeit über die
   Lipschitz-Transformation, uniforme Konvexität. Aufwand: am größten.

Literaturklasse (keine Titelerfindung): Direktes Verfahren der Variationsrechnung und
Konzentrierungs-Kompaktheit für Schrödinger–Newton-artige gekoppelte Funktionale; Sobolev-Einbettungen
und lokale Rellich-Kompaktheit als Standardwerkzeuge (im Sammeldossier §0, Zeilen 63–71, ausdrücklich
als „keine neuen SSZ-Postulate“ klassifiziert). Das Non-Standard-Element ist die Morrey-artige
Würfelschranke für das quartische Feld (§8.1), keine Standardschranke.

Ein Standardweg zur Schließung: zuerst die Reparatur der formalen Formulierung (starke Kopplung von
`y.y`/`y.grad`), dann L1 (Profilbasis, nicht-vacue) → L3 (Bindung, analytisch fertig) → damit zusammen
mit L2 der T06- und Bindungsanteil → L4 (T08-Kern) → Versuch l oder Versuch i schließt dann die
beabsichtigte Lesart kernelseitig ab. Bis dahin ist die formale Zielformulierung widerlegt, und das Tor
bleibt rot.

## 8. Belege

**Befehle** (Arbeitsordner `/home/error/.local/share/ssz-abdeckung/2026-12-10`):

```
WERK=/home/error/.local/share/ssz-abdeckung/2026-12-10/t07-bau \
REPLAY=/home/error/.local/share/lean-pruefung/scratch/replay-voll-12/bau \
bash dossier_bau.sh T07 <Modul>        # je Modul, zwei Durchgänge (10./11.12.2026)
python3 -IB - <<'EOF'                  # Selbstprüfung, im Repo-Ordner
import runpy, shutil, tempfile
from pathlib import Path
r = runpy.run_path('tools/build_research_register.py')
tmp = Path(tempfile.mkdtemp(prefix='t07-regel-'))
shutil.copytree('forschung/abdeckung/dossiers/beweisversuche/T07', tmp / r['VERSUCHE'])
v = pruefen = r['beweisversuche']
v = pruefen(tmp)
axiomtest = r['versuchsaxiome']
liste = r['load_liste']
print(v)
print(axiomtest(v, set(liste()['axiome']), tmp))
EOF
```

Ergebnis der Selbstprüfung vor dem Nachtrag 2: 12 Dateien, Endecodes `0` für elf Dateien und `1` für
`T07g_profilversuch.lean`; Axiomprüfung 14 Sätze in 11 Dateien (a:1, b:1, c:2, d:1, e:1, f:1, h:3,
i:1, j:1, k:1, l:1), alle nur mit `propext`, `Classical.choice`, `Quot.sound`. Nach dem Nachtrag 2: 14 Dateien,
13× Endecode `0`, 68 Sätze in 13 Dateien (14 eigene, 51 in der Kopie B01, 3 in W01), gleiche Axiombasis; die
Protokoll-Hashes der Tabelle sind die des Neubaus von 08:13:55 bis 08:15:40 UTC.

**SHA-256 der Beweisversuche und Protokolle** (Ordner
`forschung/abdeckung/dossiers/beweisversuche/T07/`):

| Datei | SHA-256 der Datei | SHA-256 des Protokolls | Ende |
|---|---|---|---|
| `T07a_erste_konjunkte.lean` | `a8809faeb189de556acf1c4352d6a3f2d9d6386f107126cf5185130a923fb38f` | `c23a3a02839c7d7ad736b6180785c5017d570149b070f01bc3bb38a3ee88cb58` | 0 |
| `T07b_schwaechere_premisse.lean` | `5859291f14f50af6b6a0d1f6a0f80e675630344e6f16040677daf25c4ce7e65c` | `dac1a50db6c73ec7f978517098fe9e13bfac007d8165fb61ea16ff9dfa0306d7` | 0 |
| `T07c_nichtleere.lean` | `df0f52a5c76e4c81f28db1d1d6d387d93c059cac8978e12f830b23d5f5594307` | `80ff3893f67c1ffae9a8dfe735828f459410743f24aefe84ed913f83dfec0169` | 0 |
| `T07d_strikte_trennung.lean` | `7cfe75a73918d747d5d3f217d9e49e7ff1f8e5c829fcfd1682b6789e5f72e855` | `a7de39cd197646c8e38bf1f6e144bbd0844c86acc376262cb3595d14f5037899` | 0 |
| `T07e_kette_morrey.lean` | `0a906f0bf4fc3d28a1ee9da6f0e4e413afc02abfbd8f24c7fb198b44888826b3` | `03ea50252441074de7c53a629ebe380b6df91cedb459c4c48cc0b06eb01248f4` | 0 |
| `T07f_konkavitaet.lean` | `675a37e4d39764a6d53a56399bec2ca3516f94962fc5864b2caeda6e3f64c3bf` | `56b66a4bdcc4e2c80d9f2989b11a55ef6bb0dd180b9be6d945ccd65a4f419988` | 0 |
| `T07g_profilversuch.lean` | `da97da81cb6b7a448da019231495547076ac29735db5943a23d408e48760d811` | `9206a78bf32864d9cde642575244293938cf9a668fc5ccb1ee0c8b3be26c1e79` | 1 |
| `T07h_bump_hilfsresultate.lean` | `e2c0e5ccff2f5b95d4cf0e376049d9b7a79237b040b391577fe7606ed5cb64ea` | `1a599a2cf819ddef54c15ee10eb2ac6804231b0d55e36f7b20008efc8d8d7181` | 0 |
| `T07i_reproduktion_reduktion.lean` | `0119b6328fc15ef414d3885bb88c7b1b354e854c4890a943193243903dfe6bb6` | `5d5665f2ea6355e402646476b8548ffaba74fd26d788b7f6acfa13b5945f751c` | 0 |
| `T07j_bindungsprofile_notwendig.lean` | `2a83e1fb430b121804e5a9bc71a8991d4462824d95ffdd581621470295d4a428` | `64d672de75f5033cc962ddd279298fc002bb4ea234f923213d949402fb9e4bb4` | 0 |
| `T07k_minimierer_positivitaet.lean` | `db2ffe74519fa17559ce6a4640f94bbc6f4675d454d27422b8c4d82edf62c613` | `23da8ee938b54225f51f91851a443a012c1ed872f8f97ae2879601b3127e1fb9` | 0 |
| `T07l_lokale_reduktion.lean` | `94538b2db3630ec1aa02d7f2e66c3e8465a6fc29d2f6edc53d52ab735654f982` | `3985917ca74fcfdb72cf41b23a209477bfb5a3f50500f9ea3d8aa3f78f81813c` | 0 |
| `B01_profil_kollaps.lean` | `7fb6fc9bef987290da3fa4090ce121e7f3c3a62a4655b329c21e3c49e83c4c6d` | `a0359f4e179c4b4028c3e68111c4e6a1355e5dded0ed8f005e7fb9178ec601e3` | 0 |
| `W01_widerlegung.lean` | `5863e3935b613e0913794eb0ac724065a03af755dae099c6e7dbba888d783089` | `912faec0e7874b0c21c1ddec861db33f5c8063151821efb3e15a68a9be3c86b2` | 0 |

**Weitere Belege:**
- Tor: `SSZExactClosureGate.lean` SHA-256 `eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a`; Fehlerbild Lauf 12: `/home/error/.local/share/lean-pruefung/scratch/replay-voll-12/logs/SSZ-GM__SSZExactClosureGate.compile.log` (Zeilen 19:8 und 30:14, `unknown identifier 'quartic_small_charge_closed'`).
- Zieldefinition: `SSZAnalyticTargets.lean` SHA-256 `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` (gleich zur REGISTER-Zeile `SSZAnalyticTargets`).
- Replay-Stand: `forschung/belege/quittung.json`, Status `ABGESCHLOSSEN`, `beendet_utc 2026-12-10T22:44:48Z`, Negativkontrollen bestanden; `forschung/REGISTER.md` (Forschung-Rollen STRENG_NANODA für alle zitierten Quellmodule; `SSZExactClosureGate` als rotes Tor).
- Arbeitsbereich (Sonden, außerhalb des Repos): `/home/error/.local/share/ssz-abdeckung/2026-12-10/t07-bau/` (`sonde1.lean`, `sonde2.lean`, `sonde3.lean` — Formulierungs- und Typkontrollen vor der Aufnahme in den Versuchsordner).

## Nachtrag der Koordination nach der Gegenprüfung

Korrekturlauf T07-K, 11. Dezember 2026. Grundlage: `gegenpruefung/T07.md` (Gesamturteil FEHLERHAFT,
vier Beanstandungen). Jede Beanstandung wurde vor der Korrektur selbst nachgeprüft — am Quelltext
(`SSZAnalyticTargets.lean` Zeilen 20–24 und 167–171, SHA-256 unverändert `be662778…2456fecf5`;
B01/B02 aus den Beweisversuchen T06 byte-identisch kopiert und gegen Lauf 13 neu übersetzt,
sämtlich ENDE 0; Sammeldossier-Zeilen 174, 567–600, 602–632; T03- und T07-Protokolle), dazu mit
eigenen Sonden im Arbeitsbereich
`/home/error/.local/share/ssz-abdeckung/2026-12-10/dossier-korrektur-t07/` gegen die Bauausgaben
von Lauf 13 (`lean -DwarningAsError=true`, `LEAN_PATH` = Arbeitsbereich-Bau : Lauf 13 : Mathlib-Pakete;
Sondenlauf 11.12.2026 07:58–08:01 UTC): `sonde_k1_falsch.lean` mit
`sonde_weak_zero : ∀ F, WeakGradient F (fun _ _ => 0)`, `sonde_T07_falsch : ¬ QuarticSmallChargeTarget p`
und `sonde_k2_nichtleer.lean` mit `sonde_nonempty_quartic : Nonempty (QuarticDomain p)` — alle ENDE 0,
alle Axiombasen `[propext, Classical.choice, Quot.sound]`; im Kompilierprotokoll erscheint
`ContDiff 𝕜 ω f ↔ AnalyticOnNhd 𝕜 f univ` kernelgeprüft (`contDiff_omega_iff_analyticOnNhd`,
Mathlib `ContDiff/Defs.lean:1195`; `ω`-Notation `FTaylorSeries.lean:118`).

- **Beanstandung 1 (substanziell) — BESTÄTIGT.** Eigene Sonde beweist
  `¬ SSZPaper.Analytic.QuarticSmallChargeTarget p` (nur Standardaxiome, ENDE 0 gegen Lauf 13);
  `WeakGradient` (SSZAnalyticTargets.lean:20–24) testet gegen `ContDiff ℝ ⊤` = analytisch, die
  Testklasse ist trivial, `y.grad` von `y.y` entkoppelt. Geändert: §0-Statusachse getrennt (formale
  Zielformulierung REFUTED, kernel-geprüft; beabsichtigte H¹-Lesart bleibt OPEN — die mathematische
  Absicht des Manuskripts ist nicht widerlegt); §3.1 („kein Gegenbeispielmechanismus" ersetzt durch
  den Kollapsmechanismus); §3.5-Fazit; §7 „plausibel wahr" eingeschränkt, Standardweg um die
  Reparatur der formalen Formulierung ergänzt. Fundstelle: Dossier §0 (Zeilen der Kopfzeilen),
  §3.1, §3.5, §7.
- **Beanstandung 2 (substanziell) — BESTÄTIGT.** Eigene Sonde beweist
  `Nonempty (QuarticDomain p)` in zwei Zeilen aus `T03ProfilBasis.nonempty_flat` (Protokoll
  QUELLE `71d178a0…76b7b6e1e8`, 11.12.2026 00:21:17, ENDE 0 — vor dem Dossier-Stand 01:07:23) und
  Korpus-`flatToQuartic` (`SSZEnergyBridges.lean:314–316`); seit 11.12.2026 01:18 zusätzlich
  `nonempty_quarticDomain` in B01 (ENDE 0). Der Divergenzsatz ist für die Nichtleere der formalen
  Klasse nicht nötig. Geändert: §0-Statusformal-Zeile („nirgends bewiesen" berichtigt), §3.2
  (Nichtleere als erledigt geführt; Vacuitätsweg; die offene Restaufgabe „nicht-vacues H¹-Profil"
  in die Reparatur verschoben), §5-Einleitung und L1-Block („alle vier sind unbewiesen" berichtigt;
  L1 als erledigt geführt), §5 „Warum diese schwer sind" (L1-Punkt), §7 Lemmafamilie 1. Fundstelle:
  Dossier §0 (Status formal), §3.2, §5, §7.
- **Beanstandung 3 (mittel) — BESTÄTIGT.** Das g-Protokoll (`T07g_profilversuch.compile.log`,
  Endecode 1) enthält **vier** Fehlerstellen (56:23 `𝓝`, 58:33 `continuous_norm'`, 47:38, 78:43);
  Zeile 46–47 der g-Datei ist `bumpGrad_hasCompactSupport`, der Fehler an 47:38 trifft genau diesen
  Satz (Restziel `⊢ bumpGrad i x = 0`, Kontextanzeige mit `sorry`-Recovery-Platzhalter) — im
  protokollierten g-Lauf blieb also nur `bumpF_memLp` kompilierbar; erst die reparierte T07h-Fassung
  übersetzt ihn (ENDE 0). Geändert: §6-T07g-Zeile (Fehlerbild vervollständigt, Kompilierbarkeits-
  angabe berichtigt, Kopf-Kommentar der g-Datei als nicht maßgeblich vermerkt). Fundstelle:
  Dossier §6 (Zeile T07g).
- **Beanstandung 4 (klein) — BESTÄTIGT.** Sammeldossier Zeile 569 definiert `u = (1−e^{y/2})₊`
  (nur negative Feldseite), Zeile 582 boxt `‖u‖_∞³ ≤ C_-·E` mit `C_- = 3√3·G/ℓ`; die beidseitige
  Variante gehört zu §8.3 (`v = min(1, e^{y/2}−1)`, `C_+ = 6√3·G/ℓ`, Zeile 611). Die bisherige
  Dossier-Wiedergabe `‖e^{y/2}−1‖_∞³ ≤ C_-·E` war strenger als die Quelle. Geändert: §3.1
  (Würfelschranke korrekt, einseitig, mit Verweis auf §8.3). Fundstelle: Dossier §3.1
  (Bullet „Positive Infimumswerte").

Unverändert: Zählerstand **0 von 9 Zielen geschlossen** (eine Widerlegung schließt kein Ziel; das
Tor bleibt rot). Keine `.lean`-Datei, kein Protokoll der Beweisversuche, keine Quelle unter
`forschung/ssz/` wurde verändert; die Urteile der Gegenprüferin sind unangetastet.

## Nachtrag 2 der Koordination: die Widerlegung als Beweisversuch im Ordner

Stand: 11. Dezember 2026, 08:16 UTC (`date -u`). Das berichtigte Dossier stützte die Widerlegung der formalen Zielformulierung
auf Sonden der Gegenprüferin außerhalb des Repos. Damit der Befund im Repo nachprüfbar ist, liegen seit heute zwei weitere
Dateien im Ordner:

- `W01_widerlegung.lean` (SHA-256 `5863e3935b613e0913794eb0ac724065a03af755dae099c6e7dbba888d783089`): die Sonde C der
  Gegenprüferin (`sonde_T07_falsch : ¬ QuarticSmallChargeTarget p`, `sonde_T07_false_of_small`, `sonde_quartic_nonneg`),
  wörtlich übernommen; einziger Zusatz ist ein Kopfblock unterhalb der Importe mit Herkunft und SHA-256 der Sonde
  (`ae61443f2b753d3f4b95e03e70cc89d563c198d33715240da8751baec79eaa2a`). Bau gegen die Lauf-12-Bauausgaben: ENDE 0, drei
  Axiomzeilen `propext, Classical.choice, Quot.sound`.
- `B01_profil_kollaps.lean`: bytegleiche Kopie von `beweisversuche/T06/B01_profil_kollaps.lean` (SHA-256
  `7fb6fc9bef987290da3fa4090ce121e7f3c3a62a4655b329c21e3c49e83c4c6d`), die Voraussetzung von W01
  (`quartic_functional_arbitrarily_small`); ENDE 0, 51 Axiomzeilen Standard.

Alle 14 Protokolle wurden danach in zwei Durchgängen neu geschrieben (08:13:55 bis 08:15:40 UTC; `dossier_bau.sh T07 <Modul>`
mit `WERK=/home/error/.local/share/ssz-abdeckung/2026-12-10` und `REPLAY=/home/error/.local/share/lean-pruefung/scratch/
replay-voll-12/bau`), damit jedes die Stände aller erfolgreich übersetzten Geschwister führt (12 bis 13 `MITMODUL`-Zeilen).
Endecodes unverändert: 13× 0, `T07g_profilversuch.lean` 1 (dieselben vier Fehlerstellen). Die zwölf früheren `.lean`-Dateien
sind unverändert (Datei-Hashes wie in Abschnitt 8). Ein erster Versuch von W01 (08:13:06 bis 08:13:40 UTC) scheiterte mit
ENDE 1, weil der Kopfblock vor den Importzeilen stand; berichtigt. Unverändert: Statusachsen, Zähler „0 von 9 geschlossen“,
Urteile der Gegenprüfung. Das Tor bleibt rot.
