# Klein-Gordon-Quellenmodell: Energie-Impuls-Tensor, Laue-Test und Beschränktheit

Stand 04.12.2026 (kg_emt_check.py, sympy; Signatur (−,+,+,+), ℏ = c = 1). Fortsetzung von LAUE_KONSISTENZ.md §3. Labels: [HERGELEITET] symbolisch exakt, [OFFEN].

## 1. Vollständiger Energie-Impuls-Tensor des stationären Zustands [HERGELEITET]

Aus ℒ = −∂_μΨ*∂^μΨ − m²|Ψ|² + gΞ|Ψ|² − ½∂_μΞ∂^μΞ folgt T_{μν} = ∂_μΨ∂_νΨ* + ∂_μΨ*∂_νΨ + ∂_μΞ∂_νΞ + g_{μν}ℒ. Für Ψ = e^{−iωt}f(x), Ξ(x), ℒ_s = ω²f² − |∇f|² − m²f² + gΞf² − ½|∇Ξ|²:

    T_{00} = ω²f² + |∇f|² + m²f² − gΞf² + ½|∇Ξ|²    (Energiedichte)
    T_{0i} = 0                                           (stationär: keine Impulsdichte)
    T_{ij} = 2∂_if∂_jf + ∂_iΞ∂_jΞ + δ_{ij}ℒ_s.

Integriert mit den Virialidentitäten B = 4T, κ²I = 3T (B = g∫Ξf² = ∫|∇Ξ|²): Gradiententeil (2T + B)/3·δ = 2T·δ, ℒ-Term = (ω²−m²)I − T + B/2 = −2T·δ, also

    ∫T_{ij}d³x = 0.   [HERGELEITET — Laue-Test bestanden]

Trägheit des abgeschlossenen Systems: M = E/c² mit E = (2ω²+m²)·2I/3 (kein separates 4/3-Glied; die im nichtrelativistischen Modell fehlenden Spannungen sind hier automatisch vorhanden). Noether-Ladung N = 2ωI. Universelle Kopplung δE = ΦE/c² folgt nur bei zusätzlich vorausgesetzter metrischer Kopplung [OFFEN].

## 2. Beschränktheit der Energie [HERGELEITET, negativ für die nackte Wirkung]

Ohne Ladungsbeschränkung: Ψ → λΨ, Ξ → λΞ gibt E = λ²(T + m²I) − λ³·g∫Ξ|Ψ|² → −∞. Mit fester Ladung N = 2ωI entlang der Familie f_L = (I/V)^{1/2}F(x/L) (feste Form F; T = I·t_F/L², B = I²·b_F/L exakt):

    E(I, L) = m²I + I t_F/L² − I² b_F/(8πL),  L*(I) = 16πt_F/(I b_F),  E_min(I) = m²I − (b_F²/(256π²t_F))·I³ → −∞  (I → ∞, ω → 0).

Die vorgeschlagene Wirkung ist auch bei fester Ladung nicht nach unten beschränkt — die klassische Kollaps-Obstruktion selbstanziehender bosonischer Kondensate (ohne Pauli-Prinzip, ohne abstoßende Selbstwechselwirkung). Eine Masse des Vermittlers (Yukawa statt Choquard) ändert daran nichts (B ≤ C_μI² ⇒ E ~ m²I − cI²). Kandidat für eine dynamische Stabilisierung: ein abstoßendes Glied +u|Ψ|⁴ (u > 0), das beim Schrumpfen dominiert — es ist NICHT Teil der vorgeschlagenen Wirkung und müsste aus der Segmentdynamik kommen (z. B. aus der Unitarität bzw. Segmentbelegung des Walks) [OFFEN, Hypothese]. Die im Auftrag gestellte Frage ist damit präzise beantwortet: Die fehlende untere Beschränktheit ist real, keine Formalie.

Zusatz (4b): Ein abstoßendes +u|Ψ|⁴ verbietet nur das Schrumpfen (L → 0), nicht den großen-I-Kollaps: mit L = I^{1/3}ℓ ist f(I,L) = −I^{5/3}b/(8πℓ) + I^{1/3}t_F/ℓ² + Iuq_F/ℓ³, Minimum bei ℓ* = √(3uq_F/b), f_min ∝ −I^{5/3} [HERGELEITET]. Nach unten beschränkt ist die Energie nur auf dem Gebundensektor ω ∈ [m/2, m] (dort I = N/(2ω) ≤ N/m endlich); der Kollaps läuft über ω → 0, wo E/mN ohnehin gegen +∞ ginge, aber die Wechselwirkung −cI^{5/3} schneller. Das ist die Struktur selbstanziehender Systeme mit 1/r-Wechselwirkung (gravitationsartig): Stabilität nur unterhalb einer kritischen Ladung bzw. auf dem Gebundensektor, nie global bei fester Ladung.

## 3. Wörterbuch Walk → Dirac / Klein-Gordon [Referenzmodell]

Bei räumlich konstantem Coinwinkel und im Grenzregime θ=τα hat die freie Dispersion den Massenterm α². Die Linearisierung von α(Ξ)² ergibt m²−gΞ in Einheiten c=ℏ=1, wenn m=α(0) und g=−2mα′(0). Das ist eine Identifikation in der Dispersion, keine Herleitung einer Skalarwirkung. Für einen statischen, räumlich variablen Winkel lautet die quadrierte Spinorgleichung dagegen (∂ₜ²−c²∂ₓ²+α²+c(∂ₓα)σ_y)ψ=0. Die skalare Gleichung ohne den Matrixterm ist höchstens eine lokale Gradientenapproximation fern von α=0; keine globale Konvergenzbehauptung. Der Referenzwalk sowie die Korrektur der Schrittreihenfolge sind im [README](README.md) dokumentiert.

### 3a. Was die minimale Dirac-Vergleichswirkung tatsächlich liefert

Benutze hier separat die Konvention (+,−), c=ℏ=1, Γ⁰=σ_x, Γ¹=σ_xσ_z, ψ̄=ψ†Γ⁰, und setze K=(i/2)ψ̄Γ^μ↔∂_μψ. Die **zusätzlich gesetzte** minimale Materiewirkung ℒ_D=K−α(Ξ)ψ̄ψ liefert bei Variation von ψ̄ die Dirac-Gleichung und bei Variation von Ξ den Materiebeitrag −α′(Ξ)ψ̄ψ. Beide Spinorgleichungen ergeben K=αψ̄ψ auf Lösungen. Der konventionelle Hilbert-Tensor mit dieser Signatur hat T^μ_μ=K−2ℒ_D=αψ̄ψ auf Lösungen in 1+1 Dimensionen: Unter δg_{μν}=2σg_{μν} variiert der symmetrische Kinetikterm mit Gewicht −1, das Volumen mit Gewicht +2; die Ableitungen von σ aus der Spinverbindung fallen in der symmetrischen Kinetik weg. Also δS_D=∫√|g|σ(K−2αψ̄ψ)=−∫√|g|σT^μ_μ. Das Skript prüft die Feldvariation und die algebraische On-shell-Spuridentität; es behauptet keine formale Prüfung der gekrümmten Wirkung.

Der Massengradient entsteht beim Quadrieren aus der Produktregel. In dieser minimalen Wirkung ist er kein zusätzlicher unabhängiger Quellterm. Wenn α≠0, lässt sich der Materiebeitrag als −(α′/α)T^μ_μ schreiben; das ist weder die Spur des Gesamtsystems noch ein Selektionsprinzip für Ξ. Der Walk mit externem α liefert keine Ξ-Wirkung, keine Metrik und keine Ersetzung des 3+1-Klein-Gordon-Vergleichsmodells dieser Datei. Die Gleichung für Ξ und die Stabilisierung bleiben offen. Konkret: Zwei Vergleichswirkungen mit identischer Materiewirkung und Ξ-Kinetik, aber unterschiedlichen Potentialen V₁(Ξ), V₂(Ξ), erzeugen bei fest vorgegebenem Ξ dieselbe Spinorgleichung. Bei mitvariiertem Ξ unterscheiden sich ihre Euler–Lagrange-Gleichungen um −(V₂′−V₁′). Die vorgegebene Walk-Dynamik kann also zwischen diesen Wirkungen nicht entscheiden.

## 5. Universelle gravitative Kopplung — Bedingung [HERGELEITET, Papier; Zahlen sympy]

Unter einer konstanten Verschiebung δΞ des Vermittlers:
- Kopplung gΞ|Ψ|² (die vorgeschlagene Wirkung): δE = −g·δΞ·I = −g·δΞ·(m²I)/m² — proportional zur „Segmentzahl" I, nicht zur Energie. Verhältnis E/(m²I) = 2(2ω²+m²)/(3m²): 1,147 bei ω = 0,6m; 1,520 bei 0,8m; 1,747 bei 0,9m; 2,000 bei ω = m — die |Ψ|²-Kopplung verfehlt die Energie um 15 % bis 100 %. Das ist das SSZ-03-No-Go in Feldsprache.
- Kopplung (g/2)·Ξ·T^μ_μ[materie] (kovariant, Spur des Gesamt-EMT): δE = −(g/2)·δΞ·∫T^μ_μ = +(g/2)·δΞ·E, denn ∫T^μ_μ = −E + ∫ΣᵢT_{ii} = −E per Laue. Für diese gewählte lineare Kopplung skalieren die integrierten Energien im Laue-Regime mit demselben Faktor (1 + (g/2)δΞ). Das zeigt hinreichende Universalität in diesem Test, nicht die Eindeutigkeit der lokalen Kopplung.
- Spur des KG-Choquard-EMT: T^μ_μ = −2∂_μΨ*∂^μΨ − 4m²|Ψ|² + 4gΞ|Ψ|² [sympy]; ihr Integral ist −E. Die Quelle des Vermittlers muss also die volle Spur sein (□Ξ = (g/2)T^μ_μ, nicht −g|Ψ|²); das ist die Struktur skalar-tensorartiger Kopplung und die Bedingung, unter der Bindungsenergie, Trägheit und Kopplung konsistent sind. Herkunft aus der Segmentdynamik: offen (Hypothese: der Coinwinkel misst lokale Aktivität = Energiedichte, nicht Segmentzahl).

## 6. Korpusdurchsuchung nach Wirkungsmodellen [KONTROLLIERT: grep 04.12.2026]

84+ Treffer unter ~/physics. Befund: (i) `SSZ_ACTION_ANALYSIS_V1/ACTION_REPORT.md` (13.10., Auftrag Carmen): „Der gesamte Korpus enthält KEINE Variationsableitung von Ξ: kein Lagrangian für Ξ, keine Euler-Lagrange-Gleichung" — Wirkungslücke = offenes Theorieproblem Nr. 1. (ii) `SSZ_SPECTRAL_SELECTION_20261016/HISTORICAL_LAGRANGE_FOLLOWUP.md` (16.10.): historische §16.1-Wirkung (Einstein-Hilbert + statischer Skalar, Ξ metrisch gekoppelt) → unabhängige EL-Rechnung: reeller statischer Skalar im Materievakuum bei A > 0 erzwingt Ψ′ = 0; der Dreiklang Wirkung + reziproke Metrik + nichtkonstanter statischer Skalar ist ausgeschlossen. (iii) P5-Freeze: Horndeski/SVT-Wirkung mit reduziertem Lagrange-Funktional und statischer EL-Variation (`COVARIANT_FOLLOWUP.md`, `derive_svt_reduced_action.py`) — kovariant, aber Ξ dort kein Klein-Gordon-Quellfeld. (iv) KEIN Treffer zu Klein-Gordon-Choquard/Hartree-Quellwirkung vor dem 04.12. — das Modell in LAUE_KONSISTENZ.md/KG_EMT.md ist der erste Ansatz einer Quellenwirkung für Ξ im Korpus. Konsequenz: Herkunft der Quellgleichung, Stabilisator und Spur-Kopplung sind im Korpus nicht vorgeprägt und müssen aus der Segmentdynamik kommen.

## 7. Modell A: algebraisches Ξ aus der Segmentbelegung [HERGELEITET aus Modellannahmen; Zahlen sympy]

Wenn Ξ kein unabhängiges Feld ist, sondern die lokale Belegung der Segmente (der Walk trägt pro Segment höchstens die Wahrscheinlichkeit 1 — Unitarität), dann ist die einfachste Antwortfunktion mit Sättigung

    Ξ = κ|Ψ|²/(1+κ′|Ψ|²)  ≤  κ/κ′   (Linear response κ|Ψ|² für kleine Amplituden, Sättigung κ/κ′).

Folgen (alle exakt):
- D = 1/(1+Ξ) ≥ 1/(1+κ/κ′) > 0 für JEDDE Amplitude — keine Horizonte, keine Zentrumsingularität der Quelle.
- Wechselwirkungsenergie V = −gΞ|Ψ|² = −gκ|Ψ|⁴/(1+κ′|Ψ|²) mit −V ≤ (gκ/κ′)|Ψ|² ⇒ E ≥ (ω²+m²)I + T − (gκ/κ′)I ≥ (m² − gκ/κ′)I. **Beschränkt nach unten (E ≥ 0) genau dann, wenn gκ ≤ m²κ′.** Der Kollaps aus §2 ist allein durch die Sättigung abgeschaltet (κ′ → 0 gibt ihn als λ³ zurück).
- Die skalierende Familie bestätigt das: der Integrand strebt gegen −(gκ/κ′)F² statt −∞.
- Kopplung: Ξ antwortet auf |Ψ|², nicht auf die Energiedichte; E/I = 2(2ω²+m²)/3 variiert mit ω, ∫Ξ ~ κI aber nicht → SSZ-03-No-Go bleibt in Modell A bestehen. Universelle Kopplung verlangt Ξ ~ Spur/Energiedichte (§5) MIT der Sättigung aus diesem Abschnitt. Beide Zutaten — Belegung (Unitarität) und Aktivität (Energie) — müssen aus dem Walk kommen; das ist die präzise Form der offenen Herleitung.

Modellstatus: Hypothese mit exakt durchgerechneten Konsequenzen; die Antwortfunktion ist nicht aus der Segmentdynamik hergeleitet, sondern als plausibelste Sättigungsform gesetzt [OFFEN].

## 8. Energetische Stabilität gegen den Dilatationsmodus [HERGELEITET, sympy]

Ladungserhaltende Familie f_L = L^{−3/2}f(·/L) (I fest): E(L) = (ω²+m²)I + T/L² − B/(2L) (Vermittlerenergie B/2 plus Kopplung −B, Skalierungsgrad 1 der Choquard-Wechselwirkung). dE/dL|₁ = B/2 − 2T = 0 ist exakt die Virialidentität B = 4T; d²E/dL²|₁ = 6T − B = 2T > 0: die stationäre Choquard-Lösung ist ein lokales Minimum entlang des Dilatationsmodus. Zweigsteigung bei festem N: dE/dω = N(2ω²−m²)/(3ω²) — Vorzeichenwechsel bei ω = m/√2 (unterhalb negativ, oberhalb positiv); Slope-Kriterien (Vakhitov–Kolokolov) sind Literatur und hier nicht geprüft. Offen: Formstörungen, zweite Variation des vollen Funktionals, zeitabhängige Stabilität.

## 9. Modell A hat gebundene Zustände — Variationsfamilie und Virialidentität [HERGELEITET + KONTROLLIERT, modelA_variational.py]

Dilatations-Virialidentität für ein Potential V(u) (u = f²) aus der Stationarität entlang f_L = L^{−3/2}f(·/L): **2T = 3∫[V(u) − uV′(u)]**; für Modell A ist V − uV′ = gκu²/(1+κ′u)² > 0. Gauß-Familie f² = A e^{−r²/L²}, A = I/(π^{3/2}L³), I = N/(2ω), ω = 0,8m, m = κ = κ′ = 1, Goldener Schnitt über L:

    N = 1, 100: kein inneres Minimum (E → freier Wert 1,0253·N; Wechselwirkung zu schwach)
    N = 1000, g = 0,9/0,99/0,999: L_min = 2,46/2,38/2,37; E_min/N = 0,830/0,795/0,791 < m = 1 (Bindung 17–21 %)
    N = 10000, g = 0,5/0,9/0,99/0,999: L_min = 3,87/3,26/3,17/3,16; E_min/N = 0,846/0,645/0,598/0,593 (Bindung 15–41 %)
    Virialidentität an allen inneren Minima erfüllt auf |Δ|/2T ≤ 9·10⁻⁸.

Damit hat Modell A (Ξ = κu/(1+κ′u), beschränkt für gκ ≤ m²κ′) in der Variationsfamilie gebundene, gegen den Dilatationsmodus stabile Zustände oberhalb einer kritischen Ladung (hier zwischen 100 und 1000 Segmenten bei diesen Einheiten) — konsistent mit der Struktur selbstanziehender Systeme (kritische Ladung, §2 Zusatz). Kein Existenzsatz (nur Variationsfamilie, fester ω, Gauß-Ansatz); keine volle zweite Variation.

[Nachprüfung 04.12.2026, §12: Die Zahlen dieses Abschnitts gehören zur **direkt eingesetzten** Dichte −gΞ(u)·u, deren EL-Gleichung nicht □Ψ = (m² − gΞ)Ψ ist. Für die Energie, die zur Feldgleichung gehört (V_eff), liegt die kritische Ladung zwischen 1000 und 10000 und die Bindung bei N = 10000 bei 10–32 %.]

## 10. Modell B — Symmetrieargument erzwingt die Spur-Kopplung; Sättigung macht sie horizontfrei [HERGELEITET, sympy]

Der Coinwinkel θ ist ein Skalar des Walks; soll er lokal an einen Zustand des Walks koppeln, kommen nur Lorentz-Skalare als Dichten in Frage. Boost-Rechnung (2×2, Signatur (−,+,+,+)): T′⁰⁰ = γ²(T⁰⁰ − βT⁰ˣ − βTˣ⁰ + β²Tˣˣ) hängt von β ab — **T₀₀ ist kein Skalar** und würde die Lorentz-Invarianz des Kontinuumslimits brechen; die Spur −T′⁰⁰ + T′ˣˣ = −T⁰⁰ + Tˣˣ ist invariant (γ²(1−β²) = 1). Die einzigen lokalen Skalare des Walks sind |Ψ|² (Belegung → Modell A) und T^μ_μ (Spur → universell). **Universelle Kopplung erzwingt also die Spur-Kopplung** — nicht als Wahl, sondern als einzige skalarische Alternative zur Belegung.

Modell B: Ξ = Φ(−T^μ_μ), Φ(u) = κu/(1+κ′u). Pointwise Ξ ≤ κ/κ′ → D ≥ 1/(1+κ/κ′) > 0 für jede Konfiguration (horizontfrei, unabhängig von der impliziten Gleichung); Wechselwirkungsenergie ≥ −(gκ/κ′)I → E ≥ (m² − gκ/κ′)I: **beschränkt gdw. gκ ≤ m²κ′** — dieselbe Bedingung wie Modell A, aber mit universeller Kopplung (Ξ antwortet auf die Energie, Laue ∫(−T^μ_μ) = E, nicht auf die Ladungsdichte). Damit sind §5 (Universelle Kopplung) und §7 (Beschränktheit/Horizontfreiheit) in EINEM Ansatz vereinigt; die Sättigung muss in der Antwort auf die SPUR sitzen, nicht in der auf |Ψ|². Offen: die implizite Gleichung Ξ = Φ(−T^μ_μ(Ξ)) (T^μ_μ enthält 4gΞ|Ψ|²) — Existenz/Eindeutigkeit; zweite Variation; Herkunft von Φ aus dem Walk (Belegung = Unitarität liefert die Sättigungsform als Hypothese).

## 11. Modell B: eindeutiger nichtnegativer Zweig der postulierten lokalen Gleichung

Nachprüfung (ersetzt die uneingeschränkten Schlussfolgerungen in §§10–11): Für A≥0, c=4gf²≥0, κ,κ′>0 schreibe H(u)=u+cκu/(1+κ′u). Auf u≥0 ist H(0)=0, H′(u)=1+cκ/(1+κ′u)²>0 und H(u)→∞. Daher gibt es genau ein u≥0 mit H(u)=A, auch bei c=0. Für diese Lösung gilt 0≤Ξ<κ/κ′. Das ist ein globaler Beweis in diesem Parameterbereich, nicht nur ein Gittertest. Ohne Zweigbedingung ist die zweite Wurzel nicht durch Nennermultiplikation vorgetäuscht: Bei A=2, c=κ=κ′=1 lösen u=±√2, Ξ=2∓√2 beide die ursprüngliche rationale Gleichung, beide Nenner sind ungleich null. Die obere Schranke gilt nicht auf dem zweiten Zweig. Die Eindeutigkeit betrifft weder eine Feldgleichung noch deren Zeitentwicklung. Aus der Invarianz der Spur folgt keine Eindeutigkeit der Kopplung; z. B. ist auch T_{μν}T^{μν} ein Skalar. Eine Schranke für D ist kein Beweis über globale Horizonte. Der historische Text und Gitterlauf unten bleiben als früherer Stand erhalten.

Die implizite Gleichung Ξ = Φ(A − 4gΞf²) mit Φ(u) = κu/(1+κ′u) und A = 2(|∇f|² − ω²f²) + 4m²f² (das ist −T^μ_μ ohne den Wechselwirkungsterm) wird nach Multiplikation mit dem Nenner eine Quadratikel in Ξ:

    4gκ′f²·Ξ² − (1 + κ′A + 4gκf²)·Ξ + κA = 0,   Diskriminate = (1 + κ′A − 4gκf²)² + 16gκf² > 0.

Zwei reelle Wurzeln; die physikalische ist die kleinere (Ξ → 0 für A, f² → 0); die größere ~ (1+κ′A+4gκf²)/(4gκ′f²) ist artifact (Ξ → ∞ für f² → 0). Gitter A ∈ [0,20], f² ∈ [0,01,20], g = 0,9, κ = κ′ = 1: physikalische Wurzel Ξ ∈ [0, 0,952] < κ/κ′ = 1 und u = A − 4gΞf² ≥ 0 — der Pol von Φ bei u = −1/κ′ wird nie erreicht. Die Rückwirkung −4gΞf² verkleinert die Spur und damit Ξ selbst: **Modell B ist wohlgestellt (existence/uniqueness pointwise), horizontfrei (§10) und die Sättigungsschranke Ξ ≤ κ/κ′ überlebt die Rückwirkung.** Offen: zweite Variation, Existenz eines Minimizers, Herkunft von Φ aus dem Walk.


## 12. Modell A, variationskonsistent: Hilfsfeld-Wirkung und V_eff [HERGELEITET + KONTROLLIERT, modelA_variational_eff.py; korrigiert die Energiezuordnung von §9]

**Befund (Nachprüfung eines externen Reviews vom Stand 67fa322):** §7 und §11 benutzen die Feldgleichung □Ψ = (m² − gΞ)Ψ mit algebraischem Ξ = Ξ(u); §9 und kg_emt_check.py schätzen die Energie mit der direkt eingesetzten Dichte −gΞ(u)·u. Das gehört nicht zusammen: die Euler-Lagrange-Gleichung von E_direct = ∫[… + m²u − gκu²/(1+κ′u)] ist □Ψ = (m² + V_direct′(u))Ψ mit V_direct′ + gΞ = −gκu/(1+κ′u)² ≠ 0 (sympy, exakt).

**Konsistente Konstruktion (Hilfsfeld).** V(u,Ξ) = −gΞu + U(Ξ); Variation nach Ξ: U′(Ξ) = g·u(Ξ) = gΞ/(κ − κ′Ξ) ⟹ U(Ξ) = −(g/κ′)Ξ − (gκ/κ′²)·log(1 − κ′Ξ/κ), U″ = gκ/(κ − κ′Ξ)² > 0 (eindeutiges Minimum der algebraischen Feldvariation für jedes u ≥ 0; die log-Barriere hält Ξ < κ/κ′). Elimination:

    V_eff(u) = −(gκ/κ′²)·[κ′u − log(1+κ′u)],   **V_eff′(u) = −gΞ(u)**  (exakt).

Das ist genau die Feldgleichung: E_eff = ∫[|∂Ψ|² + m²u + V_eff(u)] ist die Energie, deren EL-Gleichung □Ψ = (m² − gΞ)Ψ ist.

Eigenschaften (exakt): V_eff = −(gκ/2)u² + (gκκ′/3)u³ + O(u⁴) — das Direktmodell hat + (gκκ′/2)u³; V_eff′ ≥ −gκ/κ′ mit Defekt gκ/(κ′(1+κ′u)) > 0 ⟹ P(u) = m²u + V_eff(u) ≥ (m² − gκ/κ′)u: **beschränkt gdw. gκ ≤ m²κ′ — dasselbe Kriterium wie in §7, jetzt für die konsistente Energie gezeigt.** Virialdichte V_eff − uV_eff′ = (gκ/κ′²)·[log(1+s) − s/(1+s)] > 0 für s = κ′u > 0.

**Gauß-Familie wie §9** (m = 1, ω = 0,8, κ = κ′ = 1, Goldener Schnitt über L, 40001-Punkte-Trapez); das Direktmodell läuft als Positivkontrolle mit und reproduziert §9 auf fünf Stellen (E_min/N +0,83029/+0,79482/+0,79121 bei N = 1000, g = 0,9/0,99/0,999; +0,84642/+0,64471/+0,59761/+0,59287 bei N = 10000).

    V_eff:  N = 1, 100: kein inneres Minimum (E → freier Wert 1,02526·N).
            N = 1000: für g = 0,5/0,9/0,99/0,999 kein inneres Minimum (E_min/N = 1,0252·N, Rand L = 60).
            N = 10000: L_min = 3,57/2,91/2,82/2,81; E_min/N = 0,897/0,723/0,681/0,677 < m = 1 (Bindung 10–32 %);
                       Virial 2T = 3∫[V − uV′] an allen inneren Minima auf |Δ|/2T ≤ 9·10⁻⁸.

**Folge:** Die Aussage von §9 („kritische Ladung zwischen 100 und 1000 Segmenten", „Bindung 15–41 %") gilt für das Direktmodell, nicht für die Energie der Feldgleichung. Für die variationskonsistente Energie liegt die kritische Ladung in dieser Familie zwischen 1000 und 10000 und die Bindung bei N = 10000 bei 10–32 %; V_eff ist bei mittleren u weniger attraktiv (u = 1: −0,307g statt −0,5g). Die qualitative Aussage — gebundene, gegen den Dilatationsmodus stabile Zustände oberhalb einer kritischen Ladung — bleibt; die Zahlen in §9 sind ab jetzt als Direktmodell-Werte gekennzeichnet. Kein Existenzsatz außerhalb der Familie, keine zweite Variation (§4). Modellstatus unverändert: Antwortfunktion gesetzt, nicht aus der Segmentdynamik hergeleitet [OFFEN].

## 4. Nicht geleistet

Existenzsatz für den stationären Zweig, zweite Variation (dynamische Stabilität), Herleitung der Quellgleichung und des Stabilisators aus der Segmentdynamik, universelle metrische Kopplung (SSZ-04), Geometrie (SSZ-05). Korpus-Recherche (physics MCP): Klein-Gordon nur als Lehrbuchmaterial (Likharev; MIT 8.701), keine Hartree-/Choquard-relativistischen SSZ-Quellen; Lorentz-invariante Wirkung nur in Wills GR-Referenz.
