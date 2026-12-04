# Laue-Konsistenz: Spannung, Trägheit, Bindung und das relativistische Vergleichsmodell

Stand: 04.12.2026. Ergänzung zu BEWEGTE_QUELLE.md. Alle Rechnungen symbolisch (laue_check.py, sympy), keine fits, keine eingesetzten Terme. Signature-Konvention überall (−,+,+,+), □ = −∂ₜ² + Δ. Labels: [HERGELEITET] symbolisch, [KONTROLLIERT] zusätzlich numerisch/exakt, [OFFEN].

## 1. Was das nichtrelativistische Quellenmodell liefert (HERGELEITET, unabhängig reproduziert)

Freies statisches skalares Feld mit Dichte U_Ξ = (K/2)∫|∇Ξ|² d³x. Für radiales Ξ gilt exakt die Winkelisotropie ∫ xᵢxⱼ F(r) d³x = (δᵢⱼ/3)∫ r²F d³x (sympy: ∫x²dΩ = ∫y²dΩ = 4π/3, ∫xy dΩ = 0). Damit

    ∫ T_Ξ^ij d³x = K[δᵢⱼ/3·∫|∇Ξ|² − ½δᵢⱼ∫|∇Ξ|²] = −(U_Ξ/3) δᵢⱼ.   [KONTROLLIERT]

Lorentz-Boost eines statischen Körpers mit isotropem Druck p (T^{ij} = pδ^{ij}): T′^{0i} = γ²β(T^{00}+p) = β(T^{00}+p) + O(β³), also Impuls pro Geschwindigkeit (U + pV)/c². Mit pV = −U_Ξ/3: ΔM_Ξ = (2/3)U_Ξ/c². Am Virialpunkt V = −2T und U_Ξ = −V = 2T (partielle Integration der statischen Feldgleichung):

    ΔM_Ξ = 4T/(3c²).   [KONTROLLIERT — identisch mit M_trans − m_iN aus BEWEGTE_QUELLE.md, unabhängiger Weg]

Buchhaltung: E_rest/c² = m_iN − T/c²; Differenz zu M_trans = m_iN + 4T/(3c²) beträgt −7T/(3c²). Der Rest des Systems (Materie + Wechselwirkung) müsste also ∫T_rest^ij = +2T/3 δᵢⱼ tragen, damit ∫T^ij = 0 (Laue) und M_inertia = E_rest/c² gelten. [HERGELEITET]

Aussage: Das bisherige Modell verletzt die relativistische Identität M_inertia = E_rest/c² um 7T/(3c²); die Diskrepanz ist keine Trägheit des Feldes allein, sondern fehlende Gegenspannung der übrigen Anteile — genau das 4/3-Muster. Ob die fehlende Spannung aus einer vollständigen relativistischen Wirkung entsteht, ist OFFEN (SSZ-02); die Terme werden nicht eingesetzt.

## 2. Der von-Laue-Satz als Konsistenztor (HERGELEITET, Papierbeweis)

Für ein abgeschlossenes stationäres System mit ∂_μT^{μν} = 0 und hinreichendem Abfall: ∂_k(xⁱT^{kj}) = T^{ij} (wegen ∂_kT^{kj} = 0 für j räumlich), Gauß: ∫T^{ij}d³x = 0. Jedes relativistische SSZ-Quellenmodell muss diesen Test bestehen; ein Modell, das nur den Feldanteil trägt, scheitert um genau U_Ξ/3 δᵢⱼ.

## 3. Relativistisches Vergleichsmodell: komplexes Klein-Gordon-Feld + masseloses skalares Quellenfeld

Wirkung (ℏ=c=1): ℒ = −∂_μΨ*∂^μΨ − m²|Ψ|² + gΞ|Ψ|² − ½∂_μΞ∂^μΞ. Konventionsfalle: Diese Vorzeichen sind für (−,+,+,+) richtig. Mit (+,−,−,−) ergibt dieselbe Formel □Ψ = −(m²−gΞ)Ψ und der stationäre Sektor wird abstoßend (−Δf + κ²f = −g²(G∗f²)f, keine Lösung für κ²>0) — vor jedem Test die Signatur festlegen.

Feldgleichungen: □Ψ = (m²−gΞ)Ψ, □Ξ = −g|Ψ|². Stationär Ψ = e^{−iωt}f: −Δf + κ²f = gΞf mit κ² = m²−ω², und −ΔΞ = gf², also Ξ = g(G∗f²) mit G = 1/(4π|x|): −Δf + κ²f = g²(G∗f²)f — Choquard-Gleichung als stationärer Sektor. [HERGELEITET]

Energie: H = |∂ₜΨ|² + |∇Ψ|² + m²|Ψ|² − gΞ|Ψ|² + ½|∇Ξ|²; mit ∫|∇Ξ|² = g∫Ξf² wird E = (ω²+m²)I + T − B/2, B := g²∫(G∗f²)f². Noether-Ladung N = 2ωI. [HERGELEITET]

Virial-Identitäten (sympy, exakt): Derrick-Skalierung f_λ = λ^{3/2}f(λx) auf E = ½λ²T + ½κ²I − ¼λB liefert B = 4T; Multiplikation der Gleichung mit f liefert T + κ²I = B; zusammen κ²I = 3T. Damit E = (2/3)(2ω²+m²)I und

    E/N = (2ω² + m²)/(3ω),  E/(mN) − 1 = (m−2ω)(m−ω)/(3ω).   [KONTROLLIERT]

E < mN ⟺ m/2 < ω < m (Numerik: ω/m = 0,8 → 0,95). [KONTROLLIERT]

Grenzen: Diese Wirkung ist Lorentz-invariant, der Laue-Satz gilt für das Gesamtsystem automatisch; aber (a) die Wechselwirkung gΞ|Ψ|² ist nicht aus der Segmentdynamik hergeleitet (Referenzmodell), (b) die Existenz eines stabilen stationären Zweigs und die untere Beschränktheit der Energie bei fester Ladung sind Literaturinput (Choquard/Pekar, Lieb 1977), nicht hergeleitet, (c) eine numerische Lösung der stationären Gleichung wurde in diesem Zyklus nicht erreicht (Gradientenfluss kollabiert zum trivialen Zustand, Fixpunkt-Iteration divergiert) — die Identitäten sind symbolisch geprüft, nicht an einer numerischen Lösung.

## 4. Endliche Traversal-Äquivalenz: No-Go unter Ruheenergiekopplung

m_i = ℏτ/a²·tanθ, m_g = ℏθ/(c²τ) ⇒ m_g/m_i = (a²/(c²τ²))·θcotθ. Unter a/τ ≤ c und 0<θ<π/2: θcotθ ≤ 1 mit Gleichheit nur für θ→0 (d/dθ(θcotθ) = cotθ − θ/sin²θ < 0, sympy: negativ auf dem Gitter), also m_g < m_i. [HERGELEITET, KONTROLLIERT] Eine Segmentkalibrierung allein beseitigt die Differenz nicht; offen bleiben dynamische Coin-Kopplung, veränderte Dispersion, Kontinuumsgrenzwert mit metrischer Kopplung. Keine davon folgt aus der vorhandenen Segmentdefinition.

## 5. Universelle metrische Kopplung (SSZ-04) — Offenheit präzise benannt

Im schwachen Feld gilt für ein stationäres System δE = c^{-2}∫Φ(T^{00} + γΣT^{ii})d³x; bei konstantem Potential über den Körper und Laue-Spannungsauslöschung folgt δE = ΦE_rest/c², also M_g = M_i = E_rest/c². [HERGELEITET, unter Voraussetzung] Die Voraussetzung — universelle metrische Kopplung aus der Segmentdynamik — ist nicht aus SSZ hergeleitet; sie wird aus GR übernommen und ist genau die offene Stelle.

## 6. Was nicht geleistet wurde

Kein vollständiger Energie-Impuls-Tensor aus einer SSZ-Wirkung, keine Geometrie-Herleitung (SSZ-05), keine Lean-Formalisierung der Laue-Aussage (3D-Vektoranalysis). Die Zahlen 4T/3, 2T/3, −7T/3 sind Folgerungen aus dem vorhandenen nichtrelativistischen Modell, keine Vorhersage einer vollständigen Theorie.
