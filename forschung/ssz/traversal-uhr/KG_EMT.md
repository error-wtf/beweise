# Klein-Gordon-Quellenmodell: Energie-Impuls-Tensor, Laue-Test und Beschränktheit

Stand 04.12.2026 (kg_emt_check.py, sympy; Signatur (−,+,+,+), ℏ = c = 1). Fortsetzung von LAUE_KONSISTENZ.md §3. Labels: [HERGELEITET] symbolisch exakt, [OFFEN].

## 1. Vollständiger Energie-Impuls-Tensor des stationären Zustands [HERGELEITET]

Aus ℒ = −∂_μΨ*∂^μΨ − m²|Ψ|² + gΞ|Ψ|² − ½∂_μΞ∂^μΞ folgt T_{μν} = ∂_μΨ∂_νΨ* + ∂_μΨ*∂_νΨ + ∂_μΞ∂_νΞ + g_{μν}ℒ. Für Ψ = e^{−iωt}f(x), Ξ(x), ℒ_s = ω²f² − |∇f|² − m²f² + gΞf² − ½|∇Ξ|²:

    T_{00} = |∇f|² + m²f² − gΞf² + ½|∇Ξ|²            (Energiedichte)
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

## 3. Wörterbuch Walk → Klein-Gordon [HERGELEITET aus TraversalClock]

Die Traversal-Dispersion ω² = θ(Ξ)²/ε² + c_low²k² ist eine Klein-Gordon-Dispersion mit ortsabhängiger Masse m_eff(Ξ) = θ(Ξ)/ε. Entwicklung θ(Ξ) = θ₀ + θ′·Ξ: m_eff² = θ₀²/ε² + 2θ₀θ′Ξ/ε² + … entspricht m² − gΞ mit g = −(2θ₀/ε²)·θ′. Der Ξ-abhängige Coinwinkel IST die Massenkopplung des Klein-Gordon-Felds; damit ist die Feldgleichung □Ψ = (m² − gΞ)Ψ der Kontinuumsgrenzwert des Walks. Nicht hergeleitet: die Quellgleichung □Ξ = −g|Ψ|² (Kopplung linear in Ξ mit der Walmdichte als Quelle) und die Stabilisierung; das No-Go m_g/m_i = θcotθ ≤ 1 betrifft die reine Ruheenergiekopplung, nicht diese Massenkopplung.

## 4. Nicht geleistet

Existenzsatz für den stationären Zweig, zweite Variation (dynamische Stabilität), Herleitung der Quellgleichung und des Stabilisators aus der Segmentdynamik, universelle metrische Kopplung (SSZ-04), Geometrie (SSZ-05). Korpus-Recherche (physics MCP): Klein-Gordon nur als Lehrbuchmaterial (Likharev; MIT 8.701), keine Hartree-/Choquard-relativistischen SSZ-Quellen; Lorentz-invariante Wirkung nur in Wills GR-Referenz.
