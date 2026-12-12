# T06 in der korrigierten Implementierung: quartisches positives Infimum über die Morrey-Abschätzung

Stand: 11.12.2026. Herleitung und Formalisierung: ZCode (im Auftrag von Lino und Carmen Casu).
Übernommen aus Codex' `outputs/Sobolev/Morrey_und_Zielanalyse.md`: die Struktur (gemischte Abschätzung, Übergang auf die
volle Klasse, Konstanten der Kernnormen). Eigenständig gegenüber diesem Stand: der vollständige Beweis der
Fundamentallösung ohne Polarkoordinaten (Abschnitt 4), die Darstellungsformel ohne Kompaktheitsvoraussetzung an die
Funktion (Abschnitt 5), der glatte Majorant w(t) = (1 − e^{t/2})·2/(1 + e^t) (Abschnitt 7.5) und die Zusammensetzung
bis auf zwei offen benannte Verpflichtungen (O1), (O2) (Abschnitte 2 und 8).

Berichtigung vom 11.12.2026, 14:30 UTC: Frühere Fassungen dieses Dokuments rechneten mit dem Majoranten
η(t) = 8/(4+e^t) und der Konstanten 81√3·G/(32ℓ). Beides ist zurückgezogen (Begründung in Abschnitt 2 und 9).
Gültig ist die Kette mit w und C = 36√3·G/ℓ; sie ist in `korrektur/M1Morrey.lean` formalisiert.

## 0. Status (vier getrennte Felder)

| Feld | Stand |
|---|---|
| Behauptung | T06: Für jedes Q > 0 besitzt das quartische Funktional ein strikt positives Infimum. |
| Historische Implementierung (M0) | In T06 widerlegt (Kollapsprofil, Journal Lauf 14). Ursache des Widerspruchs: Testklasse der Relation war analytisch, also nur {0}. Nur Archiv. |
| Korrigierte Implementierung (M1) | Reduktion und Zusammensetzung kernelgeprüft: T06 folgt aus zwei offen benannten analytischen Verpflichtungen – (O1) gemischte Morrey-Abschätzung `MorreyMixed`, (O2) schwache Kettenregel `MajorantChainRule`. Beide sind in Lean Voraussetzungen, nicht bewiesen. Beweiswege hergeleitet (Abschnitte 3–8 und `M1_T06_StufeS_Kettenregel.md`). |
| Formal verifiziert | `SSZ.M1.quartic_positive_infimum_of_lapse_cube` (M1T06.lean) und `SSZ.M1.quartic_positive_infimum_of_obligations : (∀ v g, MorreyMixed v g) → MajorantChainRule → QuarticPositiveInfimumTarget p` (M1Morrey.lean; 22 Theoreme, ENDE 0 am 11.12.2026 14:04:59 UTC; Axiome propext, Classical.choice, Quot.sound). Konstante C = 36√3·G/ℓ. |

## 1. Reduktion (formalisiert: `korrektur/M1T06.lean`)

**Definition 1.1.** `LapseCubeEstimate p C := ∀ u : QuarticDomain p, ∀ᵐ x, (max 0 (1 − e^{y(x)/2}))³ ≤ C (W₂ + W₄)`
mit y = u.1.2.y, W₂ = W₂ p u.1.2, W₄ = W₄ p u.1.2.

**Satz 1.2 (Energiedominanz).** Für jedes quartisch admittierte Profil u und jede Ladung Q ist
W₂ + W₄ ≤ quarticFunctional p Q u.
*Beweis.* quarticEnergy = Q²/(4·weightedNorm) + matterT + weightedV + W₂ + W₄. Alle Summanden sind nichtnegativ:
matterT, W₂, W₄ sind Integrale von Quadratsummen, weightedV ein Integral des auf [0,∞) nichtnegativen Potenzials über
der nichtnegativen Dichte, der Coulomb-Term nichtnegativ wegen weightedNorm > 0 (Bestandteil von GravityAdmissible). ∎

**Satz 1.3 (Reduktion).** Ist C > 0 und gilt LapseCubeEstimate p C, so gilt QuarticPositiveInfimumTarget p.
*Beweis.* Satz 1.2 und Multiplikation mit C ≥ 0 liefern MorreyCubeBound p Q C für alle Q > 0; die Brücke
`quartic_positive_infimum_from_morrey` (mit `nonempty_quarticDomain`) schließt. ∎

Zu beweisen bleibt also: **∃ C > 0, LapseCubeEstimate p C.**

## 2. Aufbau der analytischen Kette

ℝ³ = `Fin 3 → ℝ` mit dem Lebesguemaß. Für g : ℝ³ → ℝ³ sei |g|(z) = (∑ᵢ gᵢ(z)²)^{1/2} und
‖g‖ₚ = (∫|g|ᵖ)^{1/p}. Für ein Segmentprofil y mit schwachem Gradienten g = grad y:

1. **Kettenregel (Stufe S, O2):** w := w∘y mit w(t) = (1 − e^{t/2})·2/(1 + e^t) besitzt den schwachen Gradienten
   g_w = w′(y)·g. Herleitung im Stufe-S-Dokument (S0–S8); in Lean offen.
2. **Majorant (S6, kernelgeprüft):** v = (1 − e^{y/2})₊ ≤ |w| punktweise; |w′|² ≤ 1 und |w′(t)|⁴ ≤ (256/81)·e^{2t}
   liefern ‖g_w‖₂² ≤ ‖g‖₂² und ‖g_w‖₄⁴ ≤ (256/81)·∫e^{2y}|g|⁴; ferner w∘y ∈ L⁶ (|w|⁶ ≤ 64·t⁶).
3. **Morrey (O1, Stufen R, N, H):** |w|³ ≤ K·‖g_w‖₂‖g_w‖₄² mit K = 81√3/(16π), fast überall.
4. **Übersetzung (kernelgeprüft):** K‖g_w‖₂‖g_w‖₄² ≤ K·(16/9)·(8πG/ℓ)·(W₂W₄)^{1/2} ≤ 36√3·(G/ℓ)·(W₂ + W₄).

Ergebnis: LapseCubeEstimate p C mit **C = 36√3·G/ℓ** (nicht scharf), sobald (O1) und (O2) bewiesen sind.

Zurückgezogen: Der Majorant η(t) = 8/(4+e^t) ist unbrauchbar, weil η∘y für y ∈ L⁶ nicht in L² liegen muss
(die Menge {y = 0} kann unendliches Maß haben; L⁶ impliziert weder L² noch L¹). Die Konstante 81√3·G/(32ℓ) war mit
η und denselben Gradientenschranken wie für v gerechnet; sie bräuchte die Kettenregel für die Trunkierung
(v = (−z)₊ mit z = min(1, e^{y/2} − 1), |∇v| = ½e^{y/2}|∇y| auf {y < 0}). Diese ist nicht hergeleitet.

## 3. Radialrechnung (Stufe R)

Der Raum trägt die Supremumsnorm; die euklidische Struktur wird in Koordinaten eingeführt:
q(z) := ∑ᵢ zᵢ², |z| := √q(z), B_r(x) := {z | |z − x| < r}, B_r := B_r(0).

**R1 (Kugelvolumen).** vol(B_r) = (4π/3)·r³ für r ≥ 0.
*Beweis.* `WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)` ist maßerhaltend (`PiLp.volume_preserving_toLp`)
und erhält Norm und Abstand (`EuclideanSpace.norm_eq`). Dort gilt `InnerProductSpace.volume_ball`:
vol(ball 0 r) = r³·π^{3/2}/Γ(5/2). Mit Γ(5/2) = (3/2)(1/2)Γ(1/2) = (3/4)√π ist das (4π/3)r³. ∎

**R2 (Radiallemma).** Für jede messbare H : ℝ → [0,∞] gilt ∫_{ℝ³} H(q(z)) dz = ∫_ℝ H(s)·2π·√(max 0 s) ds.
*Beweis.* Sei ν das Bildmaß von volume unter q und ρ das Lebesguemaß mit Dichte 2π√(max 0 s). Beide tragen keine Masse
auf (−∞,0). Für a ≥ 0 ist q⁻¹(Iic a) die abgeschlossene Kugel mit Radius √a (denn q(z) ≤ a ⇔ |z| ≤ √a), also
ν(Iic a) = vol(B̄_√a) = (4π/3)a^{3/2} nach R1; ebenso ρ(Iic a) = 2π∫₀^a √s ds = (4π/3)a^{3/2}. Für a < 0 verschwinden
beide. Auf jedem Fenster Iic T sind die eingeschränkten und normierten Maße Wahrscheinlichkeitsmaße mit derselben
Verteilungsfunktion, also gleich (`Measure.eq_of_cdf`). Daraus folgt die Gleichung für messbare H mit Träger in Iic T
(`lintegral_map`, `lintegral_withDensity_eq_lintegral_mul`) und allgemein durch monotone Grenzwerte T ↑ ∞. ∎

**R3 (Kernnormen).** Für R > 0: ∫_{B_R}|z|^{−8/3} dz = 12π·R^{1/3} und ∫_{ℝ³∖B_R}|z|^{−4} dz = 4π/R.
*Beweis.* R2 mit H(s) = s^{−4/3} auf [0,R²) bzw. H(s) = s^{−2} auf (R²,∞):
2π∫₀^{R²}s^{−5/6}ds = 12πR^{1/3} und 2π∫_{R²}^∞s^{−3/2}ds = 4π/R. ∎

## 4. Fundamentallösung (Stufe N)

Φ(w) := 1/(4π|w|) für w ≠ 0, Φ(0) := 0. Für w ≠ 0 ist ∂ᵢΦ(w) = −wᵢ/(4π|w|³), also |∂ᵢΦ(w)| ≤ 1/(4π|w|²).
Δh := ∑ᵢ ∂ᵢ∂ᵢh.

**N1 (Green-Identität).** Für F, T ∈ C^∞_c gilt ∫ T·ΔF = ∫ F·ΔT.
*Beweis.* Das Vektorfeld Z := T·∇F − F·∇T ist glatt mit kompaktem Träger und div Z = T·ΔF − F·ΔT. Der Divergenzsatz
auf einem Kasten, der den Träger enthält (`MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable`), gibt
∫ div Z = 0, weil die Randintegrale verschwinden. ∎

**N2 (Integration durch Teile ohne Kompaktheit von F).** Ist T ∈ C^∞_c und F ∈ C^∞ lokal integrierbar, so gilt
∫ F·∂ᵢT = −∫ (∂ᵢF)·T. *Beweis.* N1-Anwendung auf das Vektorfeld Z := F·T·eᵢ (glatt, kompakter Träger). ∎

**N3 (Regularisierung).** Sei b : ℝ → ℝ glatt mit b = 1 auf [−1/2,1/2] und b = 0 außerhalb (−1,1)
(`ContDiffBump (0:ℝ)` mit rIn = 1/2, rOut = 1). Für δ > 0 sei
  f_δ(z) := (1/4π)·D_δ(q(z)),  D_δ(s) := δ⁻¹·(1 − b(s/δ²))·(s/δ²)^{−1/2} für s > 0, D_δ(s) := 0 für s ≤ 0.
Dann gilt: f_δ ist glatt; f_δ = 0 auf B_{δ/√2}; f_δ = Φ auf ℝ³∖B_δ; 0 ≤ f_δ ≤ Φ überall.
*Beweis.* D_δ ist auf (−∞,δ²/2) konstant 0 (dort ist b = 1) und auf (0,∞) Produkt und Quotient glatter Funktionen; q ist
ein Polynom, also ist f_δ glatt. Für s ≥ δ² ist 1 − b(s/δ²) = 1, also f_δ(z) = δ⁻¹(|z|/δ)⁻¹/(4π) = Φ(z). Wegen
0 ≤ 1 − b ≤ 1 ist 0 ≤ f_δ ≤ Φ. ∎

**N4 (Laplace einer Funktion von q).** Für D ∈ C^∞(ℝ) und s = q(z): Δ(D∘q)(z) = 6·D'(s) + 4s·D''(s).
*Beweis.* ∂ᵢ(D∘q)(z) = D'(s)·2zᵢ; nochmaliges Differenzieren gibt ∂ᵢ∂ᵢ = D''(s)·4zᵢ² + D'(s)·2; Summe über i. ∎

**N5 (Laplace der Regularisierung).** Mit t = q(z)/δ², τ(t) := (1 − b(t))·t^{−1/2} ist
  Δf_δ(z) = (1/(4πδ³))·(6τ'(t) + 4t·τ''(t)) = −μ_δ(z),  μ_δ(z) := (1/(4πδ³))·t^{−1/2}·(4t·b''(t) + 2b'(t)).
Der Träger von μ_δ liegt in {1/2 ≤ t ≤ 1} = B_δ ∖ B_{δ/√2}.
*Beweis.* D_δ(s) = δ⁻¹τ(s/δ²), also D_δ'(s) = δ⁻³τ'(t), D_δ''(s) = δ⁻⁵τ''(t); N4 gibt die erste Gleichung. Mit
τ' = w′t^{−1/2} − (1/2)wt^{−3/2}, τ'' = w″t^{−1/2} − w′t^{−3/2} + (3/4)wt^{−5/2} (w := 1 − b) ist
6τ' + 4tτ'' = t^{−1/2}(4t·w″ + 2w′) = −t^{−1/2}(4t·b″ + 2b′). b′ und b″ verschwinden außerhalb (1/2,1). ∎

**N6 (Masse).** ∫ μ_δ = 1 für alle δ > 0, und ∫|μ_δ| = (1/2)∫₀^∞|4t·b″ + 2b′| dt =: C₀ < ∞ ist unabhängig von δ.
*Beweis.* R2, Substitution s = δ²t: ∫μ_δ = (1/2)∫₀^∞(4t·b″ + 2b′)dt = (1/2)(4·[t·b′]₀^∞ − 4∫b′ + 2·[b]₀^∞)
= (1/2)(4 − 2) = 1, denn b(0) = 1, b′ = 0 nahe 0 und b′ = 0 für t ≥ 1. Der Betrag ist dasselbe Integral mit Beträgen. ∎

**N7 (Gradient der Regularisierung).** Mit t = q(z)/δ² gilt ∂ᵢf_δ(z) = (1/(2πδ³))·τ′(t)·zᵢ, und |τ′(t)| ≤ (‖b′‖∞ + 1/2)·t^{−3/2} für 0 < t ≤ 1. Also
|∂ᵢf_δ(z)| ≤ (‖b′‖∞ + 1/2)/(2π|z|²) für alle z ≠ 0 (unabhängig von δ), und ∂ᵢf_δ = −zᵢ/(4π|z|³) = ∂ᵢΦ außerhalb B_δ.
*Beweis.* ∂ᵢf_δ = (1/4π)·D_δ′(q(z))·2zᵢ. Für t ≥ 1 ist τ = t^{−1/2}, τ′ = −(1/2)t^{−3/2}, also
∂ᵢf_δ = −(1/(4πδ³))t^{−3/2}zᵢ = −zᵢ/(4π|z|³). Für t ≤ 1 ist |w| ≤ 1, |w′| = |b′| ≤ ‖b′‖∞ und t^{−1/2} ≤ t^{−3/2}. ∎

**N8 (Fundamentallösung, schwache Form).** Für T ∈ C^∞_c und jedes x₀: ∫ Φ(z − x₀)·ΔT(z) dz = −T(x₀).
*Beweis.* Zunächst x₀ = 0. Wähle R mit Träger T ⊂ B_R und δ < R. Sei c_R ∈ C^∞_c mit c_R = 1 auf B_{R+1} und
Träger in B_{R+2}; F := c_R·f_δ ∈ C^∞_c. N1 gibt ∫ T·ΔF = ∫ F·ΔT. Auf B_{R+1} ist F = f_δ und ΔF = −μ_δ, und μ_δ ist
in B_δ ⊂ B_{R+1} getragen; außerhalb B_{R+1} ist T = 0. Also ∫ T·ΔF = −∫ T·μ_δ und damit
−∫ T·μ_δ = ∫ c_R·f_δ·ΔT. Für δ → 0: links −T(0), denn |∫T·μ_δ − T(0)| = |∫(T − T(0))μ_δ| ≤ C₀·max_{B_δ}|T − T(0)| → 0;
rechts ∫ Φ·ΔT nach majorisierter Konvergenz (0 ≤ f_δ ≤ Φ, f_δ → Φ für z ≠ 0, Φ|ΔT| integrierbar).
Für allgemeines x₀ wende man das auf T(· + x₀) an. ∎

## 5. Darstellungsformel (Stufe N, Fortsetzung)

**N9 (Darstellungsformel).** Voraussetzungen: v ∈ L⁶(ℝ³); g mit WeakGradient v g; gᵢ ∈ L²∩L⁴ für alle i; v ist im
Punkt x stetig. Dann gilt
  v(x) = ∑ᵢ ∫ gᵢ(z)·∂ᵢΦ(z − x) dz,  insbesondere |v(x)| ≤ (1/4π)·∫ |g|(z)/|z − x|² dz.
*Beweis.* Sei c_R ∈ C^∞_c mit c_R = 1 auf B_{2R}, Träger in B_{3R}, |∇c_R| ≤ C/R, |Δc_R| ≤ C/R², und
F := c_R·f_δ(·−x) ∈ C^∞_c. Die schwache Relation mit den Testfunktionen ∂ᵢF und Summation über i geben
  ∫ v·ΔF = −∑ᵢ ∫ gᵢ·∂ᵢF.                                                                (5.1)
Schritt 1 (R → ∞ bei festem δ, 2R > δ). Auf B_{2R}(x) ist F = f_δ(·−x) und ΔF = −μ_δ(·−x), getragen in B_δ(x);
auf dem Ring A_R := B_{3R}(x)∖B_{2R}(x) ist nach N7 |∂ᵢF| ≤ |∂ᵢf_δ| + |f_δ||∂ᵢc_R| ≤ C/R² und
|ΔF| ≤ |Δf_δ| + 2|∇c_R||∇f_δ| + |f_δ||Δc_R| = 0 + C/R³. Die Ringbeiträge gehen gegen 0:
∫_{A_R}|gᵢ|·C/R² ≤ C‖gᵢ‖₂·R⁻²·|A_R|^{1/2} → 0 und ∫_{A_R}|v|·C/R³ ≤ C‖v‖₆·R⁻³·|A_R|^{5/6} → 0. Ferner ist
∫_{B_{2R}} gᵢ∂ᵢf_δ(·−x) → ∫ gᵢ∂ᵢf_δ(·−x), weil |gᵢ|·C|z − x|⁻² integrierbar ist (Hölder: gᵢ ∈ L², Kern ∈ L² des Außeren;
gᵢ ∈ L⁴, Kern ∈ L^{4/3} des Inneren). Also gilt für jedes δ
  ∫ v(z)·μ_δ(z − x) dz = ∑ᵢ ∫ gᵢ(z)·∂ᵢf_δ(z − x) dz.                                        (5.2)
Schritt 2 (δ → 0). Rechte Seite → ∑ᵢ∫gᵢ∂ᵢΦ(·−x): die Integranden stimmen außerhalb B_δ(x) überein (N7), und
∫_{B_δ(x)}|gᵢ||z − x|⁻² ≤ ‖gᵢ‖₄·(∫_{B_δ}|w|^{−8/3})^{3/4} = ‖gᵢ‖₄(12π)^{3/4}δ^{1/4} → 0 (R3).
Linke Seite → v(x): |∫v·μ_δ(·−x) − v(x)| = |∫(v(z) − v(x))μ_δ(z − x)dz| ≤ C₀·max_{B_δ(x)}|v − v(x)| → 0.
Abschätzung: |∑ᵢ gᵢ(z)(xᵢ − zᵢ)| ≤ |g|(z)|z − x| (Cauchy–Schwarz, `Finset.sum_mul_sq_le_sq_mul_sq`). ∎

**N10 (Übergang auf die volle Klasse).** Voraussetzungen wie in N9, aber ohne Stetigkeit. Dann gilt für fast alle x
und alle R > 0: |v(x)| ≤ a_R‖g‖₄ + b_R‖g‖₂.
*Beweis.* Sei ρ_ε ein normierter glatter Mollifier mit Träger in B_ε (7.1), v_ε := v⋆ρ_ε und g_{i,ε} := gᵢ⋆ρ_ε.
Nach 7.2 gilt WeakGradient v_ε g_ε, und nach 7.3 ist ‖g_{i,ε}‖ₚ ≤ ‖gᵢ‖ₚ für p = 2, 4; v_ε ist stetig. N9 und die
Hölder-Abschätzung aus 6.1/6.2 liefern für alle x und alle R > 0
  |v_ε(x)| ≤ (1/4π)(‖g_ε‖₄(12πR^{1/3})^{3/4} + ‖g_ε‖₂(4π/R)^{1/2}) ≤ a_R‖g‖₄ + b_R‖g‖₂,
denn |g_ε| ≤ |g|⋆ρ̃_ε (Minkowski), also ‖g_ε‖ₚ ≤ ‖g‖ₚ. Entlang einer Folge ε_k → 0 mit v_{ε_k} → v fast überall
(L⁶-Konvergenz, 7.3) folgt die Behauptung für jedes feste R; über eine abzählbare dichte Menge von R und Stetigkeit in R
für alle R. ∎

## 6. Hölder und Optimierung (Stufe H)

**6.1 (innere Kugel).** ∫_{B_R(x)}|g||z − x|⁻² ≤ ‖g‖₄·(12πR^{1/3})^{3/4} = 12^{3/4}π^{3/4}R^{1/4}‖g‖₄.
**6.2 (äußeres Gebiet).** ∫_{ℝ³∖B_R(x)}|g||z − x|⁻² ≤ ‖g‖₂·(4π/R)^{1/2}.
*Beweis.* Hölder mit den Paaren (4, 4/3) und (2, 2) und den Kernnormen aus R3; die Kugeln sind translationsinvariant. ∎

**6.3 (Optimierung).** Für a, b ≥ 0 ist inf_{R>0}(aR^{1/4} + bR^{−1/2})³ = (27/4)a²b.
*Beweis.* Für a = 0 oder b = 0 steht rechts 0 und links geht der Ausdruck mit R → ∞ bzw. R → 0 gegen 0. Sonst wird das Infimum bei
aR^{3/4} = 2b, also R = (2b/a)^{4/3}; der Wert ist (3/2)·2^{1/3}a^{2/3}b^{1/3}, und dessen dritte Potenz ist (27/4)a²b. ∎

**6.4 (gemischte Abschätzung).** Unter den Voraussetzungen von N10 gilt für fast alle x:
|v(x)|³ ≤ K·‖g‖₂‖g‖₄² mit K = 27·12^{3/2}/(128π) = 81√3/(16π).
*Beweis.* N10 liefert |v(x)| ≤ a_R‖g‖₄ + b_R‖g‖₂ mit a_R = 12^{3/4}R^{1/4}/(4π^{1/4}), b_R = (4π)^{1/2}R^{−1/2}/(4π);
6.3 mit a = 12^{3/4}‖g‖₄/(4π^{1/4}), b = ‖g‖₂/(2π^{1/2}) gibt (27/4)·12^{3/2}/(16π)·‖g‖₂‖g‖₄². ∎

## 7. Mollifikation und Kettenregel (Stufe S)

**7.1 (Mollifier).** Für ε > 0 sei ρ_ε := (kern n).normed volume mit ε = 1/(n+1) wie in `korrektur/M1Faltung.lean`:
glatt, nichtnegativ, ∫ρ_ε = 1, Träger in {‖z‖∞ < ε}.

**7.2 (Vertauschung).** WeakGradient h g, h lokal integrierbar, gᵢ lokal integrierbar. Dann ist h⋆ρ_ε stetig, und
mit g_{i,ε} := gᵢ⋆ρ_ε gilt WeakGradient (h⋆ρ_ε) g_ε; insbesondere ist ∂ᵢ(h⋆ρ_ε) = g_{i,ε} im klassischen Sinn.
*Beweis.* Für festes x ist u ↦ ρ_ε(x − u) glatt mit kompaktem Träger; die schwache Relation liefert
∫ h(u)·∂ᵢ[ρ_ε(x − u)]du = −∫ gᵢ(u)ρ_ε(x − u)du. Differentiation unter dem Integral (majorisierte Konvergenz der
Differenzenquotienten von ρ_ε auf dem Träger von h) gibt ∂ᵢ(h⋆ρ_ε)(x) = ∫h(u)∂ᵢ[ρ_ε(x − u)]du = g_{i,ε}(x). Die
schwache Relation für h⋆ρ_ε folgt mit N2, weil h⋆ρ_ε glatt mit lokal integrablen Ableitungen ist. ∎

**7.3 (Lᵖ-Konvergenz).** Für h ∈ Lᵖ, 1 ≤ p < ∞, gilt ‖h⋆ρ_ε − h‖ₚ → 0; ferner ‖h⋆ρ_ε‖ₚ ≤ ‖h‖ₚ (Young).
*Beweis.* Für stetiges h mit kompaktem Träger konvergiert h⋆ρ_ε wegen gleichmäßiger Stetigkeit gleichmäßig und in Lᵖ
(majorisierte Konvergenz auf einem festen Kompaktum). Allgemein: wähle k stetig mit kompaktem Träger und
‖h − k‖ₚ klein (Mathlib `MemLp.exists_hasCompactSupport_eLpNorm_sub_le`), dann
‖h⋆ρ_ε − h‖ₚ ≤ ‖(h − k)⋆ρ_ε‖ₚ + ‖k⋆ρ_ε − k‖ₚ + ‖k − h‖ₚ ≤ 2‖h − k‖ₚ + ‖k⋆ρ_ε − k‖ₚ. ∎

**7.4 (Kettenregel).** y ∈ L⁶, WeakGradient y g, gᵢ ∈ L²; φ ∈ C¹(ℝ) mit Lipschitz-Konstanten L₀ (φ) und L₁ (φ′).
Dann gilt für w := φ∘y und g_w := φ′(y)·g: WeakGradient w g_w.
*Beweis.* Sei y_ε := y⋆ρ_ε, g_{i,ε} := gᵢ⋆ρ_ε. Nach 7.2 ist y_ε überall differenzierbar mit ∂ᵢy_ε = g_{i,ε}.
φ(y_ε) ist differenzierbar mit ∂ᵢ(φ(y_ε)) = φ′(y_ε)·g_{i,ε}. Integration durch Teile für differenzierbare Funktionen
(`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) gibt für test ∈ C^∞_c:
  ∫ φ(y_ε)·∂ᵢtest = −∫ φ′(y_ε)·g_{i,ε}·test.
Limes ε → 0 mit K := Träger test; mit 7.3 und Hölder auf K:
  ∫_K|φ(y_ε) − φ(y)|·|∂ᵢtest| ≤ L₀‖∂ᵢtest‖∞·|K|^{5/6}·‖y_ε − y‖₆ → 0,
  ∫|φ′(y_ε)g_{i,ε} − φ′(y)gᵢ|·|test| ≤ L₁‖test‖∞‖y_ε − y‖_{L²(K)}‖g_{i,ε}‖₂ + ‖φ′‖∞‖test‖∞·|K|^{1/2}‖g_{i,ε} − gᵢ‖₂,
  mit ‖y_ε − y‖_{L²(K)} ≤ |K|^{1/3}‖y_ε − y‖₆ und ‖g_{i,ε}‖₂ ≤ ‖gᵢ‖₂. Beide Terme gehen gegen 0.
(Berichtigung: Eine frühere Fassung hatte im zweiten Term gᵢ statt g_{i,ε}; das ist unzulässig.) ∎

**7.5 (Majorant; kernelgeprüft in M1Morrey.lean).** w(t) := (1 − e^{t/2})·2/(1 + e^t). Dann gilt:
 (i) (1 − e^{t/2})₊ ≤ |w(t)|;
 (ii) |w(t)| ≤ 2 für alle t und |w(t)| ≤ 2|t| für |t| ≤ 1, also |w(t)|⁶ ≤ 64·t⁶;
 (iii) w′(t) = e^{t/2}(e^t − 2e^{t/2} − 1)/(1 + e^t)² und |w′| ≤ 1;
 (iv) |w′(t)|⁴ ≤ (256/81)·e^{2t}.
*Beweis.* (i) Für t ≥ 0 steht links 0. Für t < 0 ist 2/(1+e^t) ≥ 1, also w(t) ≥ 1 − e^{t/2} > 0. (ii) Für |t| ≤ 1 sind
|1 − e^{t/2}| ≤ |t| und 2/(1+e^t) ≤ 2. (iii), (iv) mit s = e^{t/2} > 0: w′ = s(s² − 2s − 1)/(1 + s²)²;
s·|s² − 2s − 1| ≤ (1 + s²)² (für s ≤ 1 wegen s² ≤ s, für s ≥ 1 wegen s³(s − 1) ≥ 0) und
3|s² − 2s − 1| ≤ 4(1 + s²)² (0 ≤ 1 − 6s + 11s² + 4s⁴ und 0 ≤ 7 + 6s + 5s² + 4s⁴). Letzteres hoch vier gibt
|w′|⁴ ≤ (256/81)·s⁴ = (256/81)·e^{2t}. ∎

Gegenprobe: Die schärfere Behauptung |w′(t)|⁴ ≤ e^{2t} ist falsch (für s = 1/2 ist der Quotient (1,75/1,5625)⁴ > 1).

## 8. Übersetzung auf Profile (Stufe I; kernelgeprüft in M1Morrey.lean)

**8.1 (Gradientenschranken, `majorant_grad_bounds`).** Für ein Segmentprofil y mit schwachem Gradienten g,
W₂ = W₂ p y, W₄ = W₄ p y gilt: ∫|g_w|² ≤ ∫|g|² = 8πG·W₂ und ∫|g_w|⁴ ≤ (256/81)·(8πG/ℓ²)·W₄.
*Beweis.* |g_w|² = w′(y)²·fieldGradientSq ≤ fieldGradientSq. Und |g_w|⁴ = w′(y)⁴·fieldGradientSq² ≤
(256/81)·e^{2y}·fieldGradientSq²; ∫e^{2y}·fieldGradientSq² = (8πG/ℓ²)·W₄. ∎

**8.2 (Satz, `lapse_cube_estimate_of_morrey`).** Gilt (O1) für alle (v, g) und besitzt w∘y den schwachen Gradienten
g_w, so gilt für jedes Profil mit quartisch integrierbarem Gewicht fast überall
  (1 − e^{y(x)/2})₊³ ≤ 36√3·(G/ℓ)·(W₂ + W₄).
*Beweis.* w∘y ∈ L⁶ (7.5(ii)); (O1) gibt |w|³ ≤ K‖g_w‖₂‖g_w‖₄²; 8.1, Wurzelmonotonie und √(ab) ≤ (a+b)/2 geben
K·√(8πG·W₂)·√((256/81)(8πG/ℓ²)·W₄) ≤ K·(16/9)·(8πG/ℓ)·(W₂ + W₄)/2 = 36√3·(G/ℓ)(W₂ + W₄); v ≤ |w|. ∎

Mit Satz 1.3 ist T06 bewiesen, sobald (O1) `MorreyMixed` und (O2) `MajorantChainRule` bewiesen sind
(`quartic_positive_infimum_of_obligations`). **Beide sind am 11.12.2026 nicht bewiesen.**

## 9. Alternativen, Sackgassen, Gegenproben

- **GNS allein reicht nicht.** Mathlib stellt `eLpNorm_le_eLpNorm_fderiv_of_eq/_of_le` nur für Exponenten q ≤ p·n/(n−p) < ∞;
  L^∞ ist so nicht erreichbar. Die L^∞-Schranke braucht die Darstellungsformel.
- **Tensor- und Würfelkerne scheitern.** Für w(t) ~ |t|^{−2/3} ist w² auf ℝ nicht integrierbar; ein Produktkern liegt
  nicht in L² des Außeren.
- **Truncierungs-Kettenregel** (v = η((−y)₊)) erfordert den Satz „∇y = 0 fast überall auf {y = c}“ (eindimensionale
  Schnitte, Dichtepunkte). Umgangen durch den glatten Majoranten; die Konstante bleibt dieselbe.
- **Mollifizierte Fundamentallösung Φ⋆ρ_ε** hätte μ_ε = ρ_ε ≥ 0, verlangt aber Glattheit des Produkts mit dem singulären
  Kern. Die explizite Regularisierung f_δ ist außerhalb B_δ gleich Φ; dort ist kein Grenzwertargument nötig.
- **Polarkoordinaten fehlen in Mathlib.** Ersetzt durch die Maßidentifikation R2 und die Laplace-Formel N4.
- **Die Optimierung über R ist notwendig.** Feste Radien liefern Summen aus ‖g‖₄³ und ‖g‖₂³, die für kleine Energien
  nicht durch C(W₂ + W₄) majorisiert werden; erst das Produkt ‖g‖₂‖g‖₄² ist homogen in den Energien.
- **Die L²-Norm allein reicht nahe der Singularität nicht.** |w|^{−2} liegt nicht in L²(B_δ); dort wird die L⁴-Norm
  gebraucht (δ^{1/4} → 0). Für die äußeren Ringe genügt p > 3/2 (R^{3/p′ − 2} → 0).
- **Zweiseitige Abschätzung (Bingsi).** Derselbe Weg mit z = min(1, e^{y/2} − 1) liefert |∇z|₂² ≤ 8πG·W₂ und
  |∇z|₄⁴ ≤ πG·W₄/(2ℓ²); hier ist e^y auf dem relevanten Bereich nach unten zu kontrollieren. Nicht Teil von T06.
- **Der Majorant η(t) = 8/(4+e^t) ist für y ∈ L⁶ unzulässig.** η∘y ∈ L² verlangte ∫_{y≤0} 1 < ∞; {y = 0} kann
  unendliches Maß haben. Ersetzt durch w(t) = (1 − e^{t/2})·2/(1 + e^t) mit |w(t)|⁶ ≤ 64·t⁶.
- **|w′(t)|⁴ ≤ e^{2t} ist falsch** (s = e^{t/2} = 1/2: |s² − 2s − 1|/(1 + s²)² = 1,12). Der Lean-Beweis schlug fehl;
  korrekt ist 3|s² − 2s − 1| ≤ 4(1 + s²)², also |w′|⁴ ≤ (256/81)e^{2t}.
- **Mathlib-Bestand erneut geprüft (11.12.2026):** Es gibt `ContDiffBump.normed` und die punktweise bzw. fast-überallige
  Konvergenz der Faltung mit normierten Bump-Kernen, aber keine Konvergenz in der Lᵖ-Norm, keine Young-Ungleichung (p,1)
  und keine Differenzierbarkeit von f⋆κ für lokal integrierbares f. Diese drei Bausteine der Stufe S sind Eigenleistung.

## 10. Mathlib-Protokoll (Stand 11.12.2026)

**Wiederverwendete Mathlib-Sätze** (Signatur jeweils vor Gebrauch per `#check` oder Quelltext geprüft):
`MemLp.integrable_norm_pow : MemLp f p μ → p ≠ 0 → Integrable fun x => ‖f x‖ ^ p` (p : ℕ);
`Integrable.mono' : Integrable g μ → AEStronglyMeasurable f μ → (∀ᵐ a, ‖f a‖ ≤ g a) → Integrable f μ`;
`Integrable.mono_nonneg`, `integrable_finsetSum`, `integral_mono_ae`, `integral_const_mul`, `integral_nonneg`;
`MemLp.exists_hasCompactSupport_eLpNorm_sub_le` (Dichte stetiger kompakt getragener Funktionen in Lᵖ; noch nicht verwendet);
`pow_le_pow_left₀ : 0 ≤ a → a ≤ b → a ^ n ≤ b ^ n`; `sq_le_sq₀ : 0 ≤ a → 0 ≤ b → (a ^ 2 ≤ b ^ 2 ↔ a ≤ b)`;
`Real.sqrt_le_left : 0 ≤ y → (√x ≤ y ↔ x ≤ y ^ 2)`; `Real.sqrt_mul`, `Real.sqrt_sq`, `Real.sqrt_le_sqrt`;
`HasDerivAt.comp`, `Real.hasDerivAt_exp`, `Real.one_le_exp_iff`, `Real.exp_le_one_iff`, `Continuous.div`.
Für Stufe S vorhanden (Beleg im Stufe-S-Dokument, Abschnitt 3): `ContDiffBump.normed`-API,
`ContDiffBump.convolution_tendsto_right_of_continuous`, `hasFDerivAt_integral_of_dominated_loc_of_lip`,
`integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`, `integral_integral_swap`, `lintegral_lintegral_swap`.

**Eigene Hilfssätze** (M1T06.lean, M1Morrey.lean): `quartic_energy_ge`, `morreyCubeBound_of_lapse_cube`,
`quartic_positive_infimum_of_lapse_cube`; `exp_half_sq`, `exp_double`, `exp_quarter`, `hasDerivAt_lapseMajorant`,
`lapseMajorantDeriv_closed`, `lapse_le_majorant`, `deriv_bound_small`, `deriv_bound_large`, `deriv_bound_all`,
`deriv_abs_three_le_four`, `lapseMajorantDeriv_abs_le_one`, `lapseMajorantDeriv_pow4_le_exp`, `exp_half_sub_one_le`,
`lapseMajorant_abs_le_two`, `lapseMajorant_abs_le_of_abs_le`, `lapseMajorant_pow6_le`, `gnormSq_scale`,
`integrable_fieldGradientSq`, `integral_le_const_mul_of_ae_le`, `sqrt_sq_mul`, `sqrt_mul_le`, `sqrt_mul_le_add`,
`integrable_lapseMajorant_pow6`, `majorant_grad_bounds`, `lapse_cube_estimate_of_morrey`.

**Eigenes analytisches Forschungsresultat, formal verifiziert:** Satz 8.2 – die Lapse-Würfelschranke folgt aus (O1) und (O2).

**In der gepinnten Mathlib nicht vorhanden** (gesucht am 11.12.2026; Verzeichnis `Analysis/Convolution/` und Datei
`ApproxIdentity.lean` existieren nicht, Faltung liegt in `Analysis/Convolution.lean`; kein Treffer für „mollif“):
Lᵖ-Norm-Konvergenz der Mollifikation, globale Young-Ungleichung (p,1), Differenzierbarkeit von f⋆κ für lokal
integrierbares f, schwache Kettenregeln, Poincaré, Morrey, klassische Sobolev-Räume W^{1,p}, Polarkoordinaten,
Fundamentallösung der Poisson-Gleichung. Diese Bausteine sind eigene Leistung und in den Stufen R, N, H, S zu formalisieren.

## 11. Offene Beweisverpflichtungen (Stand 11.12.2026, 14:25 UTC)

| Stufe | Inhalt | Stand |
|---|---|---|
| I | Reduktion (Satz 1.3) und Zusammensetzung (8.1–8.2) | formalisiert, Kernel + Standardaxiome |
| S6 | Majorant w: Majorisierung, L⁶, Ableitungsschranken | formalisiert, Standardaxiome |
| S7 | Lipschitz-Eigenschaften von w (1) und w′ (4) | hergeleitet, Formalisierung offen |
| S2 | Vertauschung von Mollifikation und schwachem Gradienten | hergeleitet, Formalisierung offen |
| S3 | Young-Ungleichung (p,1) für p = 2, 6 | hergeleitet, Formalisierung offen |
| S4 | Lᵖ-Konvergenz der Mollifikation | hergeleitet, Formalisierung offen |
| S5 | Schwache Kettenregel, damit (O2) `MajorantChainRule` | hergeleitet, Formalisierung offen |
| R | R1 Kugelvolumen, R2 Radiallemma, R3 Kernnormen | hergeleitet, Formalisierung offen |
| N | N1–N8 Fundamentallösung, N9–N10 Darstellungsformel | hergeleitet, Formalisierung offen |
| H | 6.1–6.4 Hölder und Optimierung, damit (O1) `MorreyMixed` | hergeleitet, Formalisierung offen |

T06 ist in der korrigierten Implementierung damit **nicht bewiesen**. Bewiesen: T06 folgt aus (O1) und (O2)
(Zieltyp unverändert), und die Majorant-Eigenschaften (S6). Offen: (O1), (O2) und alle zugehörigen Stufen.
