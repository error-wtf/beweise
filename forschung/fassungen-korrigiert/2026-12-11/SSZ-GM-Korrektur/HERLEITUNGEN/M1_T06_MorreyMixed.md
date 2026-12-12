# T06, Verpflichtung (O1): gemischte Morrey-Abschätzung – Herleitung (Stufen R, N, H)

Herleitung: ZCode (im Auftrag von Lino und Carmen Casu). Stand der Herleitung: 11.12.2026.
Formaler Stand: siehe Abschnitt 7 (wird nach der Kernelprüfung nachgetragen).

## 0. Aussage und Status (vier getrennte Felder)

Aussage (`SSZ.M1.MorreyMixed v g` in `korrektur/M1Morrey.lean`): Ist v ∈ L⁶(ℝ³) (|v|⁶ integrierbar) und g der
schwache Gradient von v (bezüglich C_c^∞-Testfunktionen), und sind ‖g‖₂ < ∞ und ‖g‖₄ < ∞ (euklidische Norm von g),
so gilt fast überall

    |v(x)|³ ≤ K · ‖g‖₂ · ‖g‖₄²,     K = 81√3/(16π) = morreyK.

| Feld | Stand |
|---|---|
| Behauptung | obige Ungleichung, fast überall, mit der Konstanten K |
| Ebene A (Herleitung) | vollständig, Abschnitte 1–5 |
| Ebene B (Lean) | in Arbeit; siehe Abschnitt 7 |
| Beweisstand des Hauptziels | T06 ist **nicht** bewiesen, solange (O1) nicht kernelgeprüft ist |

## 1. Warum die Konstante keine Spiel lässt

Das Beweisverfahren ist: Newtonpotential-Zerlegung in Innen- und Außenteil einer Kugel B(x,r),

    |v(x)| ≤ ∫ K(x−z)|g(z)| dz,   K(y) = (1/4π)|y|⁻²,
    ∫_{B(x,r)} K|g| ≤ ‖K‖_{L^{4/3}(B_r)}‖g‖₄ = C₁ r^{1/4}‖g‖₄,   ∫_{B_r^c} K|g| ≤ ‖K‖_{L²(B_r^c)}‖g‖₂ = C₂ r^{−1/2}‖g‖₂,

mit C₁ = (12π)^{3/4}/(4π), C₂ = (4π)^{−1/2}. Minimum über r (an der Stelle a r^{1/4} = 2 b r^{−1/2}):

    min (C₁ r^{1/4} A + C₂ r^{−1/2} B)³ = (27/4)·C₁²·C₂·A²B = (81√3/(16π))·A²B.

Rechnung: (27/4)·(12π)^{3/2}/(16π²)·(4π)^{−1/2} = 27·12^{3/2}/(128π) = 27·24√3/(128π) = 81√3/(16π).

**Folgerung.** K ist genau die Konstante dieses Verfahrens. Jede gröbere Schätzung zerstört die Aussage:
(a) (a+b)³ ≤ 4(a³+b³) statt des exakten Minimums kostet den Faktor 12/(1+2^{1/3})³ ≈ 1,04;
(b) Supremumsnorm-Würfel statt euklidischer Kugel: ∫_{Würfel(r)} ‖y‖⁻^{8/3} ≥ ∫_{B_r} ‖y‖⁻^{8/3}, Gleichheit nie;
mit der Schranke |y|₂ ≥ max|y_i| wird C₁³ um mehr als den Faktor 2 vergrößert.
Deshalb: exakte Kugeln, exakte Minimumstelle. Für die Minimumstelle selbst genügt ein polynomialer Trick (Abschnitt 5).

## 2. Stufe R – Radialintegration und Kernnormen

E = EuclideanSpace ℝ (Fin 3), Volumen von B(0,1) gleich 4π/3. Mathlib (`integral_fun_norm_addHaar`, ohne Voraussetzung):

    ∫_E f(‖y‖) dy = 3 · (4π/3) · ∫₀^∞ ρ² f(ρ) dρ = 4π ∫₀^∞ ρ² f(ρ) dρ.

Unser Raum ist `Fin 3 → ℝ` (Supremumsnorm, Pi-Volumen). Die euklidische Norm ist ‖y‖₂ = √(Σ y_i²) = ‖toLp 2 y‖;
`PiLp.volume_preserving_toLp` überträgt Integrale. Translationen erhalten das Volumen
(`integral_add_right_eq_self`). Also für c ∈ ℝ³, r > 0, mit B(c,r) = {z : ‖z−c‖₂ < r}:

    R1. ∫_{B(c,r)} ‖z−c‖₂^{−8/3} dz = 4π ∫₀^r ρ^{−2/3} dρ = 12π·r^{1/3},
    R2. ∫_{B(c,r)^c} ‖z−c‖₂^{−4} dz = 4π ∫_r^∞ ρ^{−2} dρ = 4π/r,
    R3. ∫_{B(c,R)^c} 3δ²(‖z−c‖₂²+δ²)^{−5/2} dz = 12πδ²·[−(1/3)(ρ²+δ²)^{−3/2}]_R^∞ = 4πδ²(R²+δ²)^{−3/2}.

Integrierbarkeit ist Teil der Aussage (Mathlib liefert die Äquivalenz `integrableOn_fun_norm_addHaar`);
die eine Stelle z = c zählt nicht.

## 3. Stufe N – reguläre Fundamentallösung und Darstellungsformel

Für δ > 0 (alles radial, glatt auf ganz ℝ³; Schreibweise s(y) = ‖y‖₂²):

    Φ_δ(y) = (s+δ²)^{−1/2},   ∇Φ_δ(y) = −G_δ(y) mit G_δ(y) = y·(s+δ²)^{−3/2},
    ΔΦ_δ(y) = −ρ_δ(y),   ρ_δ(y) = 3δ²(s+δ²)^{−5/2},   ∫ρ_δ = 4π.

Nachrechnung: ∂_i∂_i[(s+δ²)^{−1/2}] = (s+δ²)^{−3/2} − 3y_i²(s+δ²)^{−5/2}; Summe über i:
3(s+δ²)^{−3/2} − 3s(s+δ²)^{−5/2} = 3δ²(s+δ²)^{−5/2}. Ferner ρ_δ → δ-Maß (Masse 4π), und |G_δ(y)| ≤ ‖y‖₂⁻² = 4πK(y).

**Satz N (Darstellungsformel).** w glatt mit kompaktem Träger, x ∈ ℝ³, δ > 0. Dann

    ∫ ρ_δ(x−z) w(z) dz = Σ_i ∫ G_{δ,i}(x−z) ∂_i w(z) dz.

Beweis: Partielle Integration (Mathlib `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`) je Koordinate mit
f = G_{δ,i}(x−·), g = w. Alle Integranden sind beschränkt und kompakt getragen. Es folgt

    ∫ G_{δ,i}(x−z) ∂_i w dz = −∫ (∂_i[G_{δ,i}(x−·)])(z) w dz = ∫ (∂_i G_{δ,i})(x−z) w(z) dz,

und Σ_i ∂_i G_{δ,i} = ρ_δ. ∎

**Satz N′ (Gültigkeit für geglättete L⁶-Funktionen).** v_n glatt, v_n ∈ L⁶, ∂_i v_n = g_{n,i} ∈ L² (alle i). Dann für alle x:

    4π·|v_n(x)| ≤ ∫ ‖x−z‖₂⁻² · |g_n(z)| dz,   |g_n|² = Σ_i g_{n,i}².

Beweis. (i) Abschneiden: w = v_n·η_R (η_R glatt, 0 ≤ η_R ≤ 1, η_R = 1 auf der Kugel um 0 mit Radius 2R,
Träger in der mit 4R, |∇η_R| ≤ c/R). Satz N ergibt

    ∫ ρ_δ(x−z) v_n η_R dz = ∫ ⟨G_δ(x−·), η_R g_n + v_n ∇η_R⟩ dz ≤ ∫ ‖x−z‖₂⁻² |g_n| dz + E_R(x),

mit |⟨G_δ(y), h⟩| ≤ |y|(s+δ²)^{−3/2}|h| ≤ ‖y‖₂⁻²|h| (Cauchy–Schwarz in ℝ³; bei y = 0 steht links 0) und

    E_R(x) ≤ ‖‖x−·‖₂⁻²‖_{L²(B(x,R)^c)} · (c/R) · ‖v_n‖_{L²(A_R)} ≤ √(4π/R)·(c/R)·c′R‖v_n‖₆ → 0.

(R ≥ 2‖x‖₂; A_r ist der Träger von ∇η_R; ‖v_n‖_{L²(A_R)} ≤ |B(0,4R)|^{1/3}‖v_n‖₆.)

(ii) R → ∞ bei festem δ: die rechte Seite von Satz N konvergiert gegen ∫ρ_δ(x−z)v_n dz (majorisierte Konvergenz,
Majorante ρ_δ(x−·)|v_n| ∈ L¹ nach Hölder (6/5, 6); ρ_δ ∈ L^{6/5}), die Gradientenseite gegen ∫⟨G_δ, g_n⟩ dz
(majorisiert, |G_δ,i||g_{n,i}| ∈ L¹ nach Hölder (2,2)); E_R → 0 nach (i).

(iii) δ → 0: ∫ρ_δ(x−z)v_n(z) dz = ∫ρ_δ(y)[v_n(x−y) − v_n(x)] dy + 4π v_n(x) (Translationsinvarianz, ∫ρ_δ = 4π).
Der erste Term geht gegen 0: auf ‖y‖₂ < η klein durch Stetigkeit von v_n in x (Masse ≤ 4π), auf η ≤ ‖y‖₂ < R
durch Beschränktheit von v_n auf der kompakten Kugel und Masse ∫_{B_η^c} ρ_δ = 4πδ²(η²+δ²)^{−3/2} → 0,
auf ‖y‖₂ ≥ R durch Hölder (6/5, 6) und R3: ≤ 6πδ²R^{−3}‖v_n‖₆ (R fest, dann R → ∞ nicht nötig: der Term ist für
jedes feste R ≤ Cδ²‖v_n‖₆ → 0). ∎

**Warum das Abschneiden in (i) nötig ist.** Für v_n ∈ L⁶ allein ist ∫|G_{δ,i}(x−z)||v_n(z)| dz nicht unbedingt
endlich: G_{δ,i} ∈ L^p genau für p > 3/2 (im Unendlichen wie |y|⁻²), v_n ∈ L⁶ liefert aber nur p′ ≤ 6, d. h.
es fehlt die Summierbarkeit für p′ < 3. Beispiel: v(x) = (1+|x|₂)^{−α} mit 1/2 < α < 1 liegt in L⁶, aber nicht in
L^p für p ≤ 3. Deshalb wird v_n vor der partiellen Integration abgeschnitten und der Grenzwert R → ∞ mit
majorisierter Konvergenz gebildet.

## 4. Stufe H – Hölder auf Kugel und Komplement

Für jedes r > 0, mit B = B(x,r), Zerlegung 1 = 1_B + 1_{B^c} und Hölder (4/3, 4) bzw. (2, 2):

    ∫ ‖x−z‖₂⁻²|g_n| ≤ (∫_B ‖x−z‖₂⁻^{8/3})^{3/4} (∫|g_n|⁴)^{1/4} + (∫_{B^c}‖x−z‖₂⁻⁴)^{1/2}(∫|g_n|²)^{1/2}
                   = (12π r^{1/3})^{3/4} J₄^{1/4} + (4π/r)^{1/2} J₂^{1/2}.

Mit r = s⁴ (s > 0) und Satz N′:

    (H)   c := 4π|v_n(x)| ≤ a·s + b·s^{−2}   für alle s > 0,
          a = (12π)^{3/4} J₄^{1/4},  b = (4π)^{1/2} J₂^{1/2},  J₂ = ∫|g_n|²,  J₄ = ∫|g_n|⁴.

## 5. Optimierung ohne Kubikwurzeln und Grenzübergang

**Optimierung.** Multiplikation von (H) mit s²: c·s² ≤ a·s³ + b für alle s > 0. Fall a = 0: c ≤ b·s⁻² für alle s,
also c = 0. Fall c = 0 trivial. Sonst s = 2c/(3a) > 0: c·s² = 4c³/(9a²), a·s³ = 8c³/(27a²), also

    b ≥ (4/9 − 8/27)·c³/a² = (4/27)·c³/a²,  d. h.  c³ ≤ (27/4)·a²·b.

Mit a²b = (12π)^{3/2}(4π)^{1/2}J₄^{1/2}J₂^{1/2} und c³ = 64π³|v_n|³:

    |v_n(x)|³ ≤ K·√J₄·√J₂,   K = (27/4)(12π)^{3/2}(4π)^{1/2}/(64π³) = 81√3/(16π) = morreyK.   (∗)

**Mollifikator-Ungleichungen.** κ_n ≥ 0 glatt, ∫κ_n = 1, Träger in der Kugel Radius 1/(n+1); v_n = M_κ v,
g_{n,i} = M_κ g_i. Dann ∂_i v_n = g_{n,i} überall (M1Moll: `hasFDerivAt_moll`, `moll_weak_commute`), v_n glatt, und

    |g_n(y)|² = Σ_i (∫ g_i κ(x−y) dy)² ≤ ∫ (Σ_i g_i²) κ(y−z) dz      (Jensen für Wahrscheinlichkeitsmaße,

denn 0 ≤ ∫Σ_i (g_i − c_i)² dν = ∫Σ_i g_i² dν − Σ_i c_i² mit c_i = ∫g_i dν). Integration: J₂ = ∫|g_n|² ≤ ∫|g|²;
J₄ = ∫(|g_n|²)² ≤ ∫((|g|²)⋆κ_n)² ≤ ∫|g|⁴ (skalares Jensen, M1Moll `integral_moll_sq_le`, angewandt auf |g|² ∈ L²).

**Grenzübergang n → ∞.** v ∈ L⁶ liegt auf jedem Würfel Q in L² (Hölder). Nach M1Moll (`moll_eq_moll_cut`,
`tendsto_integral_sq_moll_sub`) gilt auf Q für n ≥ n₀(Q): v_n = M_κ(v·1_{Q′}) und ∫_Q|v_n − v|² → 0.
Sei A_ε = {x : |v(x)|³ ≥ K√J₄√J₂ + ε}. Für x ∈ A_ε ist (nach (∗) mit J₂, J₄ statt J₂,n, J₄,n)

    |v_n(x) − v(x)| ≥ ((K√J₄√J₂ + ε)^{1/3} − (K√J₄√J₂)^{1/3}) =: d_ε > 0,

also d_ε²·|A_ε ∩ Q| ≤ ∫_Q|v_n − v|² → 0 (Markov), d. h. |A_ε ∩ Q| = 0; Vereinigung über ε = 1/m und Q = Würfel
Radius m liefert |A| = 0. ∎ (Zusammen mit (O2) und `quartic_positive_infimum_of_morrey_mixed` folgt T06.)

## 6. Mathlib-Protokoll (Suchprotokoll, Stand 11.12.2026)

Gesucht (grep über `Mathlib/`): `volume_ball|volume_sphere|polarCoordinates|sphericalCoord`, `fundamental solution`,
`NewtonianPotential`, `Green identity`, `Laplacian`, `Morrey`, `Sobolev`, `Riesz potential`, `Poisson equation`,
`layer cake`, `Holder|Hölder`, `rpow`-Integrale, `measurePreserving_*`, `integral_comp_*`, `dominated_convergence`.

**Korrektur einer früheren Fehlaussage von mir** (in `M1_T06_StufeS_Kettenregel.md`, Abschnitt 3, stand „nicht vorhanden
bzw. nicht anwendbar: … Morrey; klassische Sobolev-Räume W^{1,p}“ und „globale Young-Ungleichung (p,1)“). Tatsächlich
vorhanden in dieser Version:
* `Analysis/FunctionalSpaces/SobolevInequality.lean` – Gagliardo–Nirenberg–Sobolev für kompakt getragene C¹-Funktionen
  (`MeasureTheory.eLpNorm_le_eLpNorm_fderiv_of_eq`, `…_of_le`, `eLpNorm_le_eLpNorm_fderiv_one`).
* `Analysis/Distribution/Sobolev.lean`, `Analysis/FunctionalSpaces/BesselPotentialSpace.lean` – Sobolevräume H^{s,p}
  temperierter Distributionen (Fourierdefinition), inkl. `TemperedDistribution.besselPotential_neg_two_laplacian_eq`.
* `Analysis/Convolution.lean`: `eLpNorm_convolution_integrand_le`, `enorm_convolution_le` (Lᵖ ⋆ L^q → L^∞ für
  konjugierte Exponenten), `ConvolutionExists.of_memLp_memLp`.
* `MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean`, `MeasureTheory/Constructions/HaarToSphere.lean`
  (`integral_fun_norm_addHaar`), `Analysis/SpecialFunctions/PolarCoord.lean`, `MeasureTheory/Integral/Layercake.lean`.
Für (O1) nicht vorhanden (nach Suche): Fundamentallösung des Laplace-Operators / Newtonpotential / Greensche Identität /
Morrey-Ungleichung (L^∞-Schranke durch L^p-Gradienten, p > n) / Weiche L^∞-Einbettung. Diese Bausteine sind daher eigene
Leistung (Stufe N mit regulärer Fundamentallösung, Stufe H). Die Young-Ungleichung (p,1) (Lᵖ ⋆ L¹ → Lᵖ) habe ich nicht
gefunden; für (O1) wird sie nicht benötigt (Jensen-Abschnitt 5). Die Gagliardo–Nirenberg-Sobolev-Ungleichung liefert
‖u‖_q ≤ C‖∇u‖_p (p < n) – nicht die benötigte L^∞-Schranke.

## 7. Formale Umsetzung (wird nach Kernelprüfung nachgetragen)

Geplante Module: `korrektur.M1Kern` (Stufe R), `korrektur.M1Potential` (Stufe N), `korrektur.M1MorreyMixed` (H, 5).
