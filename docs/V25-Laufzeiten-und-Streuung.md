# Zwei Laufzeiten und die Grenzen inverser Streuung

[Interaktives Labor](V25-Labor.html) · [Lean zur Aberration](../forschung/ssz/phasemodelle/v25/SagnacAberration.lean) · [Lean zur Streuung](../forschung/ssz/phasemodelle/v25/InverseScattering.lean) · [Numerische Inversion](../tools/v25_optics.py)

Die HTML-Datei lokal im Browser öffnen. Die Beispiele verwenden synthetische Daten. Der erste Versuch rekonstruiert eine dimensionslose Geschwindigkeit. Der zweite bestimmt ein radiales optisches Profil unter zusätzlichen Annahmen.

## 1. Was zwei gerichtete Zeiten festlegen

Für einen stationären geführten Ring mit Laborumfang L > 0, c > 0 und |v| < c setze p = t₊ = L/(c−v), m = t₋ = L/(c+v). Dann gilt mit S = p+m und Δ = p−m

    β = v/c = Δ/S                 D = 2√(pm)/S
    q = √(p/m)                    η = ln q
    β = (q²−1)/(q²+1)             D = 2q/(q²+1).

Im Zähler von β steht die Differenz. Gemeinsame Skalierung beider Zeiten ändert keinen dieser Werte. Vertauschung sendet q auf 1/q, η auf −η und β auf −β. D bleibt gleich. Bei unbekannten richtungsabhängigen Verzögerungen reicht ein Zeitpaar nicht zur Bestimmung von v.

Die Identität Δ² + 4pm = S² gilt sogar für beliebige positive Zeiten. Die Identifikation D = 1/γ als Uhrenrate benötigt die relativistische Uhrenrelation. Die rationale Karte mit q > 0 erfasst den offenen oberen Halbkreis, einschließlich des Ruhepunkts (0,1). Rapiditäten addieren sich für kollineare Boosts. Der Kreiswinkel addiert sich im Allgemeinen nicht.

Für eine Einheitsrichtung (x,y,z) lautet die passive Aberration

    d = S − xΔ = p(1−x) + m(1+x) > 0,
    n′ = ((Sx−Δ)/d, 2√(pm)y/d, 2√(pm)z/d).

Das Quadrat der Zählernorm minus d² ist 4pm(x²+y²+z²−1). Damit ist die Norm invariant. Die Formel selbst folgt durch Anwendung des passiven Lorentzboosts auf (1,x,y,z) und Division durch die transformierte Zeitkomponente. Im V25-Modul hat die aktive Boostmatrix das umgekehrte Vorzeichen. Deshalb benutzt `passive_cone` dort −η und erhält x⁺′ = x⁺/q, x⁻′ = q x⁻.

| p/m | q | η | β | D |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 1 |
| 4 | 2 | ln 2 | 3/5 | 4/5 |
| 1/4 | 1/2 | −ln 2 | −3/5 | 4/5 |
| φ² | φ | ln φ | 1/√5 | 2/√5 |

Für |β| < 1 ist I(β) = ∫₀¹ du/(1−β²u²). Die geometrische Reihe konvergiert auf diesem Integrationsintervall gleichmäßig, da |β²u²| ≤ β² < 1. Gliedweises Integrieren liefert die Koeffizienten 1/(2n+1), insbesondere 1/3. Für β ≠ 0 ist I = atanh(β)/β, stetig ergänzt durch I(0)=1. Somit sind die transversalen Komponenten für die Ausgangsrichtung (0,1,0) gleich −tanh(βI) und sech(βI). Lean verwendet dafür die geschlossene Definition aus RapidityChart. Das Integralargument ist hier analytisch ausgeführt.

### Anschlüsse an den vorhandenen Beweisbestand

- SagnacFactorization und RapidityChart liefern die Ringdefinition, die Umkehrkarte, die Exponentialbeziehung sowie β I = η.
- UnitCircleLorentz liefert die beiden Lichtkegelgleichungen und tanh(ln φ). Die Annahme q = φ ist ein ausgewählter Messwert.
- UnitCircleTransition und EulerPhiTransposition liefern denselben komplexen Viertelschritt iφ. Dieser hat Betrag φ. Erst die Normierung trennt den reinen Phasenanteil ab.
- ClockRateReconstruction liefert im flachen statischen Fall mit A = 1 und h = I die Kontrolle D² = 1−β². Eine einzelne Geschwindigkeit misst nur eine quadratische Form in einer Richtung. Für einen allgemeinen symmetrischen räumlichen Tensor braucht man genügend unabhängige Richtungsdaten.

Bei zeitabhängiger Bewegung enthalten die Laborzeiten im idealisierten Ring Integrale der Form ∫₀ᵗ⁺ (c−v(t)) dt = L und ∫₀ᵗ⁻ (c+v(t)) dt = L. Die beiden Integrationsintervalle sind verschieden. Eine lokale Geschwindigkeit zu einem bestimmten Zeitpunkt ist daraus nicht eindeutig bestimmbar.

## 2. Von der Winkelverteilung zum Stoßparameter

Für repulsive Coulomb-Streuung, κ > 0, E > 0 und 0 < θ < π gilt

    b(θ) = κ cot(θ/2)/(2E),     db/dθ = −κ/[4E sin²(θ/2)],
    s(θ) = dσ/dΩ = b |db/dθ| / sin θ = (κ/4E)² / sin⁴(θ/2).

Lean beweist die Ableitung und die Einsetzung in den rotationssymmetrischen Flächenquotienten. Auf einem fallenden Ast folgt (b²)′ = −2 sin θ s(θ). Integration ergibt

    b²(θ) = b²(θ₀) + 2 ∫_θ^θ₀ sin u s(u) du.

Ohne Randwert bleibt eine additive Konstante in b² frei. So liefern b und √(b²+C) bei C > 0 auf demselben Winkelintervall denselben Querschnitt. Bei Rutherford ist b(π)=0 durch den Grenzwert gegeben. Bei gravitativer Streuung darf man diese Bedingung nicht ungeprüft übernehmen. Bei mehreren Ästen summiert der Detektor ihre Beiträge. Zählraten erfordern zusätzlich eine Normierung auf einfallenden Fluss, Raumwinkel und Nachweiseffizienz.

## 3. Von der Ablenkung zur optischen Geometrie

Für ds² = −A(r)c²dt² + B(r)dr² + r²dΩ² bezeichnet A hier die **quadrierte** statische Uhrenrate. Auf dem äußeren monoton wachsenden Ast mit A,B > 0 setze ρ = r/√A und F(ρ)=√(B/A) dr/dρ. Vorausgesetzt sind asymptotische Flachheit, ein einzelner Umkehrpunkt ρ₀=b und hinreichender Abfall. Der Stoßparameter b ist im Allgemeinen verschieden vom Flächenradius r₀.

    α(b) = 2b ∫_b^∞ [F(ρ)−1] / [ρ√(ρ²−b²)] dρ
         = 2 ∫₀^(π/2) [F(b/cos t)−1] dt.

Für J(r) = ∫_r^∞ α(b)/√(b²−r²) db bezeichnet r in dieser Zeile einen optischen Radius. Unter absoluter Integrierbarkeit darf man die Integrale vertauschen. Wegen

    ∫_r^ρ b db / [√(b²−r²) √(ρ²−b²)] = π/2

durch u=(b²−r²)/(ρ²−r²) folgt J(r)=π∫_r^∞ [F(ρ)−1] dρ/ρ. Somit ist F(r)−1 = −(1/π) dJ/d ln r an Stetigkeitsstellen. Der Code verwendet die Variable b=r/cos t und eine zentrale Differenz nach ln r. Rauschen wird beim Differenzieren verstärkt. Ein innerer Ast hinter einem Photonenring ist mit dieser Formel nicht erschlossen.

Das Licht in statischer Geometrie bestimmt nur die optische Metrik. Eine positive konforme Multiplikation aller Raumzeitkomponenten erhält die Quotienten. Bei bekannter, räumlich zugeordneter Uhrenrate D(ρ) erhält man auf invertierbaren Abschnitten r=ρD, A=D² und B=A F²/(dr/dρ)². Hierfür muss die Zeitnormierung bekannt sein. Eine beliebige Ringmessung ersetzt diese Funktion nicht.

## 4. Ein quantitativer Gegencheck

Für ein Testprofil ΔF = ε (μ/ρ)ⁿ mit μ=GM/c², n>0 ist Δα = ε (μ/b)ⁿ √π Γ((n+1)/2)/Γ((n+2)/2). Bei n=2 wird daraus π ε μ²/(2b²). Im Labor wird dieser Term zur Schwarzschild-Entwicklung 4μ/b + (15π/4)(μ/b)² addiert. Das entspricht F−1 = 2μ/ρ + (15/2+ε)(μ/ρ)² bis zur zweiten Ordnung. Ein beobachteter quadratischer Rest allein unterscheidet keine diskrete Struktur von einer glatten Korrektur.

Der Kleinwinkelquerschnitt hat für α = C₁μ/b + C₂(μ/b)² + … und C₁>0 die Form C₁²μ² θ⁻⁴ [1+(C₂/C₁²)θ+O(θ²)]. Das Testprofil verschiebt bei C₁=4 den relativen linearen Koeffizienten um πε/32. Für eine eigenständige Vorhersage muss ε vor der Auswertung aus der Theorie festliegen.

Im Labor wird der Rest bei festem B oberhalb der Messgrenze abgeschnitten. Für ρ < B liefert die Ableitung des abgeschnittenen Integrals ε̂ = ε [u + (ρ/B)²/(2u)] mit u=√(1−(ρ/B)²). Bei B=1,25ρ und ε=0,4 folgt ε̂=0,45333. Eine große Abweichung am Rand kann daher selbst bei exakten Daten entstehen.

**Reproduktion.** Im Repository laufen `python3 -IB tools/v25_optics.py` und `python3 -IB -m unittest discover -s tests -p test_v25_optics.py` ohne Fremdpakete. Die vier synthetischen Radien 15, 30, 60 und 120 ergeben bei 256 Mittelpunkten je Integral und Schritt 10⁻⁴ einen maximalen absoluten Profilfehler unter 3·10⁻⁷. Das ist ein Test an glatten Funktionen mit bekanntem Fernfeld, keine allgemeine Fehlerschranke.

Die in WST diskutierte Phase kann bei bekannter Frequenz und entfalteter Phase eine optische Verzögerung liefern. Absolute Weglängen, die Zerlegung in einzelne Segmente und die Herkunft der Verzögerung bedürfen weiterer Annahmen. Die Rechnung macht keine Aussage über die Neutralisierung von Strahlung.
