# 1 · Zwei Varianten der Kapazität

## Im korrigierten Profilraum bewiesen

Im [M1-Funktional](../ssz-v27/README.md) schreibe ρ=|f|², J=∫exp(−4y)ρ, W=W₂+W₄, e(Q)=inf F(Q,u) und E⋆=sup e(Q) über positive Ladungen. Setze

    U₀ = m²∫exp(−2y)ρ,   L = T+U₀,   δ = L/J.

Durch m⋆²ρ≤V(ρ)≤m²ρ mit m⋆²=m²−λ>0 ist U₀ endlich. J>0 erzwingt δ>0. [V31Recovery](V31Recovery.lean) beweist die Zulässigkeit der Skalierung f↦√t f für jedes t>0, einschließlich Verkleinerungen. J und T skalieren mit t, das neue Potential ist höchstens tU₀. Damit gilt

    e(Q) ≤ W + Q²/(4tJ) + tL.
    t = Q/(2J√δ)   ⇒   e(Q) ≤ W + Q√δ.

Die Wahl im Entwurf t=1/(J√δ) ist der Spezialfall Q=2 der optimierten Amplitude. Für beliebiges Q erzeugt die Wahl des Entwurfs ebenfalls eine verschwindende Fehlergrenze (1+Q²/4)√δ.

Nenne w einen Recovery-Wert, wenn für jedes ε>0 ein M1-Profil mit W≤w+ε und δ≤ε² existiert. Dann ist E⋆ der kleinste solche Wert. Für die eine Richtung hält man Q fest, setzt die Toleranz auf ε/(1+Q) und nimmt erst nach dem Grenzübergang das Supremum. Für die andere setze E=E⋆+ε und A=1+m²/m⋆². Wähle Q=2E√A/ε und ein Profil mit F≤E. Dann sind L≤AE und Q²≤4JE, also δ≤ε². Es handelt sich um ein Minimum von Werten mit einer Approximationsbedingung. Die Annahme durch ein einzelnes Profil ist damit nicht bewiesen.

## Übertragung zwischen beliebigen Parametersätzen

[V31Scale](V31Scale.lean) transportiert beide reellen Materiekomponenten und das Feld durch x↦x/a mit a=ℓ₂/ℓ₁. Die schwachen Ableitungen erhalten den Faktor 1/a. Das folgt durch Testen mit φ(ax) und Variablensubstitution. Das Volumen skaliert mit a³. Im zweiten Modell sind die Profile zulässig und es gilt

    W_neu = a G₁/G₂ W_alt,
    δ_neu ≤ (a⁻² + m₂²/m₁²) δ_alt.

Somit überträgt sich die Approximationsbedingung nach Verkleinern der Toleranz. Anschließend vertauscht man die Modelle. Das ergibt G₁E⋆₁/ℓ₁=G₂E⋆₂/ℓ₂. Der Referenzparametersatz im Existenzbeweis dient nur der Wahl eines Repräsentanten der universellen Konstante.

## Radiale Kapazität · analytischer Entwurf

[Radial](V31Origin.lean) verlangt absolute Stetigkeit auf kompakten Radialintervallen, Monotonie, Z(0)=0, Positivität für r>0, Z(∞)=1 und die drei gewichteten Integrabilitätsbedingungen für den Logarithmus und die beiden Energien. Definiere die radiale Kapazität als Infimum von

    W[Z] = (2/G) ∫₀^∞ r²(Z′/Z)² dr + (8ℓ²/G) ∫₀^∞ r² Z′⁴ dr.

Für y=2 log Z ist die lokale Energietransformation formal geprüft. [V31Morrey](V31Morrey.lean) beweist mit der eindimensionalen Integralabschätzung

    Z(r)⁴ ≤ 27r ∫₀ʳ s² Z′(s)⁴ ds,     Z(r)⁴/r → 0.

Für einen festen glatten Materiebuckel ψ im Ring 1<|x|<2 setze fε(x)=ψ(x/ε). Die Monotonie gibt T/J≤C Z(2ε)⁸/ε² und U₀/J≤m² Z(2ε)⁴. Beide verschwinden. Der zweite Vergleich benutzt dieselbe Dichte und schreibt exp(−2y)=Z⁴ exp(−4y). Eine untere Schranke für Z(ε)/Z(2ε) ist entbehrlich. Der Übergang zu schwachen dreidimensionalen Profilen erfordert das Entfernen des Punktes null, etwa mit Abschneidungen auf Ringen der Breite ε. Für den schwachen Ableitungstest verschwindet der Zusatzterm nach Hölder aus y∈L⁶ und der L^(6/5)-Norm der Abschneideableitung von Ordnung ε^(3/2). Die Integrale sind für jeden festen Ring endlich. Hieraus würde E⋆≤W[Z] folgen.

Umgekehrt wähle Qₙ→∞ und Profile mit Energie ≤E⋆+1/n. [large_charge_forces_small_lapse](V31Recovery.lean) schließt jede feste wesentliche Untergrenze für y schließlich aus. Denn y≥c impliziert F≥m⋆ exp(c)Q. Schneide y oberhalb null ab und ordne (−y)₊ symmetrisch fallend um. Wie im [V27-Argument](../ssz-v27/PLATEAU.md) kontrolliert man die Gradienten von (−y)₊ und 1−exp(−(−y)₊/2) getrennt. Dies führt zu monoton wachsenden Zₙ mit Zₙ(0)→0 und ohne höhere Feldenergie.

Die L⁴-Kontrolle der Gradienten von Zₙ ergibt lokale gleichmäßige Kompaktheit. Die homogene Sobolev-Abschätzung für yₙ gibt eine uniforme L⁶-Schranke. Fatou schließt ein Nullintervall des Grenzfeldes aus. Durch Monotonie gilt dann Z(r)>0 für r>0 und Z(∞)=1. Auf jedem kompakten Ring identifiziert lokale gleichmäßige Konvergenz die schwachen Grenzwerte von yₙ und Zₙ. Unterhalbstetigkeit und Ausschöpfung liefern W[Z]≤E⋆. Die gewichtete Gradientenabschätzung am Ursprung liefert absolute Stetigkeit bis null mittels Hölder mit dem integrierbaren Gewicht r^(−2/3).

Die letzten drei Absätze sind noch nicht vollständig in Lean übertragen. Dasselbe Kompaktheitsargument würde bei W≤E⋆−η und verschwindendem wesentlichen Infimum von Z ein Grenzprofil unterhalb der Kapazität liefern. Damit erhielte man die von [V30](../ssz-v30/README.md) benötigte untere Feldschranke. Die Schritte zur räumlichen Kompaktheit nach Translation bleiben eigenständig.
