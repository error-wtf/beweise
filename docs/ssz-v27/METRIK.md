# Vom gerichteten Zeitvergleich zur Bahnstruktur

## 1 · Richtung und Normierung

Für positive Faktoren Fᵢ=1+Ξᵢ und Fₐ=1+Ξₐ setze q=log F und D=exp(−q). Bei gleicher Referenzzeit ist das Verhältnis der inneren zur äußeren Uhrenrate Dᵢ/Dₐ=exp(qₐ−qᵢ). Allgemein bestimmen zwei positive gerichtete Zeiten a,b die Rapidität η=log(a/b)/2 und β=tanh η=(a−b)/(a+b). Die Euler-Darstellung exp(iθ)=sech η+i tanh η wählt cos θ>0. Multiplikation der Verhältnisse addiert die Rapiditäten und liefert (β₁+β₂)/(1+β₁β₂). Die Winkel θ addieren sich dabei im Allgemeinen nicht. Eine gemeinsame Skalierung bleibt unsichtbar. Erst T=2ab/(a+b) liefert a=T/(1−β), b=T/(1+β). [Geometrie in Lean](V27Geometry.lean)

## 2 · Vier Phasen und drei Messwege

Staple die Zeilen (1,1,1), (1,−1,−1), (−1,1,−1), (−1,−1,1) als Matrix U. Für J=UL sind die Zeilensumme null und JᵀJ=4LᵀL. Ausmultiplizieren über die sechs ungeordneten Paare gibt Σ(Jᵢ−Jⱼ)ᵀ(Jᵢ−Jⱼ)/16=LᵀL. Jede positiv definite Matrix H besitzt einen solchen Faktor L. Dies beweist punktweise Realisierbarkeit. Für echte Phasen müssen die Zeilenformen lokal geschlossen sein und global für reellwertige Phasen verschwindende Perioden haben. Bei Rang drei ist die relative Phasenabbildung lokal invertierbar in den euklidischen Unterraum orthogonal zu (1,1,1,1). Ihre induzierte Metrik ist flach. Krümmung erfordert etwa zusätzliche Dimensionen oder ein unabhängiges bewegliches Bezugssystem.

Mit u=v/c, x⁰=ct und Signatur (−+++) gilt für eine metrische Uhr

    Q(u)=(dτ/dt)²=A−2bᵀu−uᵀHu,   A=−g₀₀, bᵢ=g₀ᵢ, Hᵢⱼ=gᵢⱼ.

Auf einem zusammenhängenden offenen Geschwindigkeitsgebiet mit Ruhepunkt ist konstante Hesse-Matrix genau die Bedingung für diese quadratische Form einschließlich affiner Anteile. Zweimaliges Ableiten liefert −2H, der Gradient bei null liefert −2b. A>0 und H positiv definit sichern die Signatur durch das Schur-Komplement. Für die Teilchenwirkung mit Lagrangefunktion −mc²√Q ergibt zweimalige Ableitung nach v bei Ruhe, dividiert durch m,

    I=H/√A+bbᵀ/A^(3/2).

Im statischen arealen System mit radialem H-Eintrag B gilt für radiales Licht s=|dr/dt|/c=√(A/B). Bei AB=1 folgt s=A und B=A/s²=√A Iᵣᵣ. Also muss die radiale Phasenkomponente h denselben Wert ergeben. [three_routes](V27Metric.lean) prüft die Implikation unter diesen Gleichungen. Eine ruhende Uhr allein bestimmt B nicht. Die unabhängige Ableitung von h und I aus einer Feldwirkung fehlt. Schon der räumliche tangentiale Schnittkrümmungswert (1−1/B)/r² verhindert bei B≠1 die reine dreidimensionale Phasenrealisierung auf einer Umgebung.

## 3 · Stationäre Lichtlaufzeiten

Auf einem fest geführten Kreis mit konstanten Koeffizienten und A,G>0 gilt ds²=−Ac²dt²+2Cc dt dϕ+G dϕ². Die beiden zukunftsgerichteten Nullwege über einen Umlauf liefern

    T±=2π(√(C²+AG)±C)/(Ac)
    T+−T−=4πC/(Ac),   T+T−=4π²G/(Ac²).

Mit ϕ₀=ϕ+Ωt auf einem statischen Kreis ist G=r², C=Ωr²/c und A=A₀−Ω²r²/c². Der mitrotierende Empfänger misst √A mal die Zeitdifferenz, also 4πΩr²/(c²√A). Die Führung ersetzt die radiale Geodätengleichung. Ein freier Photonenring braucht zusätzlich deren Erfüllung.

## 4 · Schwachfeldtest

Der [Portalansatz](https://github.com/error-wtf/ssz-research-portal/blob/84b6a518d139e559b215f9a4559e306e86d0ceee/assets/js/physics.js) setzt x=r/rₛ, rₛ=2GM/c², F=1+Ξ, A=F⁻² und hier B=1/A voraus. Schreibe u=1/(2x) und Ξ=u+κu²+O(u³). Dann ist A=1−2u+(3−2κ)u²+O(u³). Die isotrope Radialkoordinate ρ erfüllt d log ρ=dr/(r√A). Bei Normierung im Unendlichen gilt r=ρ(1+w+O(w²)), w=GM/(ρc²), folglich u=w−w²+O(w³).

    A_iso=1−2w+(5−2κ)w²+O(w³),   r²/ρ²=1+2w+O(w²).

In der [PPN-Konvention von Will](https://pmc.ncbi.nlm.nih.gov/articles/PMC5256066/) ergeben sich γ=1 und β=5/2−κ für diesen statischen Test. Der tatsächliche Außenast Ξ=u ergibt β=5/2. Der GR-Wert β=1 würde κ=3/2 und log F=u+u²+O(u³) verlangen. Dieser Koeffizient folgt bisher aus keiner hier bewiesenen SSZ-Dynamik. Der Außenast bleibt unverändert. Es wurden keine Messwerte angepasst.

## 5 · Effektive Quelle und Krümmung

Setze G=c=1 und ds²=−A dt²+dr²/A+r²dΩ². Mit Ableitungen nach r und M(r)=r(1−A)/2 ergibt die direkte Kontraktion in [curvature.py](curvature.py)

    Gᵃ_b=8π diag(−ρ,pᵣ,pₜ,pₜ)
    8πρ=2M′/r²=(1−A−rA′)/r²,   pᵣ=−ρ
    8πpₜ=A″/2+A′/r
    pᵣ′=−(ρ+pᵣ)A′/(2A)+2(pₜ−pᵣ)/r
    K=A″²+4(A′/r)²+4(1−A)²/r⁴.

Die Erhaltung folgt auch durch Differenzieren von pᵣ. Diese effektive Quelle ist durch die Einstein-Gleichung definiert. Für eine eigenständige dynamische Erklärung fehlen eine kovariante Wirkung mit Kopplungen und der Nachweis, dass ihre Lösungen diese Metrik erzeugen.

## 6 · Freie Bahnen

In der Äquatorebene sind E=A dt/dλ und L=r²dϕ/dλ konstant. Mit ε=1 für Eigenzeit bzw. 0 für affine Nullbahnen gilt

    ṙ²=E²−V,   V=A(ε+L²/r²),   r̈=−V′/2.

Radial gilt L=0. Für die Kreisbahnen bezeichnen ab jetzt p und q die erste und zweite x-Ableitung von F. Setze D=F+xp und S=(3p+xq)F+xp². Die Ableitung von A/x² ist −2D/(x³F³). Zeitartige Kreisbahnen erfordern bei p<0 die Bedingung D>0. Aus V′=0 folgt

    L²/rₛ²=−x³p/D,   E²=1/(FD),   d(L²/rₛ²)/dx=−x²S/D².

Differenzieren der Kreisbedingung entlang des Astes zeigt, dass V″ bei festem L für S<0 positiv ist. Außen ab x=2,2 gilt F=1+1/(2x), D=1 und L²/rₛ²=x/2. Innen bis x=1,8 gilt z=(1+√5)/(2x), F=2−exp(−z), D=exp(−z)(2exp z−1−z)>0. Dort steigt x²z/(2exp z−1−z) streng mit x. Beide Äste sind stabil.

Das verbindende Polynom fünften Grades gleicht Wert, erste und zweite Ableitung an beiden Enden an. [Intervallrechnung](bridge.py) und [Kontrollen](controls.txt) isolieren alle Nullstellen im Übergang bei F>0 und p<0.

| x ungefähr | Vorzeichenwechsel | Bedeutung |
|---|---|---|
| 1,88488501261 | D von + nach − | stabiler Photonenring |
| 2,00186648706 | S von − nach + | D<0, keine zeitartige Kreisbahn |
| 2,13053951683 | D von − nach + | instabiler Photonenring |
| 2,19986689698 | S von + nach − | innere Stabilitätsgrenze des äußeren Astes |

Der äußere ISCO ist keine globale Untergrenze aller stabilen Bahnen. Die innere Familie reicht beliebig nahe an null. Die Ringe hängen vom gewählten Übergang ab.

## 7 · Kausalstruktur im Gebiet r>0

A bleibt positiv und strebt innen gegen 1/4. Die übrigen Ableitungsterme fallen dort exponentiell ab, also K ∼ 9/(4r⁴). Einlaufende radiale Lichtstrahlen erreichen r=0 wegen |ṙ|=E in endlicher affiner Zeit. Die zeitartige singuläre Grenze macht die Raumzeit unvollständig. Aus jedem regulären Punkt erreicht auslaufendes radiales Licht das asymptotische Ende. In diesem Modell gibt es weder einen statischen Killing-Horizont noch einen Ereignishorizont relativ zu diesem Ende. Der zeitartige Gradient von t sichert stabile Kausalität. Ein kausaler Diamant zwischen zwei Ereignissen bei gleichem Radius R mit Zeitabstand größer als 2∫₀ᴿ dr/A enthält eine Folge mit r gegen null ohne konvergente Teilfolge im Gebiet. Globale Hyperbolizität scheitert.
