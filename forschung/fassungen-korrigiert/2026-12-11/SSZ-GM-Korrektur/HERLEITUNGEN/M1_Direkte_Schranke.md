# Vom schwachen Gradienten zur Kontrolle minimierender Folgen

Fortsetzung am 12. Dezember 2026 durch Codex auf Basis von ZCodes M1. Die früheren Manifeste und Gruppenprotokolle dokumentieren den damaligen Stand. Für die Erweiterung sind die Module und Einzelbelege des Repository-Replays maßgeblich. Die Typen der zentralen verwendeten Bibliothekssätze stehen in [MATHLIB_TYPEN_P1_P3.txt](MATHLIB_TYPEN_P1_P3.txt).

## 1. Kettenregel und Niveaufläche

Die Testklasse ist C∞ mit kompaktem Träger in drei Dimensionen. Das Segmentprofil liefert y in L⁶ und gᵢ in L² mit ∫ y ∂ᵢφ = −∫ gᵢφ. Für eine Lipschitzfunktion ψ mit beschränkter lipschitzstetiger Ableitung d wenden wir die klassische Kettenregel auf die Glättungen yₙ an. Ihre Ableitungen sind die Glättungen gᵢ,ₙ. Partielle Integration gegen φ hat keinen Randterm. Auf dem kompakten Testträger reicht L⁶-Konvergenz von yₙ für die linke Seite, da |ψ(yₙ)−ψ(y)| ≤ L |yₙ−y|. Rechts zerlegen wir

    d(yₙ)gᵢ,ₙ − d(y)gᵢ = (d(yₙ)−d(y))gᵢ,ₙ + d(y)(gᵢ,ₙ−gᵢ).

Der erste Term verschwindet nach Integration gegen φ durch die Lipschitzschranke für d, lokale L²-Konvergenz von yₙ und beschränkte L²-Normen der geglätteten Gradienten. Der zweite verschwindet durch die gleichmäßige Schranke für d und L²-Konvergenz der Gradienten. Die Formalisierung in M1LapseKette benutzt die vorhandenen Faltungsabschätzungen. Für eine zweite Approximation Aₙ,Dₙ genügen punktweise Konvergenz und die integrierbaren Majoranten L|y ∂ᵢφ| und C|gᵢ φ|. Damit bleibt die schwache Gleichung im Grenzwert erhalten.

Für b ≥ 0 wählen wir die Rampe min(1,max(0,n(b−t))). Sie liegt in [0,1] und konvergiert auch bei t=b gegen den Indikator von t<b. Multipliziert mit exp(min(t,b)/2)/2 ist sie beschränkt und für jedes n Lipschitz. Integration ab 0 liefert die glatten Kompositionen im Sinne der obigen C¹-Regel. Dominierte Konvergenz auf dem endlichen Integrationsintervall und anschließend in der Testgleichung liefert

    z_b(t) = exp(min(t,b)/2) − 1,
    ∂ᵢ z_b(y) = 1_{y<b} exp(y/2) gᵢ / 2   (schwach).

Der Wert 0 auf der Niveaufläche folgt aus der gewählten Approximation. Es wird keine Nullmenge für {y=b} vorausgesetzt. Die ungekappte Exponentialfunktion würde die globale Ableitungsschranke verletzen.

## 2. Direkte Konstante

Setze A=∫|g|², B=∫exp(2y)|g|⁴ und a=exp(b/2)/2. Wegen z_b(0)=0 und Lipschitzkonstante a gehört z_b(y) zu L⁶. Der Gradient ist messbar, sein Quadratintegral ist höchstens a²A und sein viertes Integral höchstens B/16. Für beide Integrale wird Integrierbarkeit mitbewiesen. Der M1-Satz morreyMixed ergibt fast überall

    |z_b(y)|³ ≤ [81√3/(16π)] (a/4) √(AB).

Mit A=8πG W₂ und B=8πG W₄/ℓ² folgt aus 2√(W₂W₄) ≤ W₂+W₄

    |z_b(y)|³ ≤ exp(b/2) C (W₂+W₄),     C=81√3 G/(32ℓ).

Für b=0 erhält man den negativen Anteil im Betrag. Die bestehende Energiebrücke liefert für Q>0 die Untergrenze min{4ℓ/(81√3 G), m*Q/4} mit m*=√(m²−λ). Für b=2 log 2 ergibt sich die beidseitig verwendbare Abschätzung mit 2C. Bei E≤1/(16C) ist der Betrag des abgeschnittenen Ausdrucks höchstens 1/2. Der obere Abschneider bei 1 ist daher inaktiv. Quadrieren von 1/2 ≤ exp(y/2) ≤ 3/2 liefert die Grenzen 1/4 und 9/4. Der ältere Majorantenbeweis bleibt unabhängig erhalten.

## 3. Gemeinsame Ausnahmemenge

Für jede rationale Zahl q gilt die Schranke mit b=max(0,q) fast überall. Durch abzählbaren Schnitt gilt sie für alle diese q zugleich. Stetigkeit beider Seiten in q und Dichtheit erweitern sie auf alle reellen q. Erst jetzt darf q=y(x) gewählt werden. Für y≥0 erhält man mit s=max(0,exp(y/2)−1) die Abschätzung s³/(1+s) ≤ C(W₂+W₄). Für y<0 ist s=0. Bei Energie höchstens E gilt für s>1 daher s² ≤ 2CE. Der Fall s≤1 und Monotonie des Logarithmus liefern zusammen y ≤ 2 log(2+√(2CE)). Diese obere Schranke gilt auf jedem Energiesubniveau.

## 4. Kleine Ladungen und T08

Sei E₀>0 vorgegeben. Der glatte, nichttriviale T02-Bump h(x/r) mit Vakuumfeld ist für jedes r>0 zulässig. Seine Energie ist

    Q²/(4r³A₀) + rT₀ + r³V₀,

wobei A₀=∫h²>0, T₀=∫|∇h|² und V₀=∫potential(h²). Bei Q=0 liefert Stetigkeit der letzten beiden Terme bei r=0 ein festes r>0 mit Energie unter E₀. Erst danach liefert Stetigkeit in Q bei festem r ein Q₀>0 für dasselbe Profil. Ein Radius null wird niemals als zulässig eingesetzt.

Wähle E₀=1/(16C). Jeder Infimumzeuge liegt für 0<Q<Q₀ strikt unter E₀. Aus Konvergenz der Energien folgt ein N, ab dem die ganze Folge unter E₀ liegt. Dann ist exp(2y)≥1/16 fast überall. Die integrierbare gewichtete vierte Potenz dominiert daher die ungewichtete bis auf Faktor 16. Mit W₄ ≤ E erhält man ab N

    ∫|∇yₙ|⁴ ≤ 16 (8πG/ℓ²) E₀.

Das ist small_charge_fourth. Q₀ hängt nur von den Parametern ab, N darf von der Folge abhängen. Dieses Argument zeigt weder strikte Bindung unter mQ noch die Existenz einer stark konvergenten Teilfolge modulo Translationen. Es schließt T07 und T08 nicht.

## 5. Strikte Bindung für alle positiven Ladungen

Das zusätzliche Modul M1Bindung schließt die Lücke zur strikten Bindung aus Abschnitt 4 mit einem *anderen* Versuchsprofil. Wir fixieren Q>0. Sei h der glatte T02-Bump, Θ die nichtnegative glatte Hülle mit Θ=1 überall, wo h≠0. Schreibe

    I=∫h²>0,  T=∫|∇h|²,  U=∫|∇Θ|²,  V=∫|∇Θ|⁴.

Für 0<t≤1 wähle z=t⁴, R=t⁻³, N=Q exp(−3z)/(2m), c=√(N/(R³I)). Setze f(x)=c h(x/R) reell und y(x)=−z Θ(x/R). Diese glatten Profile sind kompakt getragen. Der nichtverschwindende Bump liefert positive Norm. Die Ableitungen sind echte schwache Ableitungen. Die Skalierung des Gradienten gibt R³/R²=R für die zweite Potenz und R³/R⁴=1/R für die vierte. Für die vierte Potenz belegt fourth_scaling die Integrierbarkeit über die Stetigkeit und den Träger der partiellen Ableitungen. Wegen y≤0 gilt exp(2y)≤1. Somit sind auch die gewichteten vierten Potenzen integrierbar.

Die Norm ist N. Auf dem Materieträger gilt y=−z, außerhalb verschwinden Dichte und Potential. Die gewichtete Norm ist folglich exp(4z)N. Aus log(1+bρ)≤bρ für ρ≥0 folgt potential(ρ)≤m²ρ. Das ist der vorhandene Satz SSZPaper.potential_upper mit m²−λ als erstem Parameter. Integration liefert die Potentialschranke exp(2z)m²N. Die Wahl von N macht den Ladungsterm und diese obere Schranke gleich groß. Ihre Summe ist exakt mQ exp(−z).

Die kinetische Energie beträgt NT/(IR²), also höchstens A t⁶ für A=QT/(2mI). Die Feldenergien sind W₂=B t⁵ mit B=U/(8πG) und W₄≤D t¹⁹ mit D=ℓ²V/(8πG). Daher

    E_Q⁽⁴⁾(f,y) ≤ mQ exp(−t⁴) + A t⁶ + B t⁵ + D t¹⁹.

Für K=A+B+D genügt t=min(1,mQ/(4(K+1))). Dann gilt Kt<mQ/2. Für 0≤z≤1 folgt aus exp(z)≥1+z und (1−z/2)(1+z)≥1 die Abschätzung exp(−z)≤1−z/2. Die Kosten sind höchstens Kt⁵<(mQ/2)t⁴. Damit liegt die Energie strikt unter mQ. T06 liefert den positiven Infimumzeugen e, der höchstens diese Energie hat. Die Familie im Hilfssatz binding_of_trial_family ist in quartic_strict_binding vollständig konstruiert. Es bleibt keine Profilannahme.

## 6. Was T07 noch braucht

Aus dem Infimumzeugen wählen wir für jedes n ein Profil mit Energie unter e+1/(n+1). Die untere Schranke e und der Sandwichsatz liefern eine minimierende Folge. Gälte T08, würde es für diese Folge bei kleiner positiver Ladung einen globalen Minimierer liefern. Das beweist die Implikation T08 ⇒ T07 in quartic_small_charge_of_compactness. Für T07 genügt auch ein direkter Existenzbeweis. Weder die Bindung an die freie Schwelle noch die vierte Momentenschranke beweist allein die Kompaktheit modulo Translationen.
