# V8 – Haar-Orientierung, Rotationsdynamik und Mikrokorrelationen

**Status:** analytische Modellresultate und nicht kernelgeprüfte Lean-Entwürfe.
V7 wird erweitert, nicht ersetzt. Die acht ursprünglichen Hauptziele und das
Plateauziel bleiben offen. Dieses Kapitel führt keine neue physikalische SSZ-
Grundgleichung ein.

## 1. Von vier über fünf zu zwanzig: die geometrische Quadratur

Sei T={n₁,…,n₄} der normierte reguläre Tetraeder aus V6.
V7 konstruiert fünf tetraedrische Konfigurationen, deren 20 Richtungen den
Dodekaeder bilden. Seine Rohkoordinaten sind (±1,±1,±1) und die zyklischen
Permutationen von (0,±φ⁻¹,±φ), φ=(1+√5)/2; Normierung durch √3.
Die fünf Tetraeder und die Orientierung der Koordinaten sind in
`reference/orientation_coordinates_v7.json` festgelegt.
Die Identitäten φ²=φ+1, φφ⁻¹=1 und φ²+φ⁻²=3 erklären die
exakte Gleichheit des zweiten und vierten Moments mit der Kugel; die
Antipodalität löscht alle ungeraden Momente. V7 ist eine sphärische 5-Design-
Quadratur. Eine Abweichung sechster Ordnung bleibt (auf der x-Achse 1/189).

Die Hierarchie 4 → 5×4=20 → kontinuierliche Orientierung ist eine
Quadratur im Sinn einer Integration auf S². Sie ist keine klassische
Quadratur des Kreises (mit Zirkel und Lineal wegen der Transzendenz von π
unmöglich), und aus der Geometrie allein folgt weder Raumzeitdynamik noch
Lorentzinvarianz. Insbesondere begründet φ keine neue Naturkonstante.

## 2. Haar-Pushforward: sämtliche Ordnungen

G=SO(3), μ normiertes Haar-Maß, σ normiertes Oberflächenmaß auf S².
Für jedes feste n∈S² ist die Bildverteilung (R↦Rn)_#μ rotationsinvariant:
für S∈G folgt dies aus der Linksinvarianz von μ. Die einzige
rotationsinvariante Wahrscheinlichkeitsverteilung auf S² ist σ.
Beweis der Eindeutigkeit: Für stetiges f ist g(x)=∫f(Rx)dμ(R) wegen
Transitivität und Rechtsinvarianz konstant. Integration von g gegen
eine beliebige rotationsinvariante Wahrscheinlichkeit ergibt mittels
Fubini deren Integral von f und damit stets denselben Wert. Maße sind
durch stetige Testfunktionen bestimmt. Folglich gilt für jedes σ-
integrierbare f (messbarer Repräsentant):

    ∫ (1/4) Σ_j f(Rn_j) dμ(R) = ∫ f(n) dσ(n).

Tetraedergeometrie ist für diese Einzelrichtungsidentität nicht notwendig;
sie ist entscheidend für die exakt isotropen lokalen Momente und die
Korrelationen. Für |e|=1 ist e·n unter σ gleichverteilt auf [-1,1]
(Kugelkoordinaten). Daher M_{2k}=1/(2k+1), M_{2k+1}=0. Für |β|<1
liefert gleichmäßig konvergente geometrische Reihe
F(β)=atanh(β)/β (bei β=0 stetig als 1). Die Lichtinterzeptionskinematik
aus V6 bleibt davon zu unterscheiden.

Keine endliche Richtungsmenge kann sämtliche Kugelmomente reproduzieren:
für ihre Stützstellen u_i verschwindet das Polynom ∏_i |n-u_i|² auf
allen Stützstellen, sein Kugelintegral ist aber strikt positiv.

## 3. Diskreter, lokal definierter Prozess

Definiere S_j^±=Rot(n_j,±α). Unabhängige Übergänge auf G:

    R_{k+1}=R_k S_k,
    ν=1/2 δ_I + (1/16) Σ_j (δ_{S_j^+}+δ_{S_j^-}).

Keine ausgezeichnete externe Achse ist nötig: alle Achsen sind im
lokalen Tetraederkoordinatensystem definiert. Linksmultiplikation der
gesamten Bahn mit festem Q∈SO(3) ändert die Übergangsvorschrift nicht.
Ein Labelwechsel durch eine eigentliche Tetraedersymmetrie lässt die
Schrittverteilung invariant. Die Wahl der Wahrscheinlichkeiten und des
Winkels ist ein Modellpostulat, keine abgeleitete SSZ-Mikrophysik.

Eine konkrete geometrisch motivierte Wahl ohne frei einzustellenden
Winkel ist α=arccos(1/3)=π−arccos(−1/3).
Dann ist α/π irrational: wäre es rational, wäre z=exp(iα) eine
Einheitswurzel; z+z⁻¹=2/3 wäre eine rationale algebraische ganze Zahl,
also eine ganze Zahl – Widerspruch. Die Potenzen der Rotation um
eine Achse sind damit dicht im zugehörigen SO(2). Zwei nicht parallele
Achsen erzeugen zusammen SO(3): ihre Lie-Algebra-Generatoren und deren
Kommutator spannen so(3) auf. Der Abschluss der erzeugten Untergruppe
ist daher ganz SO(3).

Warnung: α=2π/3 liefert dagegen nur Tetraedersymmetrien und keine
Isotropisierung der lokalen Punktmenge. Eine Regel, die nur die
vier Richtungen permutiert, ändert die Punktmenge überhaupt nicht.

## 4. Eindeutiges Gleichgewicht, schwache Konvergenz

Für jede nichttriviale irreduzible unitäre Darstellung π_l sei
A_l=1/2 I+(1/16)Σ_j (π_l(S_j^+)+π_l(S_j^-)).
Der symmetrische Schritt macht A_l selbstadjungiert; die Lazy-
Komponente bewirkt 0≤A_l≤I. Es gilt

    ⟨v,(I−A_l)v⟩=(1/16)Σ_j ||π_l(S_j^+)v−v||².

Wäre ein Eigenwert gleich 1, würde sein Eigenvektor von allen
Generatoren und wegen Dichtheit von ganz G fixiert. Das widerspricht
der nichttrivialen Irreduzibilität. In jeder endlichdimensionalen
nichttrivialen Darstellung ist daher ||A_l||<1. Die Fourierkoeffizienten
der Schrittgesetze konvergieren gegen die Haar-Koeffizienten.
Peter-Weyl und gleichmäßige Approximation stetiger Funktionen ergeben

    Law(R_k) ⇒ μ für jede Anfangsverteilung.

Haar ist stationär (Rechtsinvarianz) und eindeutig (jede stationäre
Verteilung ist ihr eigener schwacher Grenzwert).
Dies ist KEINE Totalvariationskonvergenz aus einem festen Startpunkt:
nach endlich vielen Schritten ist das Gesetz endlich unterstützt und
hat gegenüber dem atomlosen Haar-Maß TV-Abstand 1 (sup_A-Konvention).
Ein globaler spektraler Gap über alle l wird hier nicht behauptet.

Auch zeitliche Mittelwerte stetiger Observablen konvergieren fast sicher:
für eine mittelwertfreie Darstellungsmatrixfunktion löst die Inverse von I−A_l auf der endlichdimensionalen Darstellung
(gegeben durch die konvergente Neumann-Reihe)
die Poisson-Gleichung g−Pg=f. Die Teleskopsumme von f(R_k)
zerfällt in einen beschränkten Randterm und eine Summe beschränkter
Martingalldifferenzen. Deren durch n geteilte Summe konvergiert fast
sicher gegen 0 (Martingal-SLLN, etwa über Σ E[D_k²]/k²<∞ und Kronecker).
Eine abzählbare dichte Menge von Matrixkoeffizienten und uniforme
Approximation erweitert dies auf stetige f. Keine Behauptung über
beliebige unstetige Observablen entlang jeder einzelnen Bahn.

## 5. Diffusionsgrenze und das kleine Drittel

X_j sei das linksinvariante Vektorfeld, dessen Fluss R→R exp(t[n_j]_×)
ist. E_a sind die entsprechenden Generatoren um die Koordinatenachsen
(so(3)-Normierung: Generator einer Rotation um Winkel t).
Aus Σ n_j n_jᵀ=4/3 I folgt auf glatten Funktionen

    Σ_j X_j² = (4/3) Σ_a E_a² = (4/3) Δ_G.

Die nichtkommutierenden Kreuzterme verschwinden durch ihre
Koeffizienten, nicht durch eine angenommene Kommutativität.
Mit P_α f(R)=∫f(RS)dν(S) liefert Taylor:

    P_α f = f + α²/16 Σ_j X_j² f + O(α⁴)
          = f + α²/12 Δ_G f + O(α⁴).

Der Rest ist gleichmäßig für f∈C⁴ auf der kompakten Gruppe, durch
α⁴/48 max_j||X_j⁴ f||∞ beschränkt (vier Paare, Gewicht 1/16).
Bei α→0, Δτ→0 und α²/(12Δτ)→κ≥0 folgt
P_α^floor(t/Δτ)→exp(tκΔ_G) auf stetigen Funktionen:
auf jeder Peter-Weyl-Darstellung folgt dies aus der endlichdimensionalen
Matrixexponentialgrenze, auf C(G) dann durch Dichtheit und
Kontraktivität. Bei κ>0 konvergiert die Wärmeverteilung gegen Haar.
Für die Dichte relativ zu μ gilt ∂τρ=κΔ_Gρ, sofern eine Dichte
vorliegt; bei atomarem Start im distributionellen Sinn.

Sphärische Harmonische vom Grad l zerfallen mit exp(−κl(l+1)τ).
Da das Tetraeder ein 2-Design ist, ist M3 rein Grad 3; M4−1/5
ist bei normiertem e rein Grad 4. V7 ist 5-Design, so dass
M6−1/7 rein Grad 6 ist (jeweils als Funktion der Beobachtungsrichtung).
Somit sind die Diffusionszerfallsfaktoren e^(-12κτ), e^(-20κτ),
e^(-42κτ). κ ist nicht aus SSZ abgeleitet; der feste Winkel aus §3
ist nicht der kleine Winkel des Diffusionsgrenzfalls.

## 6. NEU: exakte diskrete Eigenwerte für Grad 3 und 4

Die Diffusionsnäherung ist nicht notwendig, um die ersten anisotropen
Momente des diskreten Prozesses zu berechnen. Für c=cos α gilt:

    λ₃(c)=(8c³−6c+7)/9
    λ₄(c)=(40c³−30c+17)/27.

Beweis: Die tetraederinvarianten harmonischen Polynome vom Grad 3
und 4 bilden jeweils einen eindimensionalen Raum. In den V6-
Koordinaten erzwingen die geraden Vorzeichenwechsel und zyklischen
Permutationen beim Grad 3 die Form xyz, beim Grad 4 die Linearkombination
von Σx⁴ und Σx²y²; Harmonizität erzwingt dort eine lineare Relation.
Der Schrittoperator kommutiert mit der Tetraedergruppe, und Rotationen
erhalten Grad und Harmonizität. Er wirkt daher auf beiden Räumen skalar.

Werte den jeweiligen Eigenwert bei e=n₁ aus. Vor einem Schritt:
M3=2/9, M4=7/27. Bei der Rotation um n₁ bleiben alle Projektionen
unverändert. Bei einer Rotation um eine andere Achse lauten die
vier Projektionen nach Rodrigues

    u=(1+8c)/9, −1/3, v+d, v−d,
    v=(1−4c)/9, d²=16(1−c²)/27.

Das Vorzeichen von d vertauscht nur zwei Projektionen. Die rotierten
Momente m3,m4 ergeben sich durch Addition der vier Potenzen /4:
m3=(128c³−96c+22)/243,
m4=(512c³−384c+439)/2187.
Gewichte 5/8 für unverändert (Lazy + n₁) und 3/8 für andere
Achsen. Division durch M3 bzw. M4−1/5 nach Abzug des isotropen
Anteils ergibt die angegebenen Eigenwerte.

    1−λ₃ = (2/9)(1−c)(2c+1)²,
    1−λ₄ = (10/27)(1−c)(2c+1)².

Insbesondere für die Winkelwahl c=1/3:

    λ₃=143/243 ≈0.588477,
    λ₄=229/729 ≈0.314129.

Für eine beliebige Anfangsorientierung R₀ gelten daher exakt
E[M3(R_k)]=λ₃^k M3(R₀) und
E[M4(R_k)]−1/5=λ₄^k (M4(R₀)−1/5).
Die Formeln betreffen Ensemblemittel, nicht den momentanen Tetraeder
auf einer einzelnen Bahn. Bei c=−1/2 sind beide Faktoren 1.
Bei α→0 gilt λ₃=1−α²+O(α⁴), λ₄=1−5α²/3+O(α⁴);
das stimmt mit §5 überein. Für Grad 6 wird hier kein einzelner
diskreter Eigenwert behauptet.

## 7. Mikrostruktur bleibt in gemeinsamen Korrelationen erhalten

Für a=Rn_i, b=Rn_j, i≠j, gilt auf jeder Bahn a·b=−1/3.
Unter Haar und für normiertes e gilt mit d=n_i·n_j:

    E[(e·a)(e·b)] = d/3 = −1/9,
    E[(e·a)²(e·b)²] = (1+2d²)/15 = 11/135.

Herleitung: Rᵀe ist gleichverteilt auf S²; sein vierter Momententensor
ist (δ_ab δ_cd + δ_ac δ_bd + δ_ad δ_bc)/15, durch Rotationsinvarianz,
Symmetrie und vollständige Spur bestimmt. Kontraktion ergibt die
Formel. Für zwei unabhängige isotrope Richtungen wäre das gemischte
zweite Moment 0 und das gemischte vierte Moment 1/9. Damit ist die
gemeinsame Verteilung trotz isotroper Marginalen unterscheidbar.
Ein Messprotokoll und eine Kopplung an reale Observablen fehlen.

## 8. Verbindung zur kontinuierlichen Geometrie: Reichweite und Grenzen

Jeder einzelne Tetraeder besitzt schon exakt isotrope zweite
Momente; der Nullstrom-Energie-Impuls-Tensor in V6 ist daher
orientierungsunabhängig. Rotationsdiffusion fügt keine neue
Gravitationsquelle hinzu, solange keine Kopplung spezifiziert ist.
V8 erzeugt makroskopische räumliche Isotropie in einem Modell mit
vorgegebenem lokalen Übergangsgesetz. Eine Raumzeitmetrik, Boost-
Invarianz, kausale Dynamik, Erhaltungssätze und die Rückwirkung der
Orientierung auf die Materiefelder folgen hieraus nicht.

Nächste echte Verpflichtungen: Übergangsregel aus den vier SSZ-
Wellenphasen ableiten; Zeitparameter und κ begründen; gemeinsame
räumlich-zeitliche Korrelationen statt nur einer Punktverteilung
kontrollieren; einen kovarianten Kontinuumslimes mit einer physikalisch
begründeten Kopplung an die V1–V6-Energiefunktionale nachweisen.
Der goldene Schnitt beschreibt das endliche V7-Design, nicht den
Antrieb der V8-Dynamik. Auch das tatsächliche Verhalten am kritischen
Ladungsendpunkt ist offen.

## 9. Formale Implementierung und Literatur

`SSZRotationDynamics.lean` enthält algebraische Entwürfe der
Momenten-, Eigenwert-, Gap- und Korrelationsidentitäten sowie eine
Integrationsbrücke mit explizit vorausgesetzten Einzelintegralen.
Der Haar-Pushforward, Peter-Weyl-Schluss, Lie-Gruppen-Dichte,
Zeitmittel- und Diffusionskonvergenz sind analytische Beweiswege,
keine in Lean zertifizierten Resultate. Die algebraischen Tests
sind unabhängig von der fehlenden Lean-Toolchain reproduzierbar.

Standardhintergrund (keine Behauptung wissenschaftlicher Neuheit):
- Peter-Weyl, kompakte Gruppen und Kawada–Itô; vgl. *Random walks in
  compact groups*, https://ems.press/journals/dm/articles/8965359 .
- *A note on the Kawada–Itô theorem*, https://www.sciencedirect.com/science/article/abs/pii/S0167715221002236 .
- *The Heat Equation on Submanifolds in Lie Groups and Random Motions
  on Spheres*, https://doi.org/10.3390/math11081958 .

Quelle V7: SHA-256
befb84cc769d84a90153c17b10d9f0b93febc7740e70484b6593603ba3891e18.
