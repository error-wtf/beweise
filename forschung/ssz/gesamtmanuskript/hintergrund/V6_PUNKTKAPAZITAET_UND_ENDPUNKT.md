# V6 – Punktkapazität, kritische Ladung und Endpunktkriterium

Stand 09.12.2026. Ergänzung von V3–V5, keine Änderung der acht
ursprünglichen Zielpropositionen. Alle Aussagen beziehen sich auf das
quartische SSZ-Vergleichsmodell; kein Nachweis fundamentaler SSZ.
Notation und zulässige Räume wie V5. Funktionalanalytische Ergebnisse
sind analytische Arbeitsbeweise, nicht unabhängig kernelverifiziert.

## CAP-001 – Existenz in der radialen erweiterten Kapazitätsklasse
w=e^(y/2), 0≤w≤1, w radial monoton nicht fallend, w(0)=0,
w(r)>0 für r>0, w(∞)=1. y=2 log w ∈ L6, ∇y∈L2, ∇w∈L4.
W=W2+W4=(1/G) Integral_0^∞ [2r²(w'/w)²+8ℓ²r²w'^4]dr.
E*=inf W. V5 liefert endliche Testprofile und E*>0.
Sei w_n eine minimierende Folge mit W≤B.
Gewichtetes Hölder liefert für 0≤a<b:
|w_n(b)-w_n(a)|⁴ ≤ (Integral_a^b r² |w_n'|⁴ dr)
                       (Integral_a^b r^(-2/3) dr)^3
≤ (GB/(8ℓ²)) 27 |b-a|,
also einen einheitlichen Hölder-Modul.
Cauchy–Schwarz im äußeren Bereich ergibt
|log w_n(R)|² ≤ GB/(2R).
Arzelà–Ascoli diagonal liefert lokal uniforme Konvergenz zu w.
Die Randbedingungen bleiben erhalten: w(0)=0, w(R)>0 für R>0,
w(∞)=1. Auch Monotonie und 0≤w≤1 bleiben erhalten.
Sobolev kontrolliert ||y_n||_6 durch ||∇y_n||_2.
Schwache Kompaktheit in L6 und L2 für y_n,∇y_n und lokale
gleichmäßige Konvergenz auf Annuli identifizieren y=2 log w
fast überall und seinen distributionellen Gradienten.
Schwache L4-Kompaktheit der ∇w_n liefert ebenfalls ∇w als
distributionellen Gradienten (lokale uniforme Konvergenz).
Unterhalbstetigkeit beider Normpotenzen gibt
W[w]≤liminf W[w_n]=E*. Der Grenzwert liegt in der Kapazitätsklasse,
daher W[w]=E*. Die Definition ist gegenüber V5 nicht auf reguläre
Materiezustände mit strikt positiver Uhrenrate erweitert worden;
das Nullzentrum gehört zur separaten Kapazitätsklasse.

## CAP-002 – Verschärfte Untergrenze
Für jedes R>0:
W4,in≥8ℓ² w(R)^4/(27GR) durch gewichtetes Hölder,
W2,out≥2R log²(w(R))/G durch Cauchy–Schwarz.
AM–GM ergibt W≥8ℓ w(R)^2 |log w(R)|/(3sqrt(3)G).
Wähle den durch Stetigkeit existierenden Radius mit w(R)=exp(-1/2).
Dann E*≥4ℓ/(3e sqrt(3)G).
Mit der expliziten V5-Testfunktion:
4/(3e sqrt(3)) ≤ E* G/ℓ ≤ sqrt[(61/100)(3/2-6829/(2000e))].
Die numerische V5-Testprofiloptimierung bleibt eine zusätzliche
Vergleichsrechnung und kein zertifizierter exakter Kapazitätswert.
Insbesondere verbessert sich Q*>E*/m entsprechend.

## CAP-003 – Virial und universelle Skalierung
w_a(r)=w(r/a) bleibt zulässig, W[w_a]=aW2+W4/a.
An einem Kapazitätsminimierer ist die Ableitung bei a=1 null,
also W2=W4=E*/2. Beide Terme sind positiv.
Die Substitution r=ℓs zeigt exakt E*(ℓ,G)=(ℓ/G) E*(1,1).
Der dimensionslose Kapazitätswert ist unabhängig von m, m*, b, Q.
Eindeutigkeit, genaue Asymptotik am Zentrum und numerisch
zertifizierte Bestimmung des Kapazitätsprofils bleiben offen.

## CRIT-001 – Exakte Supremumsdarstellung
Sei u=(f,y) in der unveränderten QuarticDomain,
J(u)>0 endlich, H(u)=T+V+W, E_Q=Q²/(4J)+H.
Setze S(u)=4J(u)(E*-H(u))_+.
Für s=Q²≥0 ist E_{sqrt(s)}(u)≥E* genau dann, wenn s≥S(u).
V5 liefert e_4(Q)≤E*, die Endlichkeit des Plateaus sowie
0<Q*<∞. Damit gilt
Q*²=sup_u S(u).
Beweis: Bei s≥sup S sind alle Energien ≥E* und das Infimum
ist E*; bei s<sup S existiert u mit S(u)>s, also E_Q(u)<E*.
Am Endpunkt s*=Q*²>0 wird das Supremum genau dann angenommen,
wenn E_Q*(u)=E*. Dies ist äquivalent zur Existenz eines
globalen Minimierers. Keine neue Modellannahme außer V5.

## CRIT-002 – Endpunktkriterium und Kompaktheitsbrücke
F(s)=e_4(sqrt(s)) ist endlich, konkav, nicht fallend.
Setze L=F'_-(s*)≥0. Die einseitige Ableitung ist endlich,
da s*>0 ein innerer Punkt des Definitionsbereichs ist.
F'_+(s*)=0. Für einen Endpunktminimierer u* liefert die affine
Testenergie F(t)≤E*+(t-s*)/(4J(u*)), t<s*.
Somit L≥1/(4J(u*))>0.

Umkehrung (unter der V3–V5-Kompaktheitskette):
Angenommen L>0. Wähle s_n↑s* und globale Minimierer u_n
bei q_n=sqrt(s_n), die nach V5 existieren. p_n=1/(4J_n)
ist Supergradient an s_n. Konkavität gibt p_n≥L.
K_n=s_n p_n≥s_n L, W_n≤F(s_n)-s_n L.
Damit limsup W_n≤E*-s*L<E*.
V5 §6 liefert aus dieser Feldenergie-Lücke eine uniforme positive
untere Schranke von w_n; V4 liefert die obere Schranke.
Da F(s_n) beschränkt ist, liefert der positive Ladungsterm
auch J_n≥c>0. Daher E_Q*(u_n)-E_qn(u_n)=(s*-s_n)/(4J_n)→0.
u_n ist eine minimierende Folge bei fester Ladung Q*.
Die strikte Subadditivität bei Q* folgt für jede echte Teilladung
q<Q* aus der V3-Dilatationsidentität
E_{αq}(u_α)=αE_q(u)-(α-α^(1/3))(T+W2)
                         -(α-α^(-1/3))W4,
α=Q*/q>1, zusammen mit Nichtverschwindung der Gradientenbeiträge
bei gebundenen Folgen. Damit e(Q*)/Q*<e(q)/q.
Nichtverschwindung, Abschneidung und Normschluss aus V3–V5
gelten mit dem uniformen Feldabstand auch am Endpunkt.
Ein regulärer Endpunktminimierer existiert somit.
Ergebnis (bedingt durch die analytische Kompaktheitskette):
Endpunktminimierer existiert genau dann, wenn L>0.

Zusatz: Die Supergradienten p_n konvergieren gegen L.
Denn für jedes t<s_n gilt p_n≤(F(s_n)-F(t))/(s_n-t);
zuerst n→∞, dann t↑s* ergibt limsup p_n≤L.
Ist L>0 und die obige starke Kompaktheit verfügbar, folgt für
einen Grenzminimierer p*=L. Zusammen mit der notwendigen
Bedingung gilt L=max_{u* Minimierer} 1/(4J(u*)).
Ist L=0, gilt J_n→∞ und K_n→0. Die Amplitudenvariation der
Minimierer liefert T_n+(m*²/m²)V_n≤K_n, damit T_n,V_n→0,
W_n→E*. Das ist eine Aussage über stationäre Variationsminimierer,
keine dynamische Kollapssimulation.
Welcher Übergangstyp tatsächlich eintritt, bleibt offen.

## Formale Arbeit
SSZCriticalEndpoint.lean enthält algebraische Beweise für Score,
Supremum als Zeugenprädikat, konkrete QuarticDomain-Äquivalenz,
Endpunktattainment, Sekantenabschätzung, Normschranke,
Kapazitätslücke und Skalierungsidentitäten. Die Ableitungsgrenze,
Kapazitätsexistenz, Umordnung und Kompaktheit selbst bleiben formal
zu implementieren; sie werden nicht als Axiome eingeschleust.
Das V5-Ziel FinitePlateauTarget bleibt offen. Der Endpunkt ist ein
weiteres Forschungsziel, keine neunte geschlossene Verpflichtung.
