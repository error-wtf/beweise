# SSZ V5 – Kritische Konzentrationsenergie, endliche Maximalladung und Energieplateau

Stand: 09.12.2026. Fortsetzung von V4. Analytisches Beweisdossier, nicht
kernelverifiziert. Die acht ursprünglichen Hauptziele bleiben unverändert.
Alle Aussagen betreffen das konkrete quartische Vergleichsmodell in
natürlichen Einheiten; keine Behauptung über fundamentale SSZ, reale
Gravitationskollapse oder experimentelle Bestätigung.

## 1. Definitionen

Seien \(m_*^2=m^2-\lambda>0,\ b,G,\ell>0\), \(0<\lambda<m^2\),
\(P(u)=m_*^2u+(\lambda/b)\log(1+bu)\). Es gilt
\(m_*^2\le P'(u)\le m^2\) und \(m_*^2u\le P(u)\le m^2u\).
Auf dem unveränderten `QuarticDomain` setzen wir
\[
w=e^{y/2},\quad J=\int w^{-8}|f|^2,\quad T=\int|\nabla f|^2,\quad
V=\int w^{-4}P(|f|^2),\quad K=Q^2/(4J).
\]
\[
W=W_2+W_4={1\over8\pi G}\int
(4w^{-2}|\nabla w|^2+16\ell^2|\nabla w|^4),\quad E_Q=K+T+V+W.
\]
\(y\in L^6,\nabla y\in L^2\), gewichtetes quartisches Integral endlich,
\(f\in H^1\), \(0<J<\infty\), alle angegebenen Integrale endlich.
Schwache Kettenregeln werden über Lipschitz-Abschneidungen gerechtfertigt.
V4 liefert eine obere Feldschranke auf jedem W-Subniveau, da die
Herleitung nur W2 und W4 verwendet. Daher besitzt w-1 eine L6-Norm
und L2- sowie L4-Gradienten, und w einen stetigen Repräsentanten
(Morrey lokal/global für p=4). w kann in der erweiterten Feldklasse
an Nullstellen verschwinden, nicht jedoch auf einer Menge positiven
Maßes, da y endlich fast überall ist.

## 2. Punktkapazität

Definiere \(E_*=\inf W[w]\) über radial nicht fallende stetige
Profile \(0\le w\le1,\ w(0)=0,\ w(r)>0\) für r>0,
\(w(r)\to1\), \(y=2\log w\in L^6,\nabla y\in L^2,\nabla w\in L^4\).
Werte am Einzelpunkt sind für die schwachen Integrale unerheblich.
Die Nullstelle selbst wird **nicht** als regulärer Materiezustand
mit positiver Ladung zugelassen.

V4-Morrey mit \(C_-=3\sqrt3 G/\ell\) ergibt
\(1\le C_- W\) und folglich \(E_*\ge1/C_->0\).
Das V4-Profil mit w=(r/L)^(3/10) innen und w=1 außen zeigt
\(E_*\le27\sqrt5\ell/(125G)\).
Ein besseres explizites Profil ist in §8 angegeben.

Radiale Vergleichsbildung: zuerst y durch min(y,0) ersetzen
(reduziert W), dann den nichtnegativen Betrag -min(y,0)
symmetrisch fallend umordnen. Bezeichne das Ergebnis mit g#.
Es gilt \(w^\#=\exp(-g^\#/2)\) radial nicht fallend.
Die Umordnung von \(1-e^{-g/2}\) kommutiert mit dieser monotonen
Transformation (über Verteilungsfunktionen); Pólya–Szegő angewandt
auf g und auf \(1-e^{-g/2}\) reduziert W2 und W4 separat.
Hier wird ausdrücklich *nicht* angenommen, dass dieselbe Umordnung
die gesamte Materie-Potentialenergie reduziert.
\(w^\#\) besitzt einen stetigen Repräsentanten, ist positiv für r>0,
und tendiert wegen g# in L6 gegen 1. Falls w#(0)=0, ist es direkt
ein zulässiges Kapazitätsprofil.

## 3. Konzentrations-Recovery: e4(Q) ≤ E* für jedes Q>0

Sei w ein beliebiges Kapazitätsprofil und R>0. Ersetze den Kern
durch \(w(R)(r/R)^\alpha\) mit \(\alpha>1/4\). Die Kernenergie ist
\[
W_{\rm Kern}={2\alpha^2R\over G}
 +{8\ell^2\alpha^4\over G(4\alpha-1)}{w(R)^4\over R}.
\]
Gewichtetes Hölder liefert
\(w(R)^4/R\le27\int_0^R |w'|^4 r^2dr=o(1)\).
Damit kostet der Ersatz im Grenzfall R→0 beliebig wenig.

Wähle alpha=3/10, schneide den Kern bei r=epsilon R konstant ab
und setze \(f_\epsilon(x)=\epsilon^{-2/5}h(x/(R\epsilon))\)
mit normiertem V3-C1-Profil h. Bei festem R und w(R)>0 gilt
\[
I=R^3\epsilon^{11/5},\quad
J=w(R)^{-8}R^3\epsilon^{-1/5},
\quad K=O(\epsilon^{1/5}),\quad T=11R\epsilon^{1/5},
\quad V\le m^2 w(R)^{-4}R^3\epsilon.
\]
Jedes abgeschnittene Paar ist zulässig; die Feldenergie konvergiert
gegen die des ersetzten Profils. Erst epsilon→0, dann R→0,
dann Infimum über w. Somit e4(Q)≤E*. Keine Vertauschung der
Ladungsgrenze und des Profilinfimums erforderlich.

## 4. Quantitativer Kapazitätsabstand (zentrale neue analytische Verpflichtung)

Sei W<E*, Delta=E*-W>0. Verwende w# aus §2.
Für jeden r>0 ersetze den inneren Kern durch
\(w^\#(r)(s/r)^{1/3}\). Die neue Konfiguration ist ein
Kapazitätsprofil. Mit
\[
 A={2\over9G},\quad B={8\ell^2\over27G}
\]
folgt aus der Definition von E* und W[w#]≤W
\[
\Delta\le Ar+B\,w^\#(r)^4/r.
\]
Bei \(r_0=\Delta/(2A)\) folgt
\(w^\#(r)^4\ge\Delta r/(2B)\) für 0<r≤r0
und \(w^\#(r)^4\ge\Delta^2/(4AB)\) für r≥r0.

**Nicht-radiale Materie: exakte Zerlegung.**
Setze \(k=\Delta^2/(4AB)>0\),
\(S=\{x:w(x)^4<k\}\), \(h=w^{-8}\mathbf1_S\).
Falls k>1, ist W<E* unmöglich: die äußere Ungleichung und
w#→1 implizieren k≤1. Für k≤1 ist h eine nichtnegative
monotone Funktion des abgeschnittenen g (auf dem starken Bereich),
sodass seine fallende Umordnung \(h^\#=(w^\#)^{-8}
\mathbf1_{\{(w^\#)^4<k\}}\) ist. Bei k=1 sind die strikten
Schwellen zu beachten. Der starke radiale Bereich liegt in r<r0;
dort \(h^\#\le4B^2/(\Delta^2 r^2)\).
Hardy–Littlewood, Pólya–Szegő für |f| und Hardy in R³ geben
\[
 J_s=\int h|f|^2\le\int h^\#(|f|^\#)^2
 \le {16B^2\over\Delta^2}T.
\]
Die Anwendung von Hardy auf |f| ist wegen der schwachen
Kettenregel bzw. diamagnetischen Ungleichung zulässig.
Für den schwachen Bereich gilt direkt
\[
 J_w=\int_{S^c} w^{-8}|f|^2
 \le {4AB\over m_*^2\Delta^2} V,
\]
denn w^-4≤1/k und P≥m_*²|f|². Hier wird V der ursprünglichen
Konfiguration verwendet. Diese Trennung verhindert einen
unzulässigen Vergleich zweier unterschiedlich umgeordneter
Potentialintegrale.

Addition:
\[
\Delta^2J\le16B^2T+{4AB\over m_*^2}V.
\tag{HG}
\]
Die analytische Formalisierung von (HG) erfordert Umordnungs-,
Hardy- und schwache Kettenregeln; sie wird nicht als neues Axiom
eingeführt. Das Lean-Modul formalisiert die algebraischen Folgen
mit expliziten Hypothesen.

## 5. Endliches Plateau und kritische Maximalladung

Definiere
\[
\bar Q=\max(4B,2\sqrt{AB}/m_*)=
\max\left({32\ell^2\over27G},{8\ell\over9\sqrt3 Gm_*}\right).
\]
Aus (HG) und AM-GM folgt
\(K+T+V\ge Q\sqrt{(T+V)/J}\ge Q\Delta/\bar Q\).
Somit \(E_Q\ge W+(Q/\bar Q)(E_*-W)\) bei W<E*;
bei W≥E* gilt E_Q>E* wegen K>0. Für Q≥bar Q ist
\(e_4(Q)\ge E_*\), zusammen mit §3 also Gleichheit.

Für s>0 ist \(F(s)=e_4(\sqrt s)\) ein Infimum affiner Funktionen
mit strikt positiver Steigung \(1/(4J)\). F ist endlich, konkav
und nicht fallend, insbesondere stetig im Inneren.
V3-Bindung \(e_4(Q)<mQ\) für Q>0 und E*>0 schließen ein Plateau
bei kleinen Q aus. Definiere \(Q_*=\inf\{Q>0:e_4(Q)=E_*\}\).
Es gilt
\[
E_*/m<Q_*\le\bar Q,\qquad
 e_4(Q)<E_*\ (0<Q<Q_*),\quad e_4(Q)=E_*\ (Q\ge Q_*).
\]
Die strikte untere Schranke benutzt Stetigkeit und Bindung bei Q*.
Für Q>Q* wähle q∈[Q*,Q). Ein Minimierer bei Q würde bei q
wegen J endlich eine Energie strikt kleiner E* liefern.
Widerspruch. Bei Q=Q* ist die Existenz **offen**.

## 6. Existenz und Kompaktheit für jedes Q<Q*

Für jede minimierende Folge bei einem solchen Q liegt W≤E_b<E*
schließlich vor. Die V4-Obergrenze ist uniform. Angenommen,
ess inf w_n→0. Die radialen Vergleichsfelder aus §2 besitzen
uniforme L6-Normen von y# durch Sobolev und W2, uniforme
L4-Gradienten von w# durch W4. Morrey liefert uniformen
Hölder-Modul von w#; Arzelà–Ascoli diagonal eine lokal
uniform konvergente Teilfolge, deren Grenzfeld w(0)=0 hat.
Schwache L6-/Gradient-L2-Kompaktheit von y# und fast-überall
Konvergenz nach Rellich ergeben y=2log w fast überall;
insbesondere darf w nicht auf einer Menge positiven Maßes null
sein. Radiale Monotonie impliziert w(r)>0 für r>0 und w→1
wegen y in L6. Die Gradienten von w# konvergieren schwach in L4
nach Teilfolge und stimmen distributionell mit dem Gradienten
des uniformen Grenzwerts überein. Unterhalbstetigkeit der
beiden Gradientenenergien liefert W[w]≤E_b<E*, Widerspruch.

Folglich gelten beidseitige positive Feldschranken.
Für alle positiven Teilladungen q≤Q ist dieselbe Argumentation
anwendbar (e4 monoton, e4(q)<E*). Die V3-Kompaktheitskette
§§4–6 gilt unverändert mit diesen Feldschranken:
Skalierung/strikte Bindung, Nichtverschwindung, strikte
Subadditivität, gemeinsame Abschneidung, Normschluss, Morrey.
Sie liefert einen globalen Minimierer sowie starke kompakte
Teilfolgen bis auf gemeinsame Translation im Sinne der
ursprünglichen `QuarticCompactnessTarget`-Konvergenzen.
Die funktionalanalytischen Voraussetzungen dieser Kette
sind in V3 ausgearbeitet, jedoch nicht Lean-geprüft.

## 7. Konzentration oberhalb Q*: jede minimierende Folge

Bei festem Q>Q* und q∈[Q*,Q) gilt
\(0<(Q²-q²)/(4J_n)\le E_Q[f_n,y_n]-E_*\to0\).
Daher J_n→∞ und K_n→0.
Für festes a∈(0,1) ersetze f_n durch sqrt(a) f_n;
K steigt um (1/a-1)K_n, T sinkt um (1-a)T_n.
Die Potentialdifferenz erfüllt
\(P(u)-P(au)\ge(1-a)m_*²u\ge(1-a)(m_*²/m²)P(u)\).
Aus E_Q des verkleinerten Profils ≥ E* folgt
\((1-a)(T_n+(m_*²/m²)V_n)\le E_Q[f_n,y_n]-E_*+
(1/a-1)K_n\to0\).
Also K_n,T_n,V_n→0 und W_n→E*. Die V4-Obergrenze
für w impliziert aus V_n→0 auch I_n→0. Folglich f_n→0
in H1, während J_n→∞; insbesondere ess inf w_n→0.
Dies ist eine Variationsfolge, keine zeitabhängige Kollapssimulation.

Für jede Folge Q→∞ mit Minimierungsfehler δ_Q→0 gilt zusätzlich
\(Q²/(8J_Q)\le e_4(Q)-e_4(Q/\sqrt2)+δ_Q\to0\).
Bei existierenden stationären Minimierern liefert die
Amplitudenvariation \(K=T+\int w^{-4}|f|²P'(|f|²)\);
daraus folgt T+(m_*²/m²)V≤K. Das ist eine bedingte
stationäre Aussage; oberhalb Q* existieren keine globalen Minimierer.

## 8. Verbesserte obere Kapazitätsschranke

Wähle \(y=-1/2+(3/5)\log(r/L)\) für r≤L und
\(y=-L/(2r)\) für r>L. Stetig an L, schwache Gradienten ohne
Sprungdistribution, logarithmischer Kern und harmonischer
Ausläufer zulässig. Direkt:
\[
W_2={L\over2G}(9/25+1/4)={61L\over200G},
\quad
W_4={\ell^2\over2GL}
\left({81\over125e}+{1\over16}\int_0^1 e^{-t}t^4dt\right)
={\ell^2\over2GL}\left({3\over2}-{6829\over2000e}\right).
\]
Minimierung über L>0 ergibt
\[
 {1\over3\sqrt3}{\ell\over G}\le E_*\le
 \sqrt{{61\over100}({3\over2}-{6829\over2000e})}{\ell\over G}
 =0.3856995532189\ldots\,{\ell\over G}.
\]
Die zusätzliche numerische Familie im Kontrollskript ist nur
eine Testprofiloptimierung und liefert keine exakte Kapazität.

## 9. Stationäre Zweige und Bifurkation (offen)

Für reguläre stationäre kritische Punkte liefert die
ladungsfeste räumliche Dilatation
\(E(L)=K L^{-3}+(T+W_2)L+V L^3+W_4/L\).
Daraus folgen Virial \(-3K+T+3V+W_2-W_4=0\) und
\(E''(1)=12K+6V+2W_4>0\).
Dies schließt nur eine Instabilität entlang dieses einen Modus aus.
Es bleibt offen, ob metastabile Zweige, Falten, weitere stationäre
Lösungen oder ein regulärer Minimierer bei Q* existieren. Keine
Bifurkationssimulation oder Spektralzertifizierung wurde ausgeführt.

## 10. Formaler Status

`SSZQuarticPlateau.lean` enthält Beweisentwürfe für die algebraische
Kette und die direkte Einbettung des vorhandenen Energiefunktionals.
`FinitePlateauTarget` ist eine neue, noch offene Zielproposition;
sie ersetzt keines der acht alten Ziele. Die eigentliche
Kapazitätsdefinition und die analytischen Lemmata aus §§2–6 sind
noch vollständig in Lean zu implementieren. Keine Kernel- oder
Nanoda-Verifikation in dieser Umgebung. Der alte exakte
Acht-Ziele-Gate bleibt unverändert. Kein GitHub-Commit.
