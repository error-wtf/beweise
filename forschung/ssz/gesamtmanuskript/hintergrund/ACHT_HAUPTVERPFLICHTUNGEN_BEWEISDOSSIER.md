# SSZ — Abschlussdossier der acht analytischen Hauptverpflichtungen (V3)

**Stand:** 9. Dezember 2026 (Europe/Berlin).  
**Basis:** SSZ_Lean_Formalisierung_v2, `lean/SSZAnalyticTargets.lean`, Manuskript `SSZ_Forschungsmanuskript.tex`, Git-Basis `5a600f837ff03e4a869d453ad21ca9c61e200f57`.

**Status:** analytische Beweise im üblichen Sobolev-Rahmen; noch kein Lean-/Nanoda-Replay.
Die acht Zieldefinitionen aus V2 bleiben bytegenau unverändert. Dieses Dossier schließt
die mathematischen Argumente unter den dort gewählten Modellannahmen und isoliert
die noch zu implementierenden Bibliotheks- und Übersetzungslemmata. Es beansprucht
keine fundamentale Herleitung von SSZ, keine Begutachtung und keine Kernelzertifikate.
Alle Felder und Parameter entsprechen V2; die Beispiele betreffen Vergleichsmodelle.

## 0. Zielzuordnung und gemeinsamer Rahmen

| Ziel in SSZAnalyticTargets.lean | Beweisabschnitte |
|---|---|
| `FlatThresholdTarget` | 1, 2, 4, 5, 6, 7 |
| `FlatCompactnessTarget` | 1, 4, 5, 6 |
| `UnboundedGravityCollapseTarget` | 1, 3 |
| `CappedGravityExistenceTarget` | 1, 2, 4, 5, 6 |
| `CapCompactnessTarget` | 4–6 |
| `QuarticPositiveInfimumTarget` | 1, 8 |
| `QuarticSmallChargeTarget` | 1, 2, 4–6, 8 |
| `QuarticCompactnessTarget` | 4–6, 8 |

Schreibe \(G>0,\ell>0,b>0,m>0,0<\lambda<m^2\),
\(m_*=\sqrt{m^2-\lambda}\), \(a_G=(8\pi G)^{-1}\). Definiere

\[
P(u)=m_*^2u+(\lambda/b)\log(1+bu),\qquad
H(u)=m^2u-P(u).
\]

Das Symbol \(H\) bezeichnet hier den attraktiven Potentialanteil, nicht die
Gravitationskonstante. Es gilt für \(u\ge0\)

\[
0\le H(u)\le\min(\lambda u,\lambda b u^2/2),\quad
m_*^2u\le P(u)\le m^2u.
\]

Die Materie ist \(f\in H^1(\mathbb R^3;\mathbb C)\setminus\{0\}\).
Das Gravitationsfeld ist \(y\in\dot H^1:=\{y\in L^6:\nabla y\in L^2\}\)
mit Vakuumrandwert in diesem Sinn. Die schwachen Gradienten und Integrabilitäts-
voraussetzungen werden exakt wie in V2 verstanden. Unterschiede auf Nullmengen
spielen keine Rolle.

\[
I=\int|f|^2,\quad T=\int|\nabla f|^2,\quad
J=\int e^{-4y}|f|^2,\quad V_y=\int e^{-2y}P(|f|^2),
\]
\[
W_2=a_G\int|\nabla y|^2,\qquad
W_4=a_G\ell^2\int e^{2y}|\nabla y|^4.
\]

Die drei Funktionale sind
\(E^0_Q=Q^2/(4I)+T+\int P\),
\(E^g_Q=Q^2/(4J)+T+V_y+W_2\),
\(E^4_Q=E^g_Q+W_4\).
Das Cap-Modell ist \(E^g\) mit \(-A\le y\le0\) a.e. und \(A>0\).

Wir verwenden die üblichen analytischen Sätze in drei Dimensionen:
Sobolev \(\|u\|_6^2\le C_S\|\nabla u\|_2^2\),
lokale Rellich-Kompaktheit \(H^1(B)\hookrightarrow L^p(B)\), \(p<6\),
schwache Teilfolgenkompaktheit beschränkter Folgen in \(L^p\), \(1<p<\infty\),
schwache Unterhalbstetigkeit und uniforme Konvexität von \(L^p\).
Sie gelten komponentenweise für komplexe Felder. Für die formal definierte
Koordinatenraum-Messstruktur muss die Identifikation mit der üblichen
euklidischen schwachen Ableitung und dem Produkt-Lebesgue-Maß in Lean hergestellt
werden. Diese Standardsätze sind keine neuen SSZ-Postulate.

## 1. Explizite Testprofile, Zulässigkeit und Dilatation

Sei \(r=|x|\) und

\[
h_0(x)=(1-r^2)_+^2,\qquad
\zeta(x)=\begin{cases}
1&r\le1,\\
1-3(r-1)^2+2(r-1)^3&1<r<2,\\
0&r\ge2.
\end{cases}
\]

Beide Funktionen sind kompakt getragen und \(C^1\), auch an den Übergängen:
die Werte und die erste Ableitung stimmen dort überein. Am Ursprung ist
\(h_0\) ein Polynom der Koordinaten und \(\zeta\) konstant. Damit sind die
klassischen Ableitungen zugleich schwache Ableitungen. Für jedes glatte
kompakte Testfeld folgt die schwache Gradientenidentität durch eindimensionale
partielle Integration in der betreffenden Koordinate und Fubini.
Ihre Funktionen und Gradienten sind in allen benötigten endlichen \(L^p\)-Räumen.

Radiale Integration ergibt exakt

\[
I_0=\int h_0^2=\frac{512\pi}{3465},\quad
T_0=\int|\nabla h_0|^2=\frac{512\pi}{315},\quad
h=h_0/\sqrt{I_0},\quad \|h\|_2^2=1,\quad \|\nabla h\|_2^2=11,
\]
\[
Z_2=\int|\nabla\zeta|^2=\frac{384\pi}{35},\qquad
Z_4=\int|\nabla\zeta|^4=\frac{1440\pi}{77}.
\]

Die Integrale sind durch Ausmultiplizieren der Polynome und
\(\int_0^1 r^j\,dr=1/(j+1)\) nachprüfbar. Die beigefügte Kontrollrechnung
berechnet sie unabhängig symbolisch. \(h\) mit Imaginärteil null, \(y=0\)
ist in allen drei nichtleeren Domänen (und jedem positiven Cap) zulässig.
Die Potentialintegrale sind endlich, da \(0\le P(|f|^2)\le m^2|f|^2\).

Für \(L>0\) schreibe \(f_L(x)=f(x/L)\), \(y_L(x)=y(x/L)\).
Die schwache Ableitung ist \(L^{-1}(\partial_i f)(x/L)\), entsprechend für
\(y\): im Testintegral substituiere \(x=Lz\), benutze die Kettenregel für
die glatte Testfunktion \(z\mapsto\varphi(Lz)\) und die ursprüngliche
schwache Ableitung. Der Jacobi-Faktor ist \(L^3\). Somit

\[
I_L=L^3 I,\quad J_L=L^3J,\quad T_L=LT,\quad V_L=L^3 V,\quad
(W_2)_L=L W_2,\quad (W_4)_L=L^{-1}W_4.
\]

Alle Domänen bleiben erhalten, einschließlich der a.e.-Cap-Bedingung.
Für \(L=\alpha^{1/3}\) und \(Q_L=\alpha Q\) ergibt sich daher exakt

\[
E_{\alpha Q}[f_L,y_L]=\alpha E_Q[f,y]
-(\alpha-\alpha^{1/3})(T+W_2)
-(\alpha-\alpha^{-1/3})W_4.
\tag{S}
\]

Nicht vorhandene Feldenergien werden im flachen bzw. Cap-Modell weggelassen.
Diese Identität ist eine physikalisch definierte Dilatation, keine
nachträgliche Skalierung eines frei gewählten Infimums.

## 2. Strikte Bindung: explizite Profile statt Gauß-Ansatz

### 2.1 Freie Schwelle und große Ladung im flachen Modell

Mit \(f_R=\sqrt{Q/(2m)}R^{-3/2}h(x/R)\) gilt \(I=Q/(2m)\) und
\(T=11Q/(2mR^2)\). Daher \(E^0_Q\le mQ+11Q/(2mR^2)\).
Aus \(P\ge m_*^2u\) und der quadratischen Ladungsabschätzung folgt

\[
m_*Q\le e_0(Q)\le mQ.
\]

Sei \(a>0\) eine feste Amplitude und
\(p_a=a^{-2}\int P(a^2 h^2)\). Dominierte Konvergenz zeigt
\(p_a\to m_*^2\) für \(a\to\infty\), da \(P(a^2h^2)/a^2\le m^2h^2\).
Für festes \(a\) mit \(\omega_a=\sqrt{p_a}<m\) wähle
\(R^3=Q/(2\omega_a a^2)\), \(f=a h(x/R)\). Dann

\[
E^0_Q[f]/Q=\omega_a+11/(2\omega_a R^2).
\]

Es folgt Bindung für hinreichend große Ladung. Zuerst \(Q\to\infty\) bei
festem \(a\), dann \(a\to\infty\), ergibt \(e_0(Q)/Q\to m_*\).

### 2.2 Gravitative Bindung für jede positive Ladung

Benutze dasselbe verdünnte \(f_R\) mit \(I=Q/(2m)\) und
\(y_R=-(\delta/R)\zeta(x/R)\). Auf dem Materieträger ist \(y_R=-\delta/R\).
Damit, für \(t=\delta/R\),

\[
K=\frac{mQ}{2}e^{-4t},\quad V_y\le\frac{mQ}{2}e^{2t},\quad
T=\frac{11Q}{2mR^2},\quad W_2=a_G Z_2\delta^2/R,
\quad W_4\le a_G\ell^2 Z_4\delta^4/R^5.
\]

Setze \(\delta=mQ/(2a_G Z_2)=35GmQ/96\).
Dann ist der lineare \(R^{-1}\)-Koeffizient exakt

\[
-mQ\delta+a_GZ_2\delta^2=-mQ\delta/2=-35Gm^2Q^2/192<0.
\]

Für \(0\le t\le1\) geben Taylor mit Lagrange-Rest
\(e^{-4t}\le1-4t+8t^2\), \(e^{2t}\le1+2t+2e^2t^2\).
Also für \(R\ge\max(1,\delta)\)

\[
E^4_Q\le mQ-\frac{mQ\delta}{2R}+\frac{B}{R^2},\qquad
B=mQ(4+e^2)\delta^2+\frac{11Q}{2m}+a_G\ell^2 Z_4\delta^4.
\]

Ein beliebiges \(R>\max(1,\delta,2B/(mQ\delta))\) ist ein striktes
Bindungszertifikat. Für das Cap-Modell lasse \(W_4\) weg und fordere
zusätzlich \(R\ge\delta/A\). Damit ist die Existenz einer zulässigen
Testfunktion mit Energie kleiner als \(mQ\) für jedes \(Q>0\)
analytisch gezeigt, auch im quartischen Modell außerhalb des späteren
Kompaktheitsbereichs. Das ist keine Aussage über Minimierer bei großen Q.

## 3. UnboundedGravityCollapseTarget: vollständige Nullenergiefolge

Wähle für \(A>0\) den Radius \(R=e^{-A}\),
\(f_A=\sqrt{Q/(2m)}h(x/R)\) und \(y_A=-A\zeta(x/R)\).
Die Funktionen sind nach Abschnitt 1 zulässig. Explizit:

\[
I_A=\frac Q{2m}e^{-3A},\quad J_A=\frac Q{2m}e^{A},\quad
K_A=\frac{mQ}{2}e^{-A},\quad V_A\le\frac{mQ}{2}e^{-A},
\]
\[
T_A=\frac{11Q}{2m}e^{-A},\quad W_{2,A}=a_G Z_2 A^2e^{-A}.
\]

Folglich

\[
0<E^g_Q[f_A,y_A]\le
\left(mQ+\frac{11Q}{2m}+a_GZ_2A^2\right)e^{-A}\longrightarrow0.
\]

Die untere strikte Ungleichung gilt für *jedes* zulässige Paar, da
\(Q>0\), \(0<J<\infty\) und alle übrigen Terme nichtnegativ sind.
Damit ist 0 das Infimum und wird nicht erreicht. Die Folge mit \(A=n+1\)
liefert unmittelbar den in V2 verlangten InfimumWitness.
Dies beweist keine zeitabhängige Kollapsdynamik.

## 4. Infima, Koerzivität, Stetigkeit und strikte Subadditivität

Für ein gleichmäßig beschränktes Feld mit \(d\le e^y\le D\),
\(0<d\le D<\infty\), gilt

\[
V_y\ge m_*^2 d^2 J,\qquad
E_Q\ge Q^2/(4J)+m_*^2d^2J+T+W_2+W_4.
\tag{K}
\]

Im flachen Modell gilt \(J=I,d=D=1\). Im Cap-Modell \(d=e^{-A},D=1\).
Für das quartische Modell wird diese beidseitige Schranke in §8 für
hinreichend gute minimierende Folgen hergeleitet, nicht vorausgesetzt.
Damit existieren positive endliche Infima in den jeweiligen Bereichen,
und auf Folgen mit beschränkter Energie und Ladung in einem kompakten
Teilintervall von \((0,\infty)\) sind \(J,I\) von null und unendlich
getrennt, \(T,W_2,W_4\) beschränkt. Für \(I\) benutze
\(D^{-4}I\le J\le d^{-4}I\).

Stetigkeit (sogar lokal Lipschitz) von \(e(Q)\) folgt, indem man
approximierende Minimierer für \(Q\) bei \(Q'\) einsetzt und umgekehrt:
nur der Term \((Q'^2-Q^2)/(4J)\) ändert sich, mit gleichmäßig positivem
unterem \(J\). Für die quartische Stetigkeit beschränken wir die
Ladungen auf das offene kleine-Ladungs-Intervall aus §8.

Es gilt außerdem bei beschränktem \(y\)

\[
|J-I|+|V_y-\int P(|f|^2)|
\le C\int |y||f|^2\le C\|y\|_6\|f\|_{12/5}^2.
\tag{D}
\]

Denn die Exponentialfunktionen sind auf dem festen Werteintervall
Lipschitz und \(P\le m^2u\). Die Sobolev-Ungleichung kontrolliert
\(\|y\|_6\) durch \(\|\nabla y\|_2\). Gagliardo–Nirenberg liefert
\(\int H(|f|^2)\le C\sqrt I\,T^{3/2}\).

Angenommen \(e(Q)<mQ\) und eine minimierende Folge besäße
\(T+W_2\to0\) (im flachen Fall \(W_2=0\)). Dann verschwinden sowohl
der attraktive Term als auch die Differenzen (D). Wegen der Kontrolle
von \(J,I\) folgt aus der AM-GM-Abschätzung für \(Q^2/(4I)+m^2 I\)
der Widerspruch \(e(Q)\ge mQ\). Der nichtnegative quartische Term
kann den Widerspruch nicht verhindern. Also

\[
\liminf_{\text{minimierende Folge}} (T+W_2)>0.
\tag{N}
\]

Genauer: Für jedes feste gebundene Q existieren \(\eta,\epsilon>0\),
sodass \(E_Q\le e(Q)+\epsilon\) stets \(T+W_2\ge\eta\) impliziert.
Andernfalls erhielte man durch Wahl \(\epsilon=1/n\) die widerlegte Folge.

Aus (S) folgt \(e(\alpha Q)\le\alpha e(Q)\); bei gebundenem Ausgangs-Q
gilt sogar \(e(\alpha Q)<\alpha e(Q)\) wegen (N). Im quartischen
Modell wird diese strikte Aussage nur bei Ausgangs-Q im kleinen
Ladungsbereich verwendet. Für gebundenes Gesamt-Q und jede Aufteilung
\(Q=Q_1+Q_2\), \(Q_i>0\), ergibt sich

\[
e(Q)/Q<e(Q_i)/Q_i,\qquad e(Q)<e(Q_1)+e(Q_2).
\tag{B}
\]

Wenn die Teilladung ungebunden ist, ist ihr Quotient \(m\); andernfalls
folgt die Ungleichung aus strikter Skalierung. Im Cap- und quartischen
Modell sind alle relevanten Teilladungen bereits durch §2.2 gebunden.

## 5. Gemeinsames Kompaktheitslemma: Nichtverschwindung und Aufspaltung

Wir beweisen jetzt die für `FlatCompactnessTarget`,
`CapCompactnessTarget` und `QuarticCompactnessTarget` benötigte Aussage
über *jede* minimierende Folge, nicht nur über radial gewählte Profile.

### 5.1 Ausschluss von Vanishing

Für eine beschränkte H¹-Folge mit
\(\sup_a\int_{B_2(a)}|f_n|^2\to0\) erhält man auf einer Überdeckung mit
Einheitswürfeln und leicht vergrößerten Würfeln beschränkter Überlappung
durch lokale Sobolev-Interpolation

\[
\int |f_n|^{10/3}\le
C\left(\sup_a\int_{B_2(a)} |f_n|^2\right)^{2/3}\|f_n\|_{H^1}^2
\longrightarrow0.
\]

Hier kann die Würfelgröße nötigenfalls kleiner gewählt werden, sodass
die vergrößerten Würfel in Kugeln vom Radius 2 liegen. Interpolation
mit den beschränkten L²- und L⁶-Normen gibt insbesondere
\(\|f_n\|_4,\|f_n\|_{12/5}\to0\).
Dann verschwindet \(\int H\) und (D) geht gegen null, im gravitativen
Fall wegen gleichmäßig beschränkter \(\|y_n\|_6\). Die Energie wäre
mindestens \(mQ\), im Widerspruch zur Bindung. Folglich existieren
gemeinsame Translationen und eine Teilfolge mit nichttrivialer lokaler
Materiemasse.

Nach Translation und schwacher Teilfolgenkompaktheit seien
\(f_n\rightharpoonup f\) in H¹ und \(y_n\rightharpoonup y\) in \(\dot H^1\).
Rellich und Diagonalauswahl liefern lokal starke L²-Konvergenz und
Konvergenz a.e.; die lokale Masse erzwingt \(f\ne0\).
Im Cap- und quartischen Fall bleiben die Feldschranken erhalten.
Lokale L⁶-Konvergenz von \(y_n\) folgt dort aus lokaler L²-Konvergenz
und der uniformen L∞-Schranke. Im quartischen Fall besitzt
\(\nabla y_n\) außerdem eine beschränkte L⁴-Norm.

### 5.2 Eine gemeinsame Abschneidung statt einer unbewiesenen L⁴-Aufspaltung

Wähle diagonal \(S_n\to\infty\) so langsam, dass auf \(B_{S_n}\)
die L²-Fehler der Materie und L⁶-Fehler des Feldes gegen null gehen.
Im flachen Modell wird der Feldfehler weggelassen. Unter einer gegen
unendlich wachsenden Anzahl dyadischer Ringe \(R<|x|<2R\) zwischen
\(\sqrt{S_n}\) und \(S_n/2\) wähle einen Ring \(A_n\), auf dem die Summe
der Integrale von \(|\nabla f_n|^2,|\nabla y_n|^2,|\nabla y_n|^4\)
(je nach Modell) gegen null geht. Dies folgt aus der globalen
Beschränktheit und dem Schubfachprinzip. Der Innenradius \(R_n\to\infty\).
Wegen der Diagonalauswahl und der integrierbaren Ausläufer von \(f,y\)
gilt auch \(\int_{A_n}|f_n|^2+\int_{A_n}|y_n|^6\to0\).

Sei \(\eta_n(x)=\zeta(x/R_n)\) aus §1. Definiere innere und äußere Profile

\[
(f_n^i,y_n^i)=(\eta_n f_n,\eta_n y_n),\qquad
(f_n^o,y_n^o)=((1-\eta_n) f_n,(1-\eta_n)y_n).
\]

Sie sind schwach differenzierbar durch die Produktregel; die Cap-
Bedingung bleibt erhalten und die quartischen Integrale sind endlich.
Außerhalb des Übergangsrings addieren sich die lokalen Integranden exakt.
Im Ring gehen alle zusätzlichen Gradientenfehler gegen null, denn

\[
R_n^{-2}\int_{A_n}|f_n|^2\to0,\quad
R_n^{-2}\int_{A_n}|y_n|^2
\le C(\int_{A_n}|y_n|^6)^{1/3}\to0,
\]
\[
R_n^{-4}\int_{A_n}|y_n|^4
\le C R_n^{-3}\|y_n\|_6^4\to0.
\]

Die letzte Zeile ist nur im quartischen Modell erforderlich.
Die Ungleichungen \(|a+b|^p\le2^{p-1}(|a|^p+|b|^p)\) und die
beschränkten Exponentialgewichte kontrollieren sämtliche Restintegrale.
Die gewichteten Norm- und Potentialintegrale im Ring gehen gegen null,
da \(P(u)\le m^2u\) und die Materiemasse dort verschwindet.
Somit gilt für die vollständige Summe der lokalen Energieterme \(L\)
und die Ladungsnorm \(J\)

\[
L_n=L_n^i+L_n^o+o(1),\qquad J_n=J_n^i+J_n^o+o(1).
\tag{Split}
\]

Weiter gilt \(J_n^i\to J[f,y]>0\). Beweis: Die inneren Materieprofile
konvergieren global stark in L² gegen f (Diagonalauswahl und f-Ausläufer);
das innere Feld konvergiert a.e. gegen y mit beschränkten Gewichten.
Die Differenz der Normquadrate ist L¹-klein durch Cauchy–Schwarz;
der verbleibende feste f-Term konvergiert durch dominierte Konvergenz.
Für die Potentiale gilt analog
\(|P(|a|^2)-P(|b|^2)|\le m^2(|a|+|b|)|a-b|\),
da \(0<P'(u)\le m^2\).

### 5.3 Exakte Ladungsaufteilung und Ausschluss von Dichotomy

Nach Teilfolge existiert \(J_\infty=\lim J_n>0\).
Setze \(q_n=QJ_n^i/(J_n^i+J_n^o)\), \(r_n=Q-q_n\).
Falls \(\lim J_n^o>0\), sind für große n beide Profile nichttrivial,
\(q_n\to q\in(0,Q)\), \(r_n\to Q-q\).
Der kinetische Ladungsterm spaltet sich aufgrund der exakten Identität

\[
Q^2/[4(J_n^i+J_n^o)]=q_n^2/(4J_n^i)+r_n^2/(4J_n^o).
\]

Der Unterschied zum ursprünglichen Nenner ist o(1), da (Split) und
die positiven unteren Normschranken gelten. Die Stetigkeit aus §4 liefert

\[
e(Q)\ge e(q)+e(Q-q),
\]

im Widerspruch zu (B). Also \(J_n^o\to0\). Da die Gewichte gleichmäßig
von null getrennt sind, verschwindet auch die äußere L²-Masse. Der
innere Anteil konvergiert bereits stark, also \(f_n\to f\) in L².
Keine Nullprofil-Energie wurde durch Division durch 0 definiert:
die Aufspaltungsrechnung wird nur bei positivem Restgrenzwert benutzt.

## 6. Minimierer und starke Gradientenkompaktheit

Nach §5 konvergieren \(J_n,V_n\) vollständig, wie in §5.2 gezeigt.
Die quadratischen Gradientenenergien sind schwach unterhalbstetig.
Im quartischen Modell setze \(v_n=e^{y_n/2}-1\), \(v=e^{y/2}-1\).
Es gilt

\[
W_4[y_n]=16a_G\ell^2\|\nabla v_n\|_4^4.
\]

Die schwache Kettenregel ist zulässig, da die Exponentialfunktion auf dem
gemeinsamen Werteintervall durch eine global Lipschitz-stetige Funktion
fortgesetzt werden kann. Die transformierten Profile konvergieren
lokal in L² und a.e.; ihre L⁴-Gradienten sind beschränkt. Jeder schwache
Gradientengrenzwert ist daher der distributionelle Gradient von v.
Somit gilt schwache Unterhalbstetigkeit auch für W₄.

Die zulässige Grenzkonfiguration besitzt folglich Energie höchstens
e(Q) und ist ein Minimierer. Wegen der Konvergenz von \(J,V\) konvergiert
die Summe der nichtnegativen Gradientenenergien zum Grenzwert; wegen
separater schwacher Unterhalbstetigkeit konvergiert jede einzelne Norm.
Uniforme Konvexität der jeweiligen L²- bzw. L⁴-Räume ergibt starke
Konvergenz von \(\nabla f,\nabla y,\nabla v\).
Für die ungewichteten quartischen Gradienten gilt

\[
\nabla y_n-\nabla y
=2e^{-y_n/2}(\nabla v_n-\nabla v)
+2(e^{-y_n/2}-e^{-y/2})\nabla v.
\]

Der erste Term verschwindet in L⁴ durch uniforme Feldschranke, der
zweite durch dominierte Konvergenz. Die explizite Interpolationsungleichung
in §8 auf \(y_n-y\) zeigt zuletzt essentielle uniforme Konvergenz
des Segmentfeldes. Damit sind exakt die drei in V2 definierten
Distanzintegrale und `FieldUniformConvergence` kontrolliert.

Die verwendeten Teilfolgen lassen sich durch streng monotone
Indexfunktionen ausdrücken. Alle Translationen sind gemeinsame
Translationen der jeweiligen Materie- und Feldprofile.

## 7. FlatThresholdTarget einschließlich kritischem Minimierer

### 7.1 Positive und endliche Schwelle

Die Integralidentität
\(H(u)=\lambda u\int_0^1 but/(1+but)\,dt\) und
\(z/(1+z)\le (2^{2/3}/3)z^{2/3}\) (Maximum von \(z^{1/3}/(1+z)\)
bei z=1/2) liefern

\[
H(u)\le C_H u^{5/3},\qquad C_H=2^{2/3}\lambda b^{2/3}/5.
\]

Sobolev-Interpolation gibt
\(\int|f|^{10/3}\le C_S I^{2/3} T\).
Wenn \(E^0_Q[f]<mQ\), dann \(I<mQ/m_*^2\), und

\[
E^0_Q[f]\ge Q^2/(4I)+m^2 I+(1-C_H C_S I^{2/3})T.
\]

Für \(Q\le q_{\rm low}:=(m_*^2/m)(C_H C_S)^{-3/2}\) ist die letzte
Klammer nichtnegativ, im Widerspruch zu Bindung.
Die Bindungsmenge \(\{Q>0:e_0(Q)<mQ\}\) ist also von null getrennt,
durch §2.1 nichtleer und nach §4 nach oben abgeschlossen im Sinn
„mit q enthält sie jedes Q≥q“. Stetigkeit macht sie relativ offen.
Ihre Infimumsschwelle \(Q_c\in[q_{\rm low},\infty)\) ist endlich und
die Bindungsmenge ist genau \((Q_c,\infty)\).

Unterhalb Qc kann ein Minimierer mit Energie mQ nicht existieren:
für ein nichttriviales H¹-Profil ist \(T>0\), denn eine konstante
L²-Funktion auf ganz R³ muss null sein. Wähle eine räumliche Dilatation
mit \(\alpha>1\), aber \(\alpha Q<Q_c\). (S) erzeugt strikte Bindung,
Widerspruch. Oberhalb Qc liefert §5–6 die Minimierer.

### 7.2 Nichttrivialer Grenzzustand am Übergang

Wähle \(Q_n>Q_c\), \(Q_n\downarrow Q_c\), mit Minimierern \(f_n\).
Die Schranken aus §4 gelten gleichmäßig. Aus \(E_{Q_n}^0<mQ_n\) folgt
\(0<T_n<\int H\le C\sqrt{I_n}T_n^{3/2}\), also
\(T_n>1/(C^2 I_n)\). Daher bleiben \(T_n\) und \(\int H\) von null
getrennt. Vanishing ist nach §5.1 ausgeschlossen, obwohl am
Grenzpunkt selbst keine strikte Bindung mehr vorliegt. Nach Translation
sei \(f_n\rightharpoonup f\ne0\) und \(I_n\to I_\infty>0\).

Setze \(w_n=f_n-f,\ q=Q_c\|f\|_2^2/I_\infty\in(0,Q_c]\).
Quadratische Normen spalten sich durch schwache Konvergenz.
Für \(F(z)=P(|z|^2)\) auf R² gilt eine global beschränkte Hesse-Matrix:
\(P'\) und \(uP''\) sind beschränkt. Daher
\(|F(a+b)-F(a)-F(b)|\le C|a||b|\) durch zweimalige Integration der
Hesse-Matrix. \(\int |f||w_n|\to0\) durch lokales Rellich und die
L²-Ausläufer von f. Somit spaltet sich auch die Potentialenergie.

Wenn \(q<Q_c\), bleiben beide L²-Anteile positiv und die proportionalen
Teilladungen konvergieren gegen q und \(Q_c-q\). Die schwache
Unterhalbstetigkeit bzw. die exakte Aufspaltung ergeben

\[
mQ_c=e_0(Q_c)\ge E_q^0[f]+e_0(Q_c-q)
=E_q^0[f]+m(Q_c-q).
\]

Also \(E_q^0[f]=mq\), da \(e_0(q)=mq\). Das wäre ein Minimierer
unterhalb Qc, den §7.1 ausgeschlossen hat. Folglich \(q=Q_c\).
Die gesamte L²-Masse bleibt erhalten, und §6 liefert einen Minimierer
bei Qc. Damit sind alle fünf Klauseln von `FlatThresholdTarget`
erfüllt. Kompaktheit *aller* minimierenden Folgen bei Qc wird nicht
behauptet: die verdünnten Profile aus §2.1 sind ebenfalls minimierend
und besitzen keinen stark konvergenten verschobenen nichttrivialen
Grenzzustand.

## 8. Explizite Morrey-Schranke und quartischer Abschluss

### 8.1 Direkte Interpolationsungleichung mit ausgerechneter Konstante

Für \(v\in C_c^\infty(\mathbb R^3)\) liefert die Integration entlang
der radialen Strahlen aus x, gemittelt über die Einheitskugel,
die Identität
\(v(x)=-(4\pi)^{-1}\int \nabla v(z)\cdot(z-x)/|z-x|^3\,dz\).
Teile das Integral bei Radius R. Hölder mit Exponenten 4,4/3
im Inneren und 2,2 im Äußeren liefert

\[
|v(x)|\le A_0 R^{1/4}\|\nabla v\|_4+
 B_0 R^{-1/2}\|\nabla v\|_2,
\quad A_0=(12\pi)^{3/4}/(4\pi),\quad B_0=(4\pi)^{-1/2}.
\]

Denn die beiden Kernelintegrale sind
\(\int_{|z-x|<R}|z-x|^{-8/3}=12\pi R^{1/3}\) und
\(\int_{|z-x|>R}|z-x|^{-4}=4\pi/R\).
Setze die beiden Terme gleich, also
\(R^{3/4}=B_0\|\nabla v\|_2/(A_0\|\nabla v\|_4)\) bei positiven Normen.
Die Nullfälle sind wegen \(v\in L^6\) trivial. Daraus folgt

\[
\boxed{\|v\|_\infty^3\le (6\sqrt3/\pi)
 \|\nabla v\|_2\|\nabla v\|_4^2.}
\tag{M}
\]

Dies ist eine explizite, nicht notwendigerweise optimale Konstante.
Erweiterung auf \(v\in L^6,\nabla v\in L^2\cap L^4\):
zuerst räumlich abschneiden; die Gradientenfehler in L² und L⁴
verschwinden durch dieselben Hölder-Abschätzungen wie §5.2, mit
\(\int_{A_R}|v|^6\to0\) und \(R^{-3}\|v\|_6^4\to0\).
Dann mollifizieren. Die approximierenden glatten kompakten Funktionen
konvergieren in L⁶ und in beiden Gradientennormen. (M) auf Differenzen
macht sie gleichmäßig Cauchy; das gleichmäßige Limit stimmt a.e. mit
v überein. Damit ist (M) im erforderlichen Raum bewiesen.

### 8.2 Positiver Infimumswert bei beliebiger Ladung

Für \(u=(1-e^{y/2})_+\) gilt \(|u|\le |y|/2\) und daher \(u\in L^6\).
Der schwache Gradient ist auf y<0 gleich \(-e^{y/2}\nabla y/2\),
sonst null a.e. Also

\[
\|\nabla u\|_2\le \tfrac12\sqrt{W_2/a_G},\qquad
\|\nabla u\|_4^2\le \tfrac14\sqrt{W_4/(a_G\ell^2)}.
\]

Aus (M), \(2\sqrt{W_2W_4}\le W_2+W_4\le E\) und
\(a_G^{-1}=8\pi G\) folgt die konkrete V2-MorreyCubeBound

\[
\boxed{\|u\|_\infty^3\le C_- E,\qquad C_-=\frac{3\sqrt3 G}{\ell}.}
\]

Bei \(E\le 1/(8C_-)\) folgt \(u\le1/2\), somit \(e^y\ge1/4\).
(K) benötigt für die untere Energiegrenze keine obere Feldschranke;
damit \(E\ge m_*Q/4\). Bei größeren Energien gilt bereits
\(E\ge1/(8C_-)\). Zusammen:

\[
\boxed{e_4(Q)\ge \min(\ell/(24\sqrt3 G),\,m_*Q/4)>0.}
\]

§1 liefert Nichtleere, §2.1 mit Vakuumprofil die endliche obere
Schranke \(e_4(Q)\le mQ\); reelle Vollständigkeit liefert
den in `QuarticPositiveInfimumTarget` verlangten Zeugen.
Ein schärferer impliziter Bound ergibt sich für \(C_-E<1\):
\(E\ge m_*Q[1-(C_-E)^{1/3}]^2\).
Dies folgt ohne zusätzliche Annahmen aus der nicht abgeschnittenen
unteren Lapse-Schranke.

### 8.3 Beidseitige kleine-Energie-Koerzivität

Verwende \(v=\min(1,e^{y/2}-1)\), eine global Lipschitz-stetige
Funktion von y mit \(v(0)=0\), Lipschitz-Konstante 1.
Daher \(v\in L^6\), \(\|\nabla v\|_2\le\sqrt{W_2/a_G}\) und
\(\|\nabla v\|_4^2\le\tfrac14\sqrt{W_4/(a_G\ell^2)}\).
Gleiches Argument wie oben ergibt

\[
\boxed{\|v\|_\infty^3\le C_+ E,\qquad C_+=6\sqrt3 G/\ell.}
\]

Für \(E\le E_*=\ell/(48\sqrt3 G)=1/(8C_+)\) ist \(|v|\le1/2\).
Die obere Abschneidung ist folglich inaktiv und
\(1/2\le e^{y/2}\le3/2\), also

\[
\boxed{1/4\le e^y\le9/4.}
\]

Definiere explizit \(Q_0=E_*/m=\ell/(48\sqrt3 Gm)>0\).
Für \(0<Q<Q_0\) ist jede hinreichend gute minimierende Folge wegen
\(e_4(Q)\le mQ<E_*\) in diesem beidseitig beschränkten Bereich.
Die Normschranken aus §4 folgen, und aus
\(e^{2y}\ge1/16\) ergibt sich die uniforme L⁴-Kontrolle von \(\nabla y\).
§2.2 zeigt strikte Bindung, §4 strikte Subadditivität und Stetigkeit,
§5–6 vollständige Kompaktheit und Minimiererexistenz mit uniformer
Feldkonvergenz. Dies liefert beide verbleibenden quartischen Ziele.
Die angegebene Grenze ist hinreichend, nicht die optimale kritische
Ladung. Für Q≥Q0 ist nur der positive Infimumswert und strikte
Bindung bewiesen, nicht die Existenz eines Minimierers.

## 9. Weitere Konsequenz und Grenzen des Abschlusses

Für das flache Modell oberhalb Qc liefert die exakte Phasenraumzerlegung
\(E[f,\pi]=E_Q^0[f]+\|\pi+i Qf/(2I)\|_2^2\) zusammen mit Energie- und
Ladungserhaltung sowie der Kompaktheit die orbitale Stabilität der
Grundzustandsmenge, sofern die Evolution im Energieraum global
wohlgestellt ist. Die gesättigte Klein-Gordon-Nichtlinearität besitzt
global beschränkte Jacobi-Matrix, sodass der übliche Duhamel-
Wohlgestelltheitsbeweis und Energienäherung anwendbar sind. Für das
gravitative Cap- und quartische Modell bleibt eine entsprechende
dynamische Evolution getrennt herzuleiten. Statische Minimierer
beweisen keine universelle Kausalität und keine Tensor-Dynamik.

## 10. Konkrete Übersetzung in Lean und nächste Kernel-Gates

Die acht Zielpropositionen sind mathematisch in den obigen Abschnitten
bearbeitet. Für einen **formalen** Abschluss fehlen weiterhin
ausgeschriebene und ausgeführte Lean-Beweise insbesondere für:

- Sobolev-Raumidentifikation, schwache Produkt-/Kettenregel,
  affine Lebesgue-Transformation, konkrete C¹-Testprofile und ihre Integrale;
- schwache sequenzielle Kompaktheit, lokale Rellich- und Würfelinterpolation;
- Diagonalauswahl und annularer Schnitt mit konkreten Lebesgue-Integralen;
- L²-/L⁴-Normschluss, uniformer Konvexitätsschluss und die explizite
  punktweise Morrey-Approximation;
- die zusammengesetzte kritische Schwellenargumentation an den tatsächlichen
  V2-Definitionen.

`SSZClosureLogic.lean` enthält zusätzliche order-theoretische und algebraische
Brücken (einschließlich der Konstruktion approximierender Folgen und
konkreter Schlussfolgerungen aus den bereits definierten
Kompaktheitszielen). Deren Hypothesen sind sichtbar. Sie gelten nicht als
geschlossene analytische Hauptsätze. Die Datei enthält weder eine
Axiomdeklaration noch eine zugelassene Beweislücke als Ersatz.
Die Ausführung erfordert die vorhandene Lean/Mathlib-Toolchain.
Der Status bleibt `SOURCE_DRAFT_NOT_KERNEL_VERIFIED`, bis echte Compiler-
und Nanoda-Rohlogs mit Quellhashes vorliegen.

Die genaue wissenschaftliche Aussage ist: Acht analytische Zielpropositionen
für die festgelegten Variationsmodelle besitzen nun ein gemeinsames
schriftliches Beweisdossier; die acht *Lean*-Theoreme sind noch offen.
