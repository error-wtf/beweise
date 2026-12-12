# Strikte Subadditivität der quartischen Energie in M1

12. Dezember 2026 · Formalisierung und Herleitung durch Codex für Lino und Carmen Casu. Der Beweis betrifft das Variationsmodell mit glatten Testfunktionen. Sämtliche Parameter erfüllen genau die Bedingungen aus [Parameters](../korrektur/SSZAnalyticTargets.lean). Es wird weder ein Minimierer noch die Kompaktheit minimierender Folgen vorausgesetzt.

Für das Infimum $e(Q)$ von `quarticFunctional p Q` auf der vollständigen Domäne `QuarticDomain p` gilt

$$ e(tQ)<t e(Q)\quad(t>1,\ Q>0),\qquad e(Q+P)<e(Q)+e(P)\quad(Q,P>0). $$

[Die Schlusssätze](../korrektur/M1Subadditivitaet.lean) arbeiten mit `SSZPaper.InfimumWitness`. Der Satz `quartic_subadditivity_all` liefert die drei Infima samt strikter Ungleichung aus den Parameterbedingungen und den beiden positiven Ladungen. Die Eindeutigkeit der Infima erlaubt die Schreibweise $e$. [Elaborierte Typen](MATHLIB_TYPEN_SUBADDITIVITAET.txt).

## 1. Was bei der Skalierung übrig bleibt

Seien $u=(f,y)$, $\rho=f_{re}^2+f_{im}^2$, $J=\int e^{-4y}\rho$, $W=W_2+W_4$. Skaliere beide reellen Komponenten und ihre schwachen Ableitungen mit $\sqrt t$, lasse $y$ unverändert und ersetze $Q$ durch $tQ$. Dann skalieren $J$, der Ladungsterm und die kinetische Materieenergie mit $t$. [M1Materieskalierung](../korrektur/M1Materieskalierung.lean) prüft die Testgleichung, die Integrabilität und die gesamte Zulässigkeit. Mit $D_t(x)=t\log(1+x)-\log(1+tx)$ folgt exakt

$$ \Delta_t(u)=t E_Q(u)-E_{tQ}(\sqrt t f,y)=(t-1)W+\int A_t,\qquad A_t=e^{-2y}\frac{\lambda}{b}D_t(b\rho). $$

Beide Summanden sind nichtnegativ. Punktweise Positivität allein würde beim Übergang zum Infimum keine strikte Ungleichung sichern.

## 2. Vergleich ohne Division bei null

Für $H(x)=x-\log(1+x)$ ist $D_t'(x)=t(t-1)x/((1+x)(1+tx))$. Die Ableitung von $(1+tS)D_t-t(t-1)H$ ist auf $[0,S]$ nichtnegativ. Der Wert am linken Rand ist null. Damit gilt

$$ H(x)\le\frac{1+tS}{t(t-1)}D_t(x). $$

[M1Defekt](../korrektur/M1Defekt.lean) beweist zusätzlich den rechtsseitigen Grenzwert $H/D_t\to 1/(t(t-1))$ mit der Regel von l’Hôpital. Für eine Schranke $R$ an die Dichte muss **$S=bR$** eingesetzt werden. Die Vergleichskonstante braucht keine Optimalität.

## 3. Kontrolle auf dem ganzen Raum

Angenommen $E_Q(u_n)\to e$ und $\Delta_t(u_n)\to0$. Dann gehen $W$ und $\int A_t$ einzeln gegen null. Für jedes $a>0$ verwendet [M1Kleinfeld](../korrektur/M1Kleinfeld.lean) die kubische Morrey-Abschätzung für $e^{\min(y,a)/2}-1$. Sobald der Betrag kleiner als $\min(1-e^{-a/2},e^{a/2}-1)$ ist, gilt $-a<y<a$ fast überall. Für jedes feste $1/4\le d<1$ folgt schließlich $d\le e^y\le4$ fast überall.

Bei $E_Q\le E$ und $e^y\le4$ kontrolliert das Potential wegen $V(\rho)\ge m_*^2\rho$ mit $m_*^2=m^2-\lambda>0$ die Masse durch $16E/m_*^2$. Jeder Gradientenanteil hat quadratisches Integral höchstens $E$. [M1H1](../korrektur/M1H1.lean) glättet beliebige schwache Profile, schneidet auf wachsenden Kugeln ab und kontrolliert die Operatornorm der Ableitung aus den drei Koordinaten. Die Sobolev-Ungleichung für kompakt getragene C¹-Funktionen liefert eine einheitliche L⁶-Schranke. Die geglätteten Funktionen konvergieren im Maß, entlang einer Teilfolge fast überall. Der Abschneider ist an jedem festen Punkt schließlich eins. Fatous Lemma überträgt die Schranke auf das Ausgangsprofil.

[M1Dichte](../korrektur/M1Dichte.lean) nutzt $(a+b)^3\le4(a^3+b^3)$ für die beiden Komponentenquadrate. Damit gilt schließlich $\int\rho^3\le B$ mit einem von $n$ unabhängigen endlichen $B$. Für jedes $R>0$ gilt außerdem $\int_{\rho>R}\rho\le R^{-2}\int\rho^3$.

## 4. Erst die Folge, dann die Dichteschwelle

Schreibe $G=e^{-2y}(m^2\rho-V(\rho))=e^{-2y}(\lambda/b)H(b\rho)$. Bis zur Schwelle $R$ greift Abschnitt 2. Darüber gilt $G\le16\lambda\rho\le16\lambda\rho^3/R^2$. [M1Gewinn](../korrektur/M1Gewinn.lean) kombiniert beide Fälle als integrierbare Majorante und beweist

$$ 0\le\int G\le\frac{1+tbR}{t(t-1)}\int A_t + \frac{16\lambda B}{R^2}. $$

Zu jeder Toleranz wird zuerst $R$ so groß gewählt, dass der zweite Term darunter liegt. Bei diesem festen $R$ verschwindet der erste Term im Folgenlimit. Es wird keine Gleichmäßigkeit in $R$ unterstellt. Der Beweis sichert die Integrabilität von $G$ für alle hinreichend großen Indizes.

Für $e^y\ge d$ gilt $(md)^2J\le\int e^{-2y}m^2\rho$. Die quadratische Ladungsabschätzung liefert $mdQ\le E_Q+\int G$. [M1Grenze](../korrektur/M1Grenze.lean) geht erst zum Folgenlimit und dann mit $d$ von unten gegen eins. Es folgt $mQ\le e$.

## 5. Einheitlicher Abstand und Infimum

Für $e=e(Q)$ widerspricht dies der [strikten Bindung](../korrektur/M1Bindung.lean). Gäbe es keinen gemeinsamen Abstand, ließen sich für jedes $n$ Profile mit $E_Q<e+1/(n+1)$ und $\Delta_t<1/(n+1)$ wählen. Daher existiert für feste Parameter, $Q>0$ und $t>1$ ein $\delta>0$ mit

$$ E_Q(u)<e(Q)+\delta\quad\Longrightarrow\quad\Delta_t(u)\ge\delta. $$

Auf einer minimierenden Folge folgt $e(tQ)+\delta\le t e(Q)$. Damit fällt $e(Q)/Q$ strikt. Vergleich von $Q$ und $P$ jeweils mit $Q+P$ und Addition nach Multiplikation mit der jeweiligen Ladung ergibt die Behauptung.

## Grenze des Ergebnisses

Eine Aufspaltung in zwei positive Ladungen mit asymptotischer Energieuntergrenze $e(Q)+e(P)$ wäre widersprüchlich. Um räumliche Dichotomie auszuschließen, muss diese Untergrenze erst aus der Zerlegung zulässiger Profile folgen. Zu prüfen sind insbesondere die Ladungsverteilung über $J$, die Fehler beim gemeinsamen Abschneiden der Felder und die gewichtete vierte Potenz des Feldgradienten. T08, die Annahme des Infimums in T07 und das Plateau T09 bleiben offen. Die ursprüngliche Fassung M0 bleibt unverändert.
