# SSZ V4 – Erweiterter quartischer Existenzbereich und Konzentrationsobstruktion

Stand: 09.12.2026. Grundlage: V3, unveränderte `SSZAnalyticTargets.lean`.
Status: analytische Herleitungen unter den Sobolev-Voraussetzungen von V3;
neuer Lean-Code nicht kernelgeprüft. Keine fundamentale SSZ-Herleitung.

## 1. Schärfere Feldkontrolle ohne kleine Energie für die obere Schranke

Wir verwenden die in V3 §8.1 analytisch hergeleitete Interpolation
\[
\|v\|_\infty^3\le M\|\nabla v\|_2\|\nabla v\|_4^2,\quad M=6\sqrt3/\pi,
\]
für \(v\in L^6,\nabla v\in L^2\cap L^4\).
Setze \(a_G=(8\pi G)^{-1}\), \(C_-=3\sqrt3 G/\ell\).
Für ein beliebiges zulässiges quartisches Paar mit Energie E seien
\[
W_2=a_G\int|\nabla y|^2,\quad W_4=a_G\ell^2\int e^{2y}|\nabla y|^4.
\]
Insbesondere \(W_2+W_4\le E\).

Die negative Abschneidung \(u=(1-e^{y/2})_+\) aus V3 erfüllt
\[
\|u\|_\infty^3\le C_-E.
\]
Wir verwenden jetzt für jedes feste R>0 zusätzlich
\[
v_R=\min(R,(e^{y/2}-1)_+).
\]
Diese Funktion von y ist global Lipschitz mit Konstante (1+R)/2
und verschwindet bei y=0. Somit ist v_R in L^6. Die schwache
Kettenregel liefert auf dem aktiven Intervall 0<y<2 log(1+R)
den Gradienten \(e^{y/2}\nabla y/2\), außerhalb null fast überall.
Daraus folgen
\[
\|\nabla v_R\|_2\le(1+R)\sqrt{W_2/a_G}/2,\quad
\|\nabla v_R\|_4^2\le\sqrt{W_4/(a_G\ell^2)}/4.
\]
Interpolation und \(2\sqrt{W_2W_4}\le E\) ergeben exakt
\[
\boxed{\|v_R\|_\infty^3\le(1+R)C_-E.}
\]
Dies gilt für jedes R>0, nicht nur für R=1 wie in V3.

Bei einem beliebigen endlichen Energiebudget \(E\le E_b\) setze
\(x=C_-E_b\ge0\), \(R=1+2x\). Die exakte Identität
\[
R^3-(1+R)x=1+4x+10x^2+8x^3>0
\]
zeigt, dass die Abschneidung fast überall inaktiv ist:
\(v_R<R\) fast überall. Daher
\[
\boxed{e^y\le(2+2C_-E_b)^2.}
\]
Wir haben eine gleichmäßige obere Schranke auf *jedem* Energie-Subniveau.
Die Schranke ist nicht optimal, aber explizit und hinreichend.

## 2. Erweiterung des Existenzbereichs um Faktor 16 einschließlich Endpunkt

Für die untere Schranke ist nur \(x=C_-E_b<1\) nötig, denn
\[
1-e^{y/2}\le(1-e^{y/2})_+\le x^{1/3},
\qquad e^y\ge (1-x^{1/3})^2>0.
\]
Eine rein polynomiale (schwächere) Version folgt aus
\(a=(2+x)/3<1\) und
\[
a^3-x=(x-1)^2(x+8)/27\ge0.
\]
Sie lautet \(e^y\ge(1-x)^2/9\); diese Version wird in
`SSZQuarticGlobal.lean` als neuer Beweisentwurf benutzt.

Definiere
\[
Q_1=\frac{1}{mC_-}=\frac{\ell}{3\sqrt3\,Gm}.
\]
V3 §2.2 gibt strikte Bindung e_4(Q)<mQ für jede positive Ladung.
Für \(0<Q\le Q_1\) gilt deshalb **strikt**
\(e_4(Q)<1/C_-\), auch am rechten Endpunkt.
Wähle \(E_b\) mit \(e_4(Q)<E_b<1/C_-\).
Jede minimierende Folge liegt nach endlich vielen Indizes im
entsprechenden Energiesubniveau. Die beidseitigen Feldschranken sind
daher gleichmäßig:
\[
0<(1-(C_-E_b)^{1/3})^2\le e^{y_n}\le(2+2C_-E_b)^2<\infty.
\]
Damit gilt die Koerzivität aus V3 §4, die L⁴-Gradientenkontrolle
und der unveränderte Kompaktheitsbeweis V3 §§5–6. Die strikte
Subadditivität aus V3 §4 gilt im betrachteten Ladungsbereich,
weil alle positiven Teilladungen ebenfalls darunter liegen und
strikt binden. Die Stetigkeit der Teilladungsinfima benötigt nur
eine Umgebung der jeweiligen Teilladung im offenen Intervall,
auch wenn Q selbst der rechte Endpunkt ist. Die Abschneide- und
Normschlussargumente benötigen nur feste positive untere und
endliche obere Schranken, nicht die speziellen Zahlen 1/4 und 9/4.

Folglich ergibt sich analytisch, mit denselben Standard-Sobolev-Sätzen
wie in V3:
* Für jedes \(0<Q\le Q_1\) existiert ein globaler Minimierer.
* Jede minimierende Folge besitzt eine gemeinsam translatierte
  Teilfolge mit den in `QuarticCompactnessTarget` geforderten
  starken H¹-/Gradienten-L²-/Gradienten-L⁴- und essentiellen
  uniformen Konvergenzen.

Die ursprünglichen acht Zielpropositionen werden nicht verändert.
Die stärkere Aussage impliziert insbesondere die beiden ursprünglichen
quartischen Existenz- und Kompaktheitsziele.
Der alte hinreichende Wert Q0=ell/(48 sqrt(3) G m) aus V3
wird um Faktor 16 erweitert, nicht als optimaler Grenzwert bestimmt.

## 3. Neue Obstruktion: endliche Energie bei verschwindender Lapse

Eine obere Energieschranke allein kann keine positive untere
Lapse-Schranke für beliebig hohe Energien liefern. Wir konstruieren
eine konkrete Folge mit kollabierender Materie, aber endlicher
quartischer Feldenergie. Sei L>0, 0<epsilon<1, alpha=3/5 und
\[
y_\epsilon(r)=\begin{cases}
\alpha\log\epsilon,&0\le r\le L\epsilon,\\
\alpha\log(r/L),&L\epsilon<r<L,\\
0,&r\ge L .
\end{cases}
\]
Für jedes epsilon ist y stetig, kompakt getragen und Lipschitz,
mit schwachem Gradienten alpha/r in der radialen Richtung auf dem
mittleren Ring und null sonst. Es gibt keine Sprung-Distribution,
da die Werte an beiden Rändern übereinstimmen. Also ist y in L⁶
und sein Gradient in L² und L⁴. Die gewichtete quartische Energie
ist endlich. Die exakten Integrale (radiale Integration) sind:
\[
W_2[y_\epsilon]=\frac{\alpha^2L}{2G}(1-\epsilon),
\quad
W_4[y_\epsilon]=\frac{\ell^2\alpha^4}{2GL}
\frac{1-\epsilon^{2\alpha-1}}{2\alpha-1}.
\]
Die Lapse nimmt im Kern den Wert epsilon^alpha an; dieser geht
gegen null, ohne dass W2 oder W4 divergiert.

Wähle das normierte kompakte C¹-Profil h aus V3 §1
mit \(\|h\|_2^2=1,\ \|\nabla h\|_2^2=11\), Träger in der Einheitskugel,
und
\[
f_\epsilon(x)=\epsilon^{-2/5}h(x/(L\epsilon)).
\]
Der Imaginärteil sei null. Der Kern trägt die gesamte Materie.
Jedes Paar liegt in `QuarticDomain`. Für jedes feste Q>0 folgt:
\[
I_\epsilon=L^3\epsilon^{11/5},\quad
J_\epsilon=L^3\epsilon^{-1/5},
\]
\[
K_\epsilon=\frac{Q^2}{4L^3}\epsilon^{1/5},\quad
T_\epsilon=11L\epsilon^{1/5},\quad
0\le V_\epsilon\le m^2L^3\epsilon.
\]
Alle drei Materieenergien verschwinden. Insbesondere f_epsilon→0
stark in H¹, während der gewichtete Ladungsnenner J_epsilon
gegen unendlich geht. Der schwache Grenzzustand verliert damit
die Zulässigkeit als Materieprofil positiver Ladung. Dies ist
eine explizite Nichtkoerzivitäts-Obstruktion bei hoher Energie,
noch kein Nachweis einer nichtkompakten *minimierenden* Folge.

Die Gesamtenergie konvergiert gegen
\[
F(L)=\frac{\alpha^2 L}{2G}+
\frac{\ell^2\alpha^4}{2GL(2\alpha-1)} .
\]
Optimierung in L>0 (AM-GM) ergibt
\(L=\ell\alpha/\sqrt{2\alpha-1}\) und
\[
\boxed{
F_*=\frac{27\sqrt5}{125}\frac{\ell}{G}
=0.482990683\ldots\,\ell/G .
}
\]
Daher gilt für *jede* positive Ladung
\[
\boxed{e_4(Q)\le F_*}.
\]
Zusammen mit der positiven Untergrenze aus V3 §8.2 und der
Monotonie des Infimums in Q (jedes Funktional wächst in Q>0)
existiert ein endlicher positiver Grenzwert
\[
\lim_{Q\to\infty} e_4(Q)\in
[\ell/(24\sqrt3 G), F_*],\qquad
\boxed{\lim_{Q\to\infty}e_4(Q)/Q=0.}
\]
Hier wird kein Austausch von Infimum und Grenzwert benötigt:
für jedes feste Q ist die Folge zulässig und hat dieselbe
Energiegrenze F_*. Monotonie und Beschränktheit genügen.

Diese Konzentrationsfolge erklärt, warum die kleine-Ladungs-Existenz
nicht automatisch auf alle Ladungen übertragen werden darf.
Sie beweist nicht, dass ab einer bestimmten Ladung keine
Minimierer existieren, oder dass tatsächliche Materie kollabiert.
Insbesondere ist F_* nur eine obere Schranke für das Infimum,
keine als optimal bewiesene Konzentrationsenergie.

## 4. Konsequenz für die noch offenen formalen Hauptziele

Die vollständige Lean-Formalisierung der acht V3-Ziele benötigt
weiterhin die schwachen Produkt-/Ketten- und Dilatationsregeln,
die Sobolev- und Rellich-Sätze in der konkret gewählten
Maß-/Koordinatenstruktur, und die kompakte Teilfolgenextraktion.
Die neuen sechs Lean-Entwürfe sind explizite algebraische und
profilbezogene Folgerungen aus den Morrey-Abschätzungen.
Sie ersetzen nicht deren eigentlichen formalen Beweis.

Der neue optionale `--require-closure`-Gate prüft acht exakt
typisierte Beweisdeklarationen für die *unveränderten* Zieltypen.
Die Namen sind noch zu implementieren. Der Gate muss bis dahin
scheitern; er ist getrennt von den regulären Modul-Replays.
Ein positiver Abschluss wird erst nach realem Lean-/Nanoda-Lauf
mit tatsächlichen Exitcodes, erlaubten Axiomen und Rohloghashes
ausgewiesen. Weder numerische noch symbolische Kontrollen sind
ein Ersatz für den Kernel.
