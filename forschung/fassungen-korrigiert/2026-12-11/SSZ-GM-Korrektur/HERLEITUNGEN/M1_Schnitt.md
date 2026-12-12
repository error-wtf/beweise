# Ladungsaufteilung und gemeinsames Abschneiden in M1

12. Dezember 2026 · Codex für Lino und Carmen Casu · [Typen](MATHLIB_TYPEN_SCHNITT.txt)

**Geltungsbereich.** Der [Satz no_mask_split](../korrektur/M1Maskenpaar.lean) schließt für jede hinreichend kleine positive Ladung eine präzise Klasse räumlicher Zerlegungen minimierender Folgen aus. Die allgemeine Konzentrationskompaktheit bleibt offen. Der Satz verwendet die [strikte Subadditivität](M1_Subadditivitaet.md) und die Feldschranken der korrigierten Testklasse M1.

## Hypothesen des Schlusssatzes

Für eine minimierende Folge $s_n=(f_n,y_n)$ seien zwei glatte Schnittfunktionen $m_n,k_n$ mit Werten in $[0,1]$ gegeben. Ihre partiellen Ableitungen haben kompakten Träger. Das erlaubt auch eine äußere Schnittfunktion, die am Unendlichen eins ist. Für alle hinreichend großen Indizes gelte fast überall außerhalb einer messbaren Übergangszone $S_n$ einmal der Wert eins und einmal null, jeweils mit verschwindendem Gradienten. Innerhalb der Zone sei der Betrag jeder partiellen Ableitung höchstens $r_n$, wobei

$$ 0\le r_n\le1,\qquad |S_n|<\infty,\qquad |S_n|r_n^3\le B<\infty. $$

Für $\rho=|f|^2$, $T=|\nabla f|^2$ und $F=|\nabla y|^2$ bezeichne $A=T+\rho+F+F^2+y^6$ die Funktion `shellData`. Vorausgesetzt sind

$$ \int_{S_n} A_n\to0,\qquad J(m_n f_n,m_n y_n)\to a>0,\qquad J(k_n f_n,k_n y_n)\to b>0. $$

Diese Voraussetzungen führen zum Widerspruch. Weder die Zulässigkeit der geschnittenen Teilprofile noch die Additivität der Energie oder des gewichteten Normintegrals werden im Schlusssatz vorausgesetzt.

## Die nichtlokale Energie

Für $K(Q,J)=Q^2/(4J)$ und $a,b>0$ gilt [exakt](../korrektur/M1Ladungsteilung.lean)

$$ K(q,a)+K(Q-q,b)-K(Q,a+b)=\frac{a+b}{4ab}\left(q-\frac{Qa}{a+b}\right)^2. $$

Die eindeutige optimale Aufteilung ist $q=Qa/(a+b)$ und $Q-q=Qb/(a+b)$. Im Folgenargument werden diese Ladungen einmal aus den Grenzwerten bestimmt und festgehalten. Für jedes Teilprofil gilt die Infimumsabschätzung bei seiner festen Ladung. So genügt die Stetigkeit von $K$ für positive Normintegrale. Ein Grenzübergang in einer Folge variabler Infima entfällt.

## Zulässigkeit

[M1Maske](../korrektur/M1Maske.lean) testet die schwache Gleichung gegen das Produkt aus glatter Schnittfunktion und Testfunktion. Beide Materiekomponenten und das Segmentfeld werden mit derselben Funktion multipliziert. Für $y\in L^6$ und einen kompakten glatten Ableitungsfaktor in $L^3$ liegt der zusätzliche Gradient in $L^2$. Auf dem Schwanz der minimierenden Folge gilt für kleine Ladungen $1/4\le e^y\le4$ und $F^2$ ist integrierbar. Diese Schranken erlauben in [M1Zulaessigkeit](../korrektur/M1Zulaessigkeit.lean) auch die vierte Potenz des geschnittenen Gradienten. Die gewichtete Norm bleibt positiv, sobald sie hinreichend nahe an ihrem positiven Grenzwert liegt. Die positive ungewichtete Norm folgt aus $J\le256\int\rho$.

## Übergangsfehler

Mit $g_i$ als partieller Ableitung der Schnittfunktion $m$ gilt

$$ (mz+g_i w)^2\le 2z^2+2r^2w^2. $$

Die [punktweisen Kosten](../korrektur/M1Schnittkosten.lean) für den geschnittenen Materiegradienten sind höchstens $2T+6\rho$, für den Feldgradienten höchstens $2F+6(ry)^2$. Dessen Quadrat ist höchstens $72(F^2+(ry)^4)$. Das Gewicht vor der quartischen Energie ist durch 16 beschränkt. Für $c_2=1/(8\pi G)$ und $c_4=\ell^2/(8\pi G)$ genügt daher der gemeinsame Faktor $C=6+16m_{\rm Masse}^2+6c_2+1152c_4$. Hier ist $m_{\rm Masse}$ der Parameter `p.m`.

Setze $w=1_S(A+(ry)^2+(ry)^4)$. Für jedes feste $t>0$ gilt nach [M1Ring](../korrektur/M1Ring.lean)

$$ (ry)^2+(ry)^4\le 2tr^3+(1+2/t^2)y^6,\qquad \int w\le (2+2/t^2)\int_S A+2tB. $$

Der erste Vergleich folgt durch Aufteilung bei $y^2=tr$ und $y^2=1$. Zu jeder Toleranz wird zunächst $t$ klein gewählt und dann $n$ groß. So verschwindet das Integral von $w$ auch für Zonen mit wachsendem Volumen.

Schreibe $L$ für die lokale Energie ohne Ladungsterm, $u,v$ für die beiden geschnittenen Profile und $s$ für das Ausgangsprofil. [M1Trennung](../korrektur/M1Trennung.lean) und [M1Ringschluss](../korrektur/M1Ringschluss.lean) ergeben

$$ L(u)+L(v)\le L(s)+2C\int w,\qquad |J(u)+J(v)-J(s)|\le512\int w. $$

Somit geht $J(s_n)$ gegen $a+b$. Die festen Teilladungen liefern $e(q)+e(Q-q)\le e(Q)$. Dies widerspricht der strikten Subadditivität.

## Offene Brücke

Aus einer abstrakten Dichotomie müssen noch konkrete Zonen und glatte Schnittfunktionen mit den genannten Eigenschaften gewonnen werden. Kleine Materiemasse in einem Ring allein kontrolliert weder $F^2$ noch $y^6$. Ein möglicher nächster Schritt ist die Auswahl unter vielen disjunkten Ringen mit gleichmäßig beschränkter Gesamtmenge von $A$. Der Nachweis der beiden positiven Grenzmassen gehört dazu. Der Fall einer verschwindenden Teilmasse, Vanishing, Tightness und die starken Konvergenzen des Zieltyps T08 bleiben gesonderte Aufgaben.
